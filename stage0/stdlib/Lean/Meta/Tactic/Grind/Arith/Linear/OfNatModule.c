// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Arith.Linear.OfNatModule
// Imports: public import Lean.Meta.Tactic.Grind.Arith.Linear.LinearM import Init.Grind.Module.OfNatModule import Init.Grind.Module.NatModuleNorm import Lean.Meta.Tactic.Grind.Diseq import Lean.Meta.Tactic.Grind.Arith.Util import Lean.Meta.Tactic.Grind.Arith.Linear.ToExpr import Init.Data.Nat.Order import Init.Data.Order.Lemmas import Lean.Data.RArray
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
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
uint64_t lean_usize_to_uint64(size_t);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_Linear_linearExt;
struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isDefEqD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Arith_Linear_ofLinExpr(lean_object*);
extern lean_object* l_Lean_eagerReflBoolTrue;
struct lean_results_1 l_Lean_Meta_Grind_mkDiseqProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent;
lean_object* lean_grind_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getNatValue_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Grind_Linarith_Expr_toPolyN(lean_object*);
uint8_t l_Lean_Grind_Linarith_instBEqPoly_beq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_RArray_toExpr___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_RArray_ofFn___redArg(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStructId___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStructId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "`grind` internal error, invalid natStructId"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStruct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_getStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_getStruct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_Linear_instMonadGetStructOfNatModuleM_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_getStruct___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_Arith_Linear_instMonadGetStructOfNatModuleM = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_instMonadGetStructOfNatModuleM_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 69, .m_capacity = 69, .m_length = 68, .m_data = "expression in two different nat module structures in linarith module"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isAddInst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isAddInst___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isZeroInst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isZeroInst___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isSMulInst(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isSMulInst___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Zero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "zero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__0_value),LEAN_SCALAR_PTR_LITERAL(192, 171, 244, 106, 217, 72, 118, 253)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__1_value),LEAN_SCALAR_PTR_LITERAL(172, 37, 33, 120, 251, 36, 203, 36)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "HSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__6_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "hSMul"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__7_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__6_value),LEAN_SCALAR_PTR_LITERAL(226, 107, 25, 48, 80, 144, 236, 217)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__8_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__7_value),LEAN_SCALAR_PTR_LITERAL(23, 127, 6, 115, 121, 139, 223, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__8_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__9_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__10 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__10_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__11_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__9_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__11_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__10_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__11_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__12 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__12_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__13_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "IntModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "OfNatModule"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__15_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "add_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__16_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__13_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__14_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__15_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__16_value),LEAN_SCALAR_PTR_LITERAL(228, 65, 165, 57, 92, 99, 138, 74)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "smul_congr"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__18_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__13_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__14_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__15_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__18_value),LEAN_SCALAR_PTR_LITERAL(76, 96, 205, 43, 14, 83, 20, 219)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "toQ_zero"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__20_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__13_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__14_value),LEAN_SCALAR_PTR_LITERAL(155, 104, 69, 168, 85, 29, 139, 105)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__15_value),LEAN_SCALAR_PTR_LITERAL(74, 53, 51, 211, 82, 161, 6, 157)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__20_value),LEAN_SCALAR_PTR_LITERAL(127, 170, 123, 35, 245, 189, 60, 244)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_Arith_Linear_ofNatModule___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_ofNatModule(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__1;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4_spec__5___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3___redArg(lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4_spec__5(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__0___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Linarith"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "eq_normN"};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__1_value;
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__12_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__13_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(199, 207, 141, 119, 115, 174, 198, 240)}};
static const lean_ctor_object l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2_value_aux_2),((lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__1_value),LEAN_SCALAR_PTR_LITERAL(126, 34, 3, 158, 236, 88, 5, 190)}};
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__1___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run___redArg(lean_object* v_natStructId_1_, lean_object* v_x_2_, lean_object* v_a_3_, lean_object* v_a_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_, lean_object* v_a_10_, lean_object* v_a_11_, lean_object* v_a_12_){
_start:
{
lean_object* v___x_14_; 
lean_inc(v_a_12_);
lean_inc_ref(v_a_11_);
lean_inc(v_a_10_);
lean_inc_ref(v_a_9_);
lean_inc(v_a_8_);
lean_inc_ref(v_a_7_);
lean_inc(v_a_6_);
lean_inc_ref(v_a_5_);
lean_inc(v_a_4_);
lean_inc(v_a_3_);
v___x_14_ = lean_apply_12(v_x_2_, v_natStructId_1_, v_a_3_, v_a_4_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_, v_a_10_, v_a_11_, v_a_12_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_14_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_14_);
lean_dec_ref(v___x_14_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run___redArg___boxed(lean_object* v_natStructId_15_, lean_object* v_x_16_, lean_object* v_a_17_, lean_object* v_a_18_, lean_object* v_a_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_, lean_object* v_a_24_, lean_object* v_a_25_, lean_object* v_a_26_, lean_object* v_a_27_){
_start:
{
lean_object* v_res_28_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run___redArg(v_natStructId_15_, v_x_16_, v_a_17_, v_a_18_, v_a_19_, v_a_20_, v_a_21_, v_a_22_, v_a_23_, v_a_24_, v_a_25_, v_a_26_);
v_res_28_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_28_, 0, _res.v0);
}
lean_dec(v_a_26_);
lean_dec_ref(v_a_25_);
lean_dec(v_a_24_);
lean_dec_ref(v_a_23_);
lean_dec(v_a_22_);
lean_dec_ref(v_a_21_);
lean_dec(v_a_20_);
lean_dec_ref(v_a_19_);
lean_dec(v_a_18_);
lean_dec(v_a_17_);
return v_res_28_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run(lean_object* v_00_u03b1_29_, lean_object* v_natStructId_30_, lean_object* v_x_31_, lean_object* v_a_32_, lean_object* v_a_33_, lean_object* v_a_34_, lean_object* v_a_35_, lean_object* v_a_36_, lean_object* v_a_37_, lean_object* v_a_38_, lean_object* v_a_39_, lean_object* v_a_40_, lean_object* v_a_41_){
_start:
{
lean_object* v___x_43_; 
lean_inc(v_a_41_);
lean_inc_ref(v_a_40_);
lean_inc(v_a_39_);
lean_inc_ref(v_a_38_);
lean_inc(v_a_37_);
lean_inc_ref(v_a_36_);
lean_inc(v_a_35_);
lean_inc_ref(v_a_34_);
lean_inc(v_a_33_);
lean_inc(v_a_32_);
v___x_43_ = lean_apply_12(v_x_31_, v_natStructId_30_, v_a_32_, v_a_33_, v_a_34_, v_a_35_, v_a_36_, v_a_37_, v_a_38_, v_a_39_, v_a_40_, v_a_41_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_43_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_43_);
lean_dec_ref(v___x_43_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run___boxed(lean_object* v_00_u03b1_44_, lean_object* v_natStructId_45_, lean_object* v_x_46_, lean_object* v_a_47_, lean_object* v_a_48_, lean_object* v_a_49_, lean_object* v_a_50_, lean_object* v_a_51_, lean_object* v_a_52_, lean_object* v_a_53_, lean_object* v_a_54_, lean_object* v_a_55_, lean_object* v_a_56_, lean_object* v_a_57_){
_start:
{
lean_object* v_res_58_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_run(v_00_u03b1_44_, v_natStructId_45_, v_x_46_, v_a_47_, v_a_48_, v_a_49_, v_a_50_, v_a_51_, v_a_52_, v_a_53_, v_a_54_, v_a_55_, v_a_56_);
v_res_58_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_58_, 0, _res.v0);
}
lean_dec(v_a_56_);
lean_dec_ref(v_a_55_);
lean_dec(v_a_54_);
lean_dec_ref(v_a_53_);
lean_dec(v_a_52_);
lean_dec_ref(v_a_51_);
lean_dec(v_a_50_);
lean_dec_ref(v_a_49_);
lean_dec(v_a_48_);
lean_dec(v_a_47_);
return v_res_58_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStructId___redArg(lean_object* v_a_59_){
_start:
{
uint8_t v_tag_61_; 
v_tag_61_ = 0;
lean_inc(v_a_59_);
struct lean_results_1 _res = {v_a_59_, v_tag_61_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId___redArg___boxed(lean_object* v_a_62_, lean_object* v_a_63_){
_start:
{
lean_object* v_res_64_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStructId___redArg(v_a_62_);
v_res_64_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_64_, 0, _res.v0);
}
lean_dec(v_a_62_);
return v_res_64_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStructId(lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_, lean_object* v_a_73_, lean_object* v_a_74_, lean_object* v_a_75_){
_start:
{
uint8_t v_tag_77_; 
v_tag_77_ = 0;
lean_inc(v_a_65_);
struct lean_results_1 _res = {v_a_65_, v_tag_77_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStructId___boxed(lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_, lean_object* v_a_89_){
_start:
{
lean_object* v_res_90_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStructId(v_a_78_, v_a_79_, v_a_80_, v_a_81_, v_a_82_, v_a_83_, v_a_84_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
v_res_90_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_90_, 0, _res.v0);
}
lean_dec(v_a_88_);
lean_dec_ref(v_a_87_);
lean_dec(v_a_86_);
lean_dec_ref(v_a_85_);
lean_dec(v_a_84_);
lean_dec_ref(v_a_83_);
lean_dec(v_a_82_);
lean_dec_ref(v_a_81_);
lean_dec(v_a_80_);
lean_dec(v_a_79_);
lean_dec(v_a_78_);
return v_res_90_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0_spec__0(lean_object* v_msgData_91_, lean_object* v___y_92_, lean_object* v___y_93_, lean_object* v___y_94_, lean_object* v___y_95_){
_start:
{
lean_object* v___x_97_; lean_object* v_env_98_; uint8_t v___x_99_; lean_object* v_env_100_; lean_object* v___x_101_; lean_object* v_toCold_102_; lean_object* v_mctx_103_; lean_object* v_lctx_104_; lean_object* v_options_105_; lean_object* v___x_106_; lean_object* v___x_107_; uint8_t v_tag_108_; 
v___x_97_ = lean_st_ref_get(v___y_95_);
v_env_98_ = lean_ctor_get(v___x_97_, 0);
lean_inc_ref(v_env_98_);
lean_dec(v___x_97_);
v___x_99_ = 0;
v_env_100_ = l_Lean_Environment_setRecordingDeps(v_env_98_, v___x_99_);
v___x_101_ = lean_st_ref_get(v___y_93_);
v_toCold_102_ = lean_ctor_get(v___y_94_, 0);
v_mctx_103_ = lean_ctor_get(v___x_101_, 0);
lean_inc_ref(v_mctx_103_);
lean_dec(v___x_101_);
v_lctx_104_ = lean_ctor_get(v___y_92_, 2);
v_options_105_ = lean_ctor_get(v_toCold_102_, 2);
lean_inc_ref(v_options_105_);
lean_inc_ref(v_lctx_104_);
v___x_106_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_106_, 0, v_env_100_);
lean_ctor_set(v___x_106_, 1, v_mctx_103_);
lean_ctor_set(v___x_106_, 2, v_lctx_104_);
lean_ctor_set(v___x_106_, 3, v_options_105_);
v___x_107_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_107_, 0, v___x_106_);
lean_ctor_set(v___x_107_, 1, v_msgData_91_);
v_tag_108_ = 0;
struct lean_results_1 _res = {v___x_107_, v_tag_108_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0_spec__0___boxed(lean_object* v_msgData_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_){
_start:
{
lean_object* v_res_115_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0_spec__0(v_msgData_109_, v___y_110_, v___y_111_, v___y_112_, v___y_113_);
v_res_115_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_115_, 0, _res.v0);
}
lean_dec(v___y_113_);
lean_dec_ref(v___y_112_);
lean_dec(v___y_111_);
lean_dec_ref(v___y_110_);
return v_res_115_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___redArg(lean_object* v_msg_116_, lean_object* v___y_117_, lean_object* v___y_118_, lean_object* v___y_119_, lean_object* v___y_120_){
_start:
{
lean_object* v_ref_122_; lean_object* v___y_123_; uint8_t v___y_124_; lean_object* v___x_125_; uint8_t v_tag_126_; 
v_ref_122_ = lean_ctor_get(v___y_119_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0_spec__0(v_msg_116_, v___y_117_, v___y_118_, v___y_119_, v___y_120_);
v___y_123_ = _res.v0;
v___y_124_ = _res.v1;
}
lean_inc(v_ref_122_);
v___x_125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_125_, 0, v_ref_122_);
lean_ctor_set(v___x_125_, 1, v___y_123_);
v_tag_126_ = 1;
struct lean_results_1 _res = {v___x_125_, v_tag_126_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___redArg___boxed(lean_object* v_msg_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
lean_object* v_res_133_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___redArg(v_msg_127_, v___y_128_, v___y_129_, v___y_130_, v___y_131_);
v_res_133_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_133_, 0, _res.v0);
}
lean_dec(v___y_131_);
lean_dec_ref(v___y_130_);
lean_dec(v___y_129_);
lean_dec_ref(v___y_128_);
return v_res_133_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__1(void){
_start:
{
lean_object* v___x_135_; lean_object* v___x_136_; 
v___x_135_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__0));
v___x_136_ = l_Lean_stringToMessageData(v___x_135_);
return v___x_136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getNatStruct(lean_object* v_a_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_){
_start:
{
lean_object* v___y_149_; uint8_t v___y_150_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v_a_138_, v_a_146_);
v___y_149_ = _res.v0;
v___y_150_ = _res.v1;
}
if (v___y_150_ == 0)
{
lean_object* v_natStructs_151_; lean_object* v___x_152_; uint8_t v___x_153_; 
v_natStructs_151_ = lean_ctor_get(v___y_149_, 5);
lean_inc_ref(v_natStructs_151_);
lean_dec(v___y_149_);
v___x_152_ = lean_array_get_size(v_natStructs_151_);
v___x_153_ = lean_nat_dec_lt(v_a_137_, v___x_152_);
if (v___x_153_ == 0)
{
lean_object* v___x_154_; 
lean_dec_ref(v_natStructs_151_);
v___x_154_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__1, &l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_getNatStruct___closed__1);
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___redArg(v___x_154_, v_a_144_, v_a_145_, v_a_146_, v_a_147_);
}
else
{
lean_object* v___x_157_; uint8_t v_tag_158_; 
v___x_157_ = lean_array_fget(v_natStructs_151_, v_a_137_);
lean_dec_ref(v_natStructs_151_);
v_tag_158_ = 0;
struct lean_results_1 _res = {v___x_157_, v_tag_158_};
return _res;
}
}
else
{
uint8_t v_tag_159_; 
v_tag_159_ = 1;
struct lean_results_1 _res = {v___y_149_, v_tag_159_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getNatStruct___boxed(lean_object* v_a_160_, lean_object* v_a_161_, lean_object* v_a_162_, lean_object* v_a_163_, lean_object* v_a_164_, lean_object* v_a_165_, lean_object* v_a_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_){
_start:
{
lean_object* v_res_172_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_160_, v_a_161_, v_a_162_, v_a_163_, v_a_164_, v_a_165_, v_a_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_);
v_res_172_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_172_, 0, _res.v0);
}
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
lean_dec(v_a_168_);
lean_dec_ref(v_a_167_);
lean_dec(v_a_166_);
lean_dec_ref(v_a_165_);
lean_dec(v_a_164_);
lean_dec_ref(v_a_163_);
lean_dec(v_a_162_);
lean_dec(v_a_161_);
lean_dec(v_a_160_);
return v_res_172_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0(lean_object* v_00_u03b1_173_, lean_object* v_msg_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
return l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___redArg(v_msg_174_, v___y_182_, v___y_183_, v___y_184_, v___y_185_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0___boxed(lean_object* v_00_u03b1_189_, lean_object* v_msg_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_, lean_object* v___y_197_, lean_object* v___y_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
lean_object* v_res_203_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Meta_Grind_Arith_Linear_getNatStruct_spec__0(v_00_u03b1_189_, v_msg_190_, v___y_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_, v___y_196_, v___y_197_, v___y_198_, v___y_199_, v___y_200_, v___y_201_);
v_res_203_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_203_, 0, _res.v0);
}
lean_dec(v___y_201_);
lean_dec_ref(v___y_200_);
lean_dec(v___y_199_);
lean_dec_ref(v___y_198_);
lean_dec(v___y_197_);
lean_dec_ref(v___y_196_);
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec(v___y_193_);
lean_dec(v___y_192_);
lean_dec(v___y_191_);
return v_res_203_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_getStruct(lean_object* v_a_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_, lean_object* v_a_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_){
_start:
{
lean_object* v___y_216_; uint8_t v___y_217_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v___y_216_ = _res.v0;
v___y_217_ = _res.v1;
}
if (v___y_217_ == 0)
{
lean_object* v_structId_218_; lean_object* v___y_219_; uint8_t v___y_220_; 
v_structId_218_ = lean_ctor_get(v___y_216_, 1);
lean_inc(v_structId_218_);
lean_dec(v___y_216_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_LinearM_getStruct(v_structId_218_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_, v_a_211_, v_a_212_, v_a_213_, v_a_214_);
v___y_219_ = _res.v0;
v___y_220_ = _res.v1;
}
lean_dec(v_structId_218_);
struct lean_results_1 _res = {v___y_219_, v___y_220_};
return _res;
}
else
{
uint8_t v_tag_221_; 
v_tag_221_ = 1;
struct lean_results_1 _res = {v___y_216_, v_tag_221_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_getStruct___boxed(lean_object* v_a_222_, lean_object* v_a_223_, lean_object* v_a_224_, lean_object* v_a_225_, lean_object* v_a_226_, lean_object* v_a_227_, lean_object* v_a_228_, lean_object* v_a_229_, lean_object* v_a_230_, lean_object* v_a_231_, lean_object* v_a_232_, lean_object* v_a_233_){
_start:
{
lean_object* v_res_234_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_getStruct(v_a_222_, v_a_223_, v_a_224_, v_a_225_, v_a_226_, v_a_227_, v_a_228_, v_a_229_, v_a_230_, v_a_231_, v_a_232_);
v_res_234_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_234_, 0, _res.v0);
}
lean_dec(v_a_232_);
lean_dec_ref(v_a_231_);
lean_dec(v_a_230_);
lean_dec_ref(v_a_229_);
lean_dec(v_a_228_);
lean_dec_ref(v_a_227_);
lean_dec(v_a_226_);
lean_dec_ref(v_a_225_);
lean_dec(v_a_224_);
lean_dec(v_a_223_);
lean_dec(v_a_222_);
return v_res_234_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___lam__0(lean_object* v_a_236_, lean_object* v_f_237_, lean_object* v_s_238_){
_start:
{
lean_object* v_structs_239_; lean_object* v_typeIdOf_240_; lean_object* v_exprToStructId_241_; lean_object* v_exprToStructIdEntries_242_; lean_object* v_forbiddenNatModules_243_; lean_object* v_natStructs_244_; lean_object* v_natTypeIdOf_245_; lean_object* v_exprToNatStructId_246_; lean_object* v___x_247_; uint8_t v___x_248_; 
v_structs_239_ = lean_ctor_get(v_s_238_, 0);
v_typeIdOf_240_ = lean_ctor_get(v_s_238_, 1);
v_exprToStructId_241_ = lean_ctor_get(v_s_238_, 2);
v_exprToStructIdEntries_242_ = lean_ctor_get(v_s_238_, 3);
v_forbiddenNatModules_243_ = lean_ctor_get(v_s_238_, 4);
v_natStructs_244_ = lean_ctor_get(v_s_238_, 5);
v_natTypeIdOf_245_ = lean_ctor_get(v_s_238_, 6);
v_exprToNatStructId_246_ = lean_ctor_get(v_s_238_, 7);
v___x_247_ = lean_array_get_size(v_natStructs_244_);
v___x_248_ = lean_nat_dec_lt(v_a_236_, v___x_247_);
if (v___x_248_ == 0)
{
lean_dec_ref(v_f_237_);
return v_s_238_;
}
else
{
lean_object* v___x_250_; uint8_t v_isShared_251_; uint8_t v_isSharedCheck_261_; 
lean_inc_ref(v_exprToNatStructId_246_);
lean_inc_ref(v_natTypeIdOf_245_);
lean_inc_ref(v_natStructs_244_);
lean_inc_ref(v_forbiddenNatModules_243_);
lean_inc_ref(v_exprToStructIdEntries_242_);
lean_inc_ref(v_exprToStructId_241_);
lean_inc_ref(v_typeIdOf_240_);
lean_inc_ref(v_structs_239_);
v_isSharedCheck_261_ = !lean_is_exclusive(v_s_238_);
if (v_isSharedCheck_261_ == 0)
{
lean_object* v_unused_262_; lean_object* v_unused_263_; lean_object* v_unused_264_; lean_object* v_unused_265_; lean_object* v_unused_266_; lean_object* v_unused_267_; lean_object* v_unused_268_; lean_object* v_unused_269_; 
v_unused_262_ = lean_ctor_get(v_s_238_, 7);
lean_dec(v_unused_262_);
v_unused_263_ = lean_ctor_get(v_s_238_, 6);
lean_dec(v_unused_263_);
v_unused_264_ = lean_ctor_get(v_s_238_, 5);
lean_dec(v_unused_264_);
v_unused_265_ = lean_ctor_get(v_s_238_, 4);
lean_dec(v_unused_265_);
v_unused_266_ = lean_ctor_get(v_s_238_, 3);
lean_dec(v_unused_266_);
v_unused_267_ = lean_ctor_get(v_s_238_, 2);
lean_dec(v_unused_267_);
v_unused_268_ = lean_ctor_get(v_s_238_, 1);
lean_dec(v_unused_268_);
v_unused_269_ = lean_ctor_get(v_s_238_, 0);
lean_dec(v_unused_269_);
v___x_250_ = v_s_238_;
v_isShared_251_ = v_isSharedCheck_261_;
goto v_resetjp_249_;
}
else
{
lean_dec(v_s_238_);
v___x_250_ = lean_box(0);
v_isShared_251_ = v_isSharedCheck_261_;
goto v_resetjp_249_;
}
v_resetjp_249_:
{
lean_object* v_xs_252_; lean_object* v_v_253_; lean_object* v___x_254_; lean_object* v_xs_x27_255_; lean_object* v___x_256_; lean_object* v___x_257_; lean_object* v___x_259_; 
v_xs_252_ = lean_ensure_exclusive_array(v_natStructs_244_);
v_v_253_ = lean_array_fget_borrowed(v_xs_252_, v_a_236_);
v___x_254_ = lean_box(0);
v_xs_x27_255_ = lean_array_fset_exclusive_no_dec(v_xs_252_, v_a_236_, v___x_254_);
v___x_256_ = lean_apply_1(v_f_237_, v_v_253_);
v___x_257_ = lean_array_fset(v_xs_x27_255_, v_a_236_, v___x_256_);
if (v_isShared_251_ == 0)
{
lean_ctor_set(v___x_250_, 5, v___x_257_);
v___x_259_ = v___x_250_;
goto v_reusejp_258_;
}
else
{
lean_object* v_reuseFailAlloc_260_; 
v_reuseFailAlloc_260_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_260_, 0, v_structs_239_);
lean_ctor_set(v_reuseFailAlloc_260_, 1, v_typeIdOf_240_);
lean_ctor_set(v_reuseFailAlloc_260_, 2, v_exprToStructId_241_);
lean_ctor_set(v_reuseFailAlloc_260_, 3, v_exprToStructIdEntries_242_);
lean_ctor_set(v_reuseFailAlloc_260_, 4, v_forbiddenNatModules_243_);
lean_ctor_set(v_reuseFailAlloc_260_, 5, v___x_257_);
lean_ctor_set(v_reuseFailAlloc_260_, 6, v_natTypeIdOf_245_);
lean_ctor_set(v_reuseFailAlloc_260_, 7, v_exprToNatStructId_246_);
v___x_259_ = v_reuseFailAlloc_260_;
goto v_reusejp_258_;
}
v_reusejp_258_:
{
return v___x_259_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___lam__0___boxed(lean_object* v_a_270_, lean_object* v_f_271_, lean_object* v_s_272_){
_start:
{
lean_object* v_res_273_; 
v_res_273_ = l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___lam__0(v_a_270_, v_f_271_, v_s_272_);
lean_dec(v_a_270_);
return v_res_273_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg(lean_object* v_f_274_, lean_object* v_a_275_, lean_object* v_a_276_){
_start:
{
lean_object* v___f_278_; lean_object* v___x_279_; 
lean_inc(v_a_275_);
v___f_278_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_278_, 0, v_a_275_);
lean_closure_set(v___f_278_, 1, v_f_274_);
v___x_279_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_279_, v___f_278_, v_a_276_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___boxed(lean_object* v_f_282_, lean_object* v_a_283_, lean_object* v_a_284_, lean_object* v_a_285_){
_start:
{
lean_object* v_res_286_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg(v_f_282_, v_a_283_, v_a_284_);
v_res_286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_286_, 0, _res.v0);
}
lean_dec(v_a_284_);
lean_dec(v_a_283_);
return v_res_286_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct(lean_object* v_f_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_, lean_object* v_a_291_, lean_object* v_a_292_, lean_object* v_a_293_, lean_object* v_a_294_, lean_object* v_a_295_, lean_object* v_a_296_, lean_object* v_a_297_, lean_object* v_a_298_){
_start:
{
lean_object* v___f_300_; lean_object* v___x_301_; 
lean_inc(v_a_288_);
v___f_300_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_300_, 0, v_a_288_);
lean_closure_set(v___f_300_, 1, v_f_287_);
v___x_301_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_301_, v___f_300_, v_a_289_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct___boxed(lean_object* v_f_304_, lean_object* v_a_305_, lean_object* v_a_306_, lean_object* v_a_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_){
_start:
{
lean_object* v_res_317_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_modifyNatStruct(v_f_304_, v_a_305_, v_a_306_, v_a_307_, v_a_308_, v_a_309_, v_a_310_, v_a_311_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
v_res_317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_317_, 0, _res.v0);
}
lean_dec(v_a_315_);
lean_dec_ref(v_a_314_);
lean_dec(v_a_313_);
lean_dec_ref(v_a_312_);
lean_dec(v_a_311_);
lean_dec_ref(v_a_310_);
lean_dec(v_a_309_);
lean_dec_ref(v_a_308_);
lean_dec(v_a_307_);
lean_dec(v_a_306_);
lean_dec(v_a_305_);
return v_res_317_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___redArg(lean_object* v_keys_318_, lean_object* v_vals_319_, lean_object* v_k_320_, lean_object* v_miss_321_, size_t v_i_322_){
_start:
{
size_t v___x_323_; uint8_t v___x_324_; 
v___x_323_ = lean_array_size(v_keys_318_);
v___x_324_ = lean_usize_dec_lt(v_i_322_, v___x_323_);
if (v___x_324_ == 0)
{
lean_inc(v_miss_321_);
return v_miss_321_;
}
else
{
lean_object* v_key_325_; size_t v___x_326_; size_t v___x_327_; uint8_t v___x_328_; 
v_key_325_ = lean_array_uget_borrowed(v_keys_318_, v_i_322_);
v___x_326_ = lean_ptr_addr(v_k_320_);
v___x_327_ = lean_ptr_addr(v_key_325_);
v___x_328_ = lean_usize_dec_eq(v___x_326_, v___x_327_);
if (v___x_328_ == 0)
{
size_t v___x_329_; size_t v___x_330_; 
v___x_329_ = ((size_t)1ULL);
v___x_330_ = lean_usize_add(v_i_322_, v___x_329_);
v_i_322_ = v___x_330_;
goto _start;
}
else
{
lean_object* v___x_332_; lean_object* v___x_333_; 
v___x_332_ = lean_array_uget_borrowed(v_vals_319_, v_i_322_);
lean_inc(v___x_332_);
v___x_333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_333_, 0, v___x_332_);
return v___x_333_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_keys_334_, lean_object* v_vals_335_, lean_object* v_k_336_, lean_object* v_miss_337_, lean_object* v_i_338_){
_start:
{
size_t v_i_boxed_339_; lean_object* v_res_340_; 
v_i_boxed_339_ = lean_unbox_usize(v_i_338_);
lean_dec(v_i_338_);
v_res_340_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_334_, v_vals_335_, v_k_336_, v_miss_337_, v_i_boxed_339_);
lean_dec(v_miss_337_);
lean_dec_ref(v_k_336_);
lean_dec_ref(v_vals_335_);
lean_dec_ref(v_keys_334_);
return v_res_340_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___redArg(lean_object* v_x_341_, size_t v_x_342_, lean_object* v_x_343_){
_start:
{
if (lean_ptr_tag(v_x_341_) == 0)
{
lean_object* v_es_344_; lean_object* v___x_345_; size_t v___x_346_; size_t v___x_347_; lean_object* v_j_348_; lean_object* v___x_349_; 
v_es_344_ = lean_ctor_get(v_x_341_, 0);
v___x_345_ = lean_box(2);
v___x_346_ = ((size_t)31ULL);
v___x_347_ = lean_usize_land(v_x_342_, v___x_346_);
v_j_348_ = lean_usize_to_nat(v___x_347_);
v___x_349_ = lean_array_get_borrowed(v___x_345_, v_es_344_, v_j_348_);
lean_dec(v_j_348_);
switch(lean_obj_tag(v___x_349_))
{
case 0:
{
lean_object* v_key_350_; lean_object* v_val_351_; size_t v___x_352_; size_t v___x_353_; uint8_t v___x_354_; 
v_key_350_ = lean_ctor_get(v___x_349_, 0);
v_val_351_ = lean_ctor_get(v___x_349_, 1);
v___x_352_ = lean_ptr_addr(v_x_343_);
v___x_353_ = lean_ptr_addr(v_key_350_);
v___x_354_ = lean_usize_dec_eq(v___x_352_, v___x_353_);
if (v___x_354_ == 0)
{
lean_object* v___x_355_; 
v___x_355_ = lean_box(0);
return v___x_355_;
}
else
{
lean_object* v___x_356_; 
lean_inc(v_val_351_);
v___x_356_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_356_, 0, v_val_351_);
return v___x_356_;
}
}
case 1:
{
lean_object* v_node_357_; size_t v___x_358_; size_t v___x_359_; 
v_node_357_ = lean_ctor_get(v___x_349_, 0);
v___x_358_ = ((size_t)5ULL);
v___x_359_ = lean_usize_shift_right(v_x_342_, v___x_358_);
v_x_341_ = v_node_357_;
v_x_342_ = v___x_359_;
goto _start;
}
case 2:
{
lean_object* v___x_361_; 
v___x_361_ = lean_box(0);
return v___x_361_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_362_; lean_object* v_vs_363_; lean_object* v___x_364_; size_t v_i_365_; lean_object* v___x_366_; 
v_ks_362_ = lean_ctor_get(v_x_341_, 0);
v_vs_363_ = lean_ctor_get(v_x_341_, 1);
v___x_364_ = lean_box(0);
v_i_365_ = ((size_t)0ULL);
v___x_366_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___redArg(v_ks_362_, v_vs_363_, v_x_343_, v___x_364_, v_i_365_);
return v___x_366_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___redArg___boxed(lean_object* v_x_367_, lean_object* v_x_368_, lean_object* v_x_369_){
_start:
{
size_t v_x_672__boxed_370_; lean_object* v_res_371_; 
v_x_672__boxed_370_ = lean_unbox_usize(v_x_368_);
lean_dec(v_x_368_);
v_res_371_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___redArg(v_x_367_, v_x_672__boxed_370_, v_x_369_);
lean_dec_ref(v_x_369_);
lean_dec_ref(v_x_367_);
return v_res_371_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg(lean_object* v_x_372_, lean_object* v_x_373_){
_start:
{
size_t v___x_374_; size_t v___x_375_; size_t v___x_376_; uint64_t v___x_377_; size_t v___x_378_; lean_object* v___x_379_; 
v___x_374_ = lean_ptr_addr(v_x_373_);
v___x_375_ = ((size_t)3ULL);
v___x_376_ = lean_usize_shift_right(v___x_374_, v___x_375_);
v___x_377_ = lean_usize_to_uint64(v___x_376_);
v___x_378_ = lean_uint64_to_usize(v___x_377_);
v___x_379_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___redArg(v_x_372_, v___x_378_, v_x_373_);
return v___x_379_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg___boxed(lean_object* v_x_380_, lean_object* v_x_381_){
_start:
{
lean_object* v_res_382_; 
v_res_382_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg(v_x_380_, v_x_381_);
lean_dec_ref(v_x_381_);
lean_dec_ref(v_x_380_);
return v_res_382_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg(lean_object* v_e_383_, lean_object* v_a_384_, lean_object* v_a_385_){
_start:
{
lean_object* v___y_387_; uint8_t v___y_388_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_get_x27___redArg(v_a_384_, v_a_385_);
v___y_387_ = _res.v0;
v___y_388_ = _res.v1;
}
if (v___y_388_ == 0)
{
lean_object* v_exprToNatStructId_389_; lean_object* v___x_390_; uint8_t v_tag_391_; 
v_exprToNatStructId_389_ = lean_ctor_get(v___y_387_, 7);
lean_inc_ref(v_exprToNatStructId_389_);
lean_dec(v___y_387_);
v___x_390_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg(v_exprToNatStructId_389_, v_e_383_);
lean_dec_ref(v_exprToNatStructId_389_);
v_tag_391_ = 0;
struct lean_results_1 _res = {v___x_390_, v_tag_391_};
return _res;
}
else
{
uint8_t v_tag_392_; 
v_tag_392_ = 1;
struct lean_results_1 _res = {v___y_387_, v_tag_392_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg___boxed(lean_object* v_e_393_, lean_object* v_a_394_, lean_object* v_a_395_, lean_object* v_a_396_){
_start:
{
lean_object* v_res_397_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg(v_e_393_, v_a_394_, v_a_395_);
v_res_397_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_397_, 0, _res.v0);
}
lean_dec_ref(v_a_395_);
lean_dec(v_a_394_);
lean_dec_ref(v_e_393_);
return v_res_397_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f(lean_object* v_e_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_, lean_object* v_a_407_, lean_object* v_a_408_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg(v_e_398_, v_a_399_, v_a_407_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___boxed(lean_object* v_e_412_, lean_object* v_a_413_, lean_object* v_a_414_, lean_object* v_a_415_, lean_object* v_a_416_, lean_object* v_a_417_, lean_object* v_a_418_, lean_object* v_a_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_){
_start:
{
lean_object* v_res_424_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f(v_e_412_, v_a_413_, v_a_414_, v_a_415_, v_a_416_, v_a_417_, v_a_418_, v_a_419_, v_a_420_, v_a_421_, v_a_422_);
v_res_424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_424_, 0, _res.v0);
}
lean_dec(v_a_422_);
lean_dec_ref(v_a_421_);
lean_dec(v_a_420_);
lean_dec_ref(v_a_419_);
lean_dec(v_a_418_);
lean_dec_ref(v_a_417_);
lean_dec(v_a_416_);
lean_dec_ref(v_a_415_);
lean_dec(v_a_414_);
lean_dec(v_a_413_);
lean_dec_ref(v_e_412_);
return v_res_424_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0(lean_object* v_00_u03b2_425_, lean_object* v_x_426_, lean_object* v_x_427_){
_start:
{
lean_object* v___x_428_; 
v___x_428_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg(v_x_426_, v_x_427_);
return v___x_428_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___boxed(lean_object* v_00_u03b2_429_, lean_object* v_x_430_, lean_object* v_x_431_){
_start:
{
lean_object* v_res_432_; 
v_res_432_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0(v_00_u03b2_429_, v_x_430_, v_x_431_);
lean_dec_ref(v_x_431_);
lean_dec_ref(v_x_430_);
return v_res_432_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0(lean_object* v_00_u03b2_433_, lean_object* v_x_434_, size_t v_x_435_, lean_object* v_x_436_){
_start:
{
lean_object* v___x_437_; 
v___x_437_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___redArg(v_x_434_, v_x_435_, v_x_436_);
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0___boxed(lean_object* v_00_u03b2_438_, lean_object* v_x_439_, lean_object* v_x_440_, lean_object* v_x_441_){
_start:
{
size_t v_x_775__boxed_442_; lean_object* v_res_443_; 
v_x_775__boxed_442_ = lean_unbox_usize(v_x_440_);
lean_dec(v_x_440_);
v_res_443_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0(v_00_u03b2_438_, v_x_439_, v_x_775__boxed_442_, v_x_441_);
lean_dec_ref(v_x_441_);
lean_dec_ref(v_x_439_);
return v_res_443_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_444_, lean_object* v_keys_445_, lean_object* v_vals_446_, lean_object* v_heq_447_, lean_object* v_k_448_, lean_object* v_miss_449_, size_t v_i_450_){
_start:
{
lean_object* v___x_451_; 
v___x_451_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___redArg(v_keys_445_, v_vals_446_, v_k_448_, v_miss_449_, v_i_450_);
return v___x_451_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_452_, lean_object* v_keys_453_, lean_object* v_vals_454_, lean_object* v_heq_455_, lean_object* v_k_456_, lean_object* v_miss_457_, lean_object* v_i_458_){
_start:
{
size_t v_i_boxed_459_; lean_object* v_res_460_; 
v_i_boxed_459_ = lean_unbox_usize(v_i_458_);
lean_dec(v_i_458_);
v_res_460_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0_spec__0_spec__1(v_00_u03b2_452_, v_keys_453_, v_vals_454_, v_heq_455_, v_k_456_, v_miss_457_, v_i_boxed_459_);
lean_dec(v_miss_457_);
lean_dec_ref(v_k_456_);
lean_dec_ref(v_vals_454_);
lean_dec_ref(v_keys_453_);
return v_res_460_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(lean_object* v_a_461_, lean_object* v_b_462_, lean_object* v_a_463_, lean_object* v_a_464_){
_start:
{
lean_object* v___y_466_; uint8_t v___y_467_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg(v_a_461_, v_a_463_, v_a_464_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
if (lean_obj_tag(v___y_466_) == 1)
{
lean_object* v_val_468_; lean_object* v___y_469_; uint8_t v___y_470_; 
v_val_468_ = lean_ctor_get(v___y_466_, 0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg(v_b_462_, v_a_463_, v_a_464_);
v___y_469_ = _res.v0;
v___y_470_ = _res.v1;
}
if (v___y_470_ == 0)
{
if (lean_obj_tag(v___y_469_) == 1)
{
lean_object* v_val_471_; uint8_t v___x_472_; 
v_val_471_ = lean_ctor_get(v___y_469_, 0);
lean_inc(v_val_471_);
lean_dec_ref_known(v___y_469_, 1);
v___x_472_ = lean_nat_dec_eq(v_val_468_, v_val_471_);
lean_dec(v_val_471_);
if (v___x_472_ == 0)
{
lean_object* v___x_473_; uint8_t v_tag_474_; 
lean_dec_ref_known(v___y_466_, 1);
v___x_473_ = lean_box(0);
v_tag_474_ = 0;
struct lean_results_1 _res = {v___x_473_, v_tag_474_};
return _res;
}
else
{
uint8_t v_tag_475_; 
v_tag_475_ = 0;
struct lean_results_1 _res = {v___y_466_, v_tag_475_};
return _res;
}
}
else
{
lean_object* v___x_476_; uint8_t v_tag_477_; 
lean_dec(v___y_469_);
lean_dec_ref_known(v___y_466_, 1);
v___x_476_ = lean_box(0);
v_tag_477_ = 0;
struct lean_results_1 _res = {v___x_476_, v_tag_477_};
return _res;
}
}
else
{
lean_dec_ref_known(v___y_466_, 1);
struct lean_results_1 _res = {v___y_469_, v___y_470_};
return _res;
}
}
else
{
lean_object* v___x_478_; uint8_t v_tag_479_; 
lean_dec(v___y_466_);
v___x_478_ = lean_box(0);
v_tag_479_ = 0;
struct lean_results_1 _res = {v___x_478_, v_tag_479_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_466_, v___y_467_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg___boxed(lean_object* v_a_480_, lean_object* v_b_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_){
_start:
{
lean_object* v_res_485_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(v_a_480_, v_b_481_, v_a_482_, v_a_483_);
v_res_485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_485_, 0, _res.v0);
}
lean_dec_ref(v_a_483_);
lean_dec(v_a_482_);
lean_dec_ref(v_b_481_);
lean_dec_ref(v_a_480_);
return v_res_485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f(lean_object* v_a_486_, lean_object* v_b_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___redArg(v_a_486_, v_b_487_, v_a_488_, v_a_496_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f___boxed(lean_object* v_a_501_, lean_object* v_b_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_, lean_object* v_a_508_, lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_a_511_, lean_object* v_a_512_, lean_object* v_a_513_){
_start:
{
lean_object* v_res_514_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_inSameNatStruct_x3f(v_a_501_, v_b_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_, v_a_507_, v_a_508_, v_a_509_, v_a_510_, v_a_511_, v_a_512_);
v_res_514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_514_, 0, _res.v0);
}
lean_dec(v_a_512_);
lean_dec_ref(v_a_511_);
lean_dec(v_a_510_);
lean_dec_ref(v_a_509_);
lean_dec(v_a_508_);
lean_dec_ref(v_a_507_);
lean_dec(v_a_506_);
lean_dec_ref(v_a_505_);
lean_dec(v_a_504_);
lean_dec(v_a_503_);
lean_dec_ref(v_b_502_);
lean_dec_ref(v_a_501_);
return v_res_514_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_x_515_, lean_object* v_x_516_, lean_object* v_x_517_, lean_object* v_x_518_){
_start:
{
lean_object* v_ks_519_; lean_object* v_vs_520_; lean_object* v___x_522_; uint8_t v_isShared_523_; uint8_t v_isSharedCheck_546_; 
v_ks_519_ = lean_ctor_get(v_x_515_, 0);
v_vs_520_ = lean_ctor_get(v_x_515_, 1);
v_isSharedCheck_546_ = !lean_is_exclusive(v_x_515_);
if (v_isSharedCheck_546_ == 0)
{
v___x_522_ = v_x_515_;
v_isShared_523_ = v_isSharedCheck_546_;
goto v_resetjp_521_;
}
else
{
lean_inc(v_vs_520_);
lean_inc(v_ks_519_);
lean_dec(v_x_515_);
v___x_522_ = lean_box(0);
v_isShared_523_ = v_isSharedCheck_546_;
goto v_resetjp_521_;
}
v_resetjp_521_:
{
lean_object* v___x_524_; uint8_t v___x_525_; 
v___x_524_ = lean_array_get_size(v_ks_519_);
v___x_525_ = lean_nat_dec_lt(v_x_516_, v___x_524_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_529_; 
lean_dec(v_x_516_);
v___x_526_ = lean_array_push(v_ks_519_, v_x_517_);
v___x_527_ = lean_array_push(v_vs_520_, v_x_518_);
if (v_isShared_523_ == 0)
{
lean_ctor_set(v___x_522_, 1, v___x_527_);
lean_ctor_set(v___x_522_, 0, v___x_526_);
v___x_529_ = v___x_522_;
goto v_reusejp_528_;
}
else
{
lean_object* v_reuseFailAlloc_530_; 
v_reuseFailAlloc_530_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_530_, 0, v___x_526_);
lean_ctor_set(v_reuseFailAlloc_530_, 1, v___x_527_);
v___x_529_ = v_reuseFailAlloc_530_;
goto v_reusejp_528_;
}
v_reusejp_528_:
{
return v___x_529_;
}
}
else
{
lean_object* v_k_x27_531_; size_t v___x_532_; size_t v___x_533_; uint8_t v___x_534_; 
v_k_x27_531_ = lean_array_fget_borrowed(v_ks_519_, v_x_516_);
v___x_532_ = lean_ptr_addr(v_x_517_);
v___x_533_ = lean_ptr_addr(v_k_x27_531_);
v___x_534_ = lean_usize_dec_eq(v___x_532_, v___x_533_);
if (v___x_534_ == 0)
{
lean_object* v___x_536_; 
if (v_isShared_523_ == 0)
{
v___x_536_ = v___x_522_;
goto v_reusejp_535_;
}
else
{
lean_object* v_reuseFailAlloc_540_; 
v_reuseFailAlloc_540_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_540_, 0, v_ks_519_);
lean_ctor_set(v_reuseFailAlloc_540_, 1, v_vs_520_);
v___x_536_ = v_reuseFailAlloc_540_;
goto v_reusejp_535_;
}
v_reusejp_535_:
{
lean_object* v___x_537_; lean_object* v___x_538_; 
v___x_537_ = lean_unsigned_to_nat(1u);
v___x_538_ = lean_nat_add(v_x_516_, v___x_537_);
lean_dec(v_x_516_);
v_x_515_ = v___x_536_;
v_x_516_ = v___x_538_;
goto _start;
}
}
else
{
lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_544_; 
v___x_541_ = lean_array_fset(v_ks_519_, v_x_516_, v_x_517_);
v___x_542_ = lean_array_fset(v_vs_520_, v_x_516_, v_x_518_);
lean_dec(v_x_516_);
if (v_isShared_523_ == 0)
{
lean_ctor_set(v___x_522_, 1, v___x_542_);
lean_ctor_set(v___x_522_, 0, v___x_541_);
v___x_544_ = v___x_522_;
goto v_reusejp_543_;
}
else
{
lean_object* v_reuseFailAlloc_545_; 
v_reuseFailAlloc_545_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_545_, 0, v___x_541_);
lean_ctor_set(v_reuseFailAlloc_545_, 1, v___x_542_);
v___x_544_ = v_reuseFailAlloc_545_;
goto v_reusejp_543_;
}
v_reusejp_543_:
{
return v___x_544_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1___redArg(lean_object* v_n_547_, lean_object* v_k_548_, lean_object* v_v_549_){
_start:
{
lean_object* v___x_550_; lean_object* v___x_551_; 
v___x_550_ = lean_unsigned_to_nat(0u);
v___x_551_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1_spec__2___redArg(v_n_547_, v___x_550_, v_k_548_, v_v_549_);
return v___x_551_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_552_; 
v___x_552_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_552_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg(lean_object* v_x_553_, size_t v_x_554_, size_t v_x_555_, lean_object* v_x_556_, lean_object* v_x_557_){
_start:
{
if (lean_ptr_tag(v_x_553_) == 0)
{
lean_object* v_es_558_; size_t v___x_559_; size_t v___x_560_; lean_object* v_j_561_; lean_object* v___x_562_; uint8_t v___x_563_; 
v_es_558_ = lean_ctor_get(v_x_553_, 0);
v___x_559_ = ((size_t)31ULL);
v___x_560_ = lean_usize_land(v_x_554_, v___x_559_);
v_j_561_ = lean_usize_to_nat(v___x_560_);
v___x_562_ = lean_array_get_size(v_es_558_);
v___x_563_ = lean_nat_dec_lt(v_j_561_, v___x_562_);
if (v___x_563_ == 0)
{
lean_dec(v_j_561_);
lean_dec(v_x_557_);
lean_dec_ref(v_x_556_);
return v_x_553_;
}
else
{
lean_object* v___x_565_; uint8_t v_isShared_566_; uint8_t v_isSharedCheck_605_; 
lean_inc_ref(v_es_558_);
v_isSharedCheck_605_ = !lean_is_exclusive(v_x_553_);
if (v_isSharedCheck_605_ == 0)
{
lean_object* v_unused_606_; 
v_unused_606_ = lean_ctor_get(v_x_553_, 0);
lean_dec(v_unused_606_);
v___x_565_ = v_x_553_;
v_isShared_566_ = v_isSharedCheck_605_;
goto v_resetjp_564_;
}
else
{
lean_dec(v_x_553_);
v___x_565_ = lean_box(0);
v_isShared_566_ = v_isSharedCheck_605_;
goto v_resetjp_564_;
}
v_resetjp_564_:
{
lean_object* v_xs_567_; lean_object* v_v_568_; lean_object* v___x_569_; lean_object* v_xs_x27_570_; lean_object* v___y_572_; 
v_xs_567_ = lean_ensure_exclusive_array(v_es_558_);
v_v_568_ = lean_array_fget_borrowed(v_xs_567_, v_j_561_);
v___x_569_ = lean_box(0);
v_xs_x27_570_ = lean_array_fset_exclusive_no_dec(v_xs_567_, v_j_561_, v___x_569_);
switch(lean_obj_tag(v_v_568_))
{
case 0:
{
lean_object* v_key_577_; lean_object* v_val_578_; lean_object* v___x_580_; uint8_t v_isShared_581_; uint8_t v_isSharedCheck_590_; 
v_key_577_ = lean_ctor_get(v_v_568_, 0);
v_val_578_ = lean_ctor_get(v_v_568_, 1);
v_isSharedCheck_590_ = !lean_is_exclusive(v_v_568_);
if (v_isSharedCheck_590_ == 0)
{
v___x_580_ = v_v_568_;
v_isShared_581_ = v_isSharedCheck_590_;
goto v_resetjp_579_;
}
else
{
lean_inc(v_val_578_);
lean_inc(v_key_577_);
lean_dec(v_v_568_);
v___x_580_ = lean_box(0);
v_isShared_581_ = v_isSharedCheck_590_;
goto v_resetjp_579_;
}
v_resetjp_579_:
{
size_t v___x_582_; size_t v___x_583_; uint8_t v___x_584_; 
v___x_582_ = lean_ptr_addr(v_x_556_);
v___x_583_ = lean_ptr_addr(v_key_577_);
v___x_584_ = lean_usize_dec_eq(v___x_582_, v___x_583_);
if (v___x_584_ == 0)
{
lean_object* v___x_585_; lean_object* v___x_586_; 
lean_del_object(v___x_580_);
v___x_585_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_577_, v_val_578_, v_x_556_, v_x_557_);
v___x_586_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_586_, 0, v___x_585_);
v___y_572_ = v___x_586_;
goto v___jp_571_;
}
else
{
lean_object* v___x_588_; 
lean_dec(v_val_578_);
lean_dec(v_key_577_);
if (v_isShared_581_ == 0)
{
lean_ctor_set(v___x_580_, 1, v_x_557_);
lean_ctor_set(v___x_580_, 0, v_x_556_);
v___x_588_ = v___x_580_;
goto v_reusejp_587_;
}
else
{
lean_object* v_reuseFailAlloc_589_; 
v_reuseFailAlloc_589_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_589_, 0, v_x_556_);
lean_ctor_set(v_reuseFailAlloc_589_, 1, v_x_557_);
v___x_588_ = v_reuseFailAlloc_589_;
goto v_reusejp_587_;
}
v_reusejp_587_:
{
v___y_572_ = v___x_588_;
goto v___jp_571_;
}
}
}
}
case 1:
{
lean_object* v_node_591_; lean_object* v___x_593_; uint8_t v_isShared_594_; uint8_t v_isSharedCheck_603_; 
v_node_591_ = lean_ctor_get(v_v_568_, 0);
v_isSharedCheck_603_ = !lean_is_exclusive(v_v_568_);
if (v_isSharedCheck_603_ == 0)
{
v___x_593_ = v_v_568_;
v_isShared_594_ = v_isSharedCheck_603_;
goto v_resetjp_592_;
}
else
{
lean_inc(v_node_591_);
lean_dec(v_v_568_);
v___x_593_ = lean_box(0);
v_isShared_594_ = v_isSharedCheck_603_;
goto v_resetjp_592_;
}
v_resetjp_592_:
{
size_t v___x_595_; size_t v___x_596_; size_t v___x_597_; size_t v___x_598_; lean_object* v___x_599_; lean_object* v___x_601_; 
v___x_595_ = ((size_t)5ULL);
v___x_596_ = lean_usize_shift_right(v_x_554_, v___x_595_);
v___x_597_ = ((size_t)1ULL);
v___x_598_ = lean_usize_add(v_x_555_, v___x_597_);
v___x_599_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg(v_node_591_, v___x_596_, v___x_598_, v_x_556_, v_x_557_);
if (v_isShared_594_ == 0)
{
lean_ctor_set(v___x_593_, 0, v___x_599_);
v___x_601_ = v___x_593_;
goto v_reusejp_600_;
}
else
{
lean_object* v_reuseFailAlloc_602_; 
v_reuseFailAlloc_602_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_602_, 0, v___x_599_);
v___x_601_ = v_reuseFailAlloc_602_;
goto v_reusejp_600_;
}
v_reusejp_600_:
{
v___y_572_ = v___x_601_;
goto v___jp_571_;
}
}
}
case 2:
{
lean_object* v___x_604_; 
v___x_604_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_604_, 0, v_x_556_);
lean_ctor_set(v___x_604_, 1, v_x_557_);
v___y_572_ = v___x_604_;
goto v___jp_571_;
}
default: LEAN_UNREACHABLE();
}
v___jp_571_:
{
lean_object* v___x_573_; lean_object* v___x_575_; 
v___x_573_ = lean_array_fset(v_xs_x27_570_, v_j_561_, v___y_572_);
lean_dec(v_j_561_);
if (v_isShared_566_ == 0)
{
lean_ctor_set(v___x_565_, 0, v___x_573_);
v___x_575_ = v___x_565_;
goto v_reusejp_574_;
}
else
{
lean_object* v_reuseFailAlloc_576_; 
v_reuseFailAlloc_576_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_576_, 0, v___x_573_);
v___x_575_ = v_reuseFailAlloc_576_;
goto v_reusejp_574_;
}
v_reusejp_574_:
{
return v___x_575_;
}
}
}
}
}
else
{
lean_object* v_ks_607_; lean_object* v_vs_608_; lean_object* v___x_610_; uint8_t v_isShared_611_; uint8_t v_isSharedCheck_626_; 
v_ks_607_ = lean_ctor_get(v_x_553_, 0);
v_vs_608_ = lean_ctor_get(v_x_553_, 1);
v_isSharedCheck_626_ = !lean_is_exclusive(v_x_553_);
if (v_isSharedCheck_626_ == 0)
{
v___x_610_ = v_x_553_;
v_isShared_611_ = v_isSharedCheck_626_;
goto v_resetjp_609_;
}
else
{
lean_inc(v_vs_608_);
lean_inc(v_ks_607_);
lean_dec(v_x_553_);
v___x_610_ = lean_box(0);
v_isShared_611_ = v_isSharedCheck_626_;
goto v_resetjp_609_;
}
v_resetjp_609_:
{
lean_object* v___x_613_; 
if (v_isShared_611_ == 0)
{
v___x_613_ = v___x_610_;
goto v_reusejp_612_;
}
else
{
lean_object* v_reuseFailAlloc_625_; 
v_reuseFailAlloc_625_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_625_, 0, v_ks_607_);
lean_ctor_set(v_reuseFailAlloc_625_, 1, v_vs_608_);
v___x_613_ = v_reuseFailAlloc_625_;
goto v_reusejp_612_;
}
v_reusejp_612_:
{
lean_object* v_newNode_614_; size_t v___x_615_; uint8_t v___x_616_; 
v_newNode_614_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1___redArg(v___x_613_, v_x_556_, v_x_557_);
v___x_615_ = ((size_t)7ULL);
v___x_616_ = lean_usize_dec_le(v___x_615_, v_x_555_);
if (v___x_616_ == 0)
{
lean_object* v___x_617_; lean_object* v___x_618_; uint8_t v___x_619_; 
v___x_617_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_614_);
v___x_618_ = lean_unsigned_to_nat(4u);
v___x_619_ = lean_nat_dec_lt(v___x_617_, v___x_618_);
lean_dec(v___x_617_);
if (v___x_619_ == 0)
{
lean_object* v_ks_620_; lean_object* v_vs_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; 
v_ks_620_ = lean_ctor_get(v_newNode_614_, 0);
lean_inc_ref(v_ks_620_);
v_vs_621_ = lean_ctor_get(v_newNode_614_, 1);
lean_inc_ref(v_vs_621_);
lean_dec_ref(v_newNode_614_);
v___x_622_ = lean_unsigned_to_nat(0u);
v___x_623_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg___closed__0);
v___x_624_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___redArg(v_x_555_, v_ks_620_, v_vs_621_, v___x_622_, v___x_623_);
lean_dec_ref(v_vs_621_);
lean_dec_ref(v_ks_620_);
return v___x_624_;
}
else
{
return v_newNode_614_;
}
}
else
{
return v_newNode_614_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___redArg(size_t v_depth_627_, lean_object* v_keys_628_, lean_object* v_vals_629_, lean_object* v_i_630_, lean_object* v_entries_631_){
_start:
{
lean_object* v___x_632_; uint8_t v___x_633_; 
v___x_632_ = lean_array_get_size(v_keys_628_);
v___x_633_ = lean_nat_dec_lt(v_i_630_, v___x_632_);
if (v___x_633_ == 0)
{
lean_dec(v_i_630_);
return v_entries_631_;
}
else
{
lean_object* v_k_634_; lean_object* v_v_635_; size_t v___x_636_; size_t v___x_637_; size_t v___x_638_; uint64_t v___x_639_; size_t v_h_640_; size_t v___x_641_; lean_object* v___x_642_; size_t v___x_643_; size_t v___x_644_; size_t v___x_645_; size_t v_h_646_; lean_object* v___x_647_; lean_object* v___x_648_; 
v_k_634_ = lean_array_fget_borrowed(v_keys_628_, v_i_630_);
v_v_635_ = lean_array_fget_borrowed(v_vals_629_, v_i_630_);
v___x_636_ = lean_ptr_addr(v_k_634_);
v___x_637_ = ((size_t)3ULL);
v___x_638_ = lean_usize_shift_right(v___x_636_, v___x_637_);
v___x_639_ = lean_usize_to_uint64(v___x_638_);
v_h_640_ = lean_uint64_to_usize(v___x_639_);
v___x_641_ = ((size_t)5ULL);
v___x_642_ = lean_unsigned_to_nat(1u);
v___x_643_ = ((size_t)1ULL);
v___x_644_ = lean_usize_sub(v_depth_627_, v___x_643_);
v___x_645_ = lean_usize_mul(v___x_641_, v___x_644_);
v_h_646_ = lean_usize_shift_right(v_h_640_, v___x_645_);
v___x_647_ = lean_nat_add(v_i_630_, v___x_642_);
lean_dec(v_i_630_);
lean_inc(v_v_635_);
lean_inc(v_k_634_);
v___x_648_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg(v_entries_631_, v_h_646_, v_depth_627_, v_k_634_, v_v_635_);
v_i_630_ = v___x_647_;
v_entries_631_ = v___x_648_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_650_, lean_object* v_keys_651_, lean_object* v_vals_652_, lean_object* v_i_653_, lean_object* v_entries_654_){
_start:
{
size_t v_depth_boxed_655_; lean_object* v_res_656_; 
v_depth_boxed_655_ = lean_unbox_usize(v_depth_650_);
lean_dec(v_depth_650_);
v_res_656_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___redArg(v_depth_boxed_655_, v_keys_651_, v_vals_652_, v_i_653_, v_entries_654_);
lean_dec_ref(v_vals_652_);
lean_dec_ref(v_keys_651_);
return v_res_656_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg___boxed(lean_object* v_x_657_, lean_object* v_x_658_, lean_object* v_x_659_, lean_object* v_x_660_, lean_object* v_x_661_){
_start:
{
size_t v_x_5973__boxed_662_; size_t v_x_5974__boxed_663_; lean_object* v_res_664_; 
v_x_5973__boxed_662_ = lean_unbox_usize(v_x_658_);
lean_dec(v_x_658_);
v_x_5974__boxed_663_ = lean_unbox_usize(v_x_659_);
lean_dec(v_x_659_);
v_res_664_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg(v_x_657_, v_x_5973__boxed_662_, v_x_5974__boxed_663_, v_x_660_, v_x_661_);
return v_res_664_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0___redArg(lean_object* v_x_665_, lean_object* v_x_666_, lean_object* v_x_667_){
_start:
{
size_t v___x_668_; size_t v___x_669_; size_t v___x_670_; uint64_t v___x_671_; size_t v___x_672_; size_t v___x_673_; lean_object* v___x_674_; 
v___x_668_ = lean_ptr_addr(v_x_666_);
v___x_669_ = ((size_t)3ULL);
v___x_670_ = lean_usize_shift_right(v___x_668_, v___x_669_);
v___x_671_ = lean_usize_to_uint64(v___x_670_);
v___x_672_ = lean_uint64_to_usize(v___x_671_);
v___x_673_ = ((size_t)1ULL);
v___x_674_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg(v_x_665_, v___x_672_, v___x_673_, v_x_666_, v_x_667_);
return v___x_674_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___lam__0(lean_object* v_e_675_, lean_object* v_a_676_, lean_object* v_s_677_){
_start:
{
lean_object* v_structs_678_; lean_object* v_typeIdOf_679_; lean_object* v_exprToStructId_680_; lean_object* v_exprToStructIdEntries_681_; lean_object* v_forbiddenNatModules_682_; lean_object* v_natStructs_683_; lean_object* v_natTypeIdOf_684_; lean_object* v_exprToNatStructId_685_; lean_object* v___x_687_; uint8_t v_isShared_688_; uint8_t v_isSharedCheck_693_; 
v_structs_678_ = lean_ctor_get(v_s_677_, 0);
v_typeIdOf_679_ = lean_ctor_get(v_s_677_, 1);
v_exprToStructId_680_ = lean_ctor_get(v_s_677_, 2);
v_exprToStructIdEntries_681_ = lean_ctor_get(v_s_677_, 3);
v_forbiddenNatModules_682_ = lean_ctor_get(v_s_677_, 4);
v_natStructs_683_ = lean_ctor_get(v_s_677_, 5);
v_natTypeIdOf_684_ = lean_ctor_get(v_s_677_, 6);
v_exprToNatStructId_685_ = lean_ctor_get(v_s_677_, 7);
v_isSharedCheck_693_ = !lean_is_exclusive(v_s_677_);
if (v_isSharedCheck_693_ == 0)
{
v___x_687_ = v_s_677_;
v_isShared_688_ = v_isSharedCheck_693_;
goto v_resetjp_686_;
}
else
{
lean_inc(v_exprToNatStructId_685_);
lean_inc(v_natTypeIdOf_684_);
lean_inc(v_natStructs_683_);
lean_inc(v_forbiddenNatModules_682_);
lean_inc(v_exprToStructIdEntries_681_);
lean_inc(v_exprToStructId_680_);
lean_inc(v_typeIdOf_679_);
lean_inc(v_structs_678_);
lean_dec(v_s_677_);
v___x_687_ = lean_box(0);
v_isShared_688_ = v_isSharedCheck_693_;
goto v_resetjp_686_;
}
v_resetjp_686_:
{
lean_object* v___x_689_; lean_object* v___x_691_; 
lean_inc(v_a_676_);
v___x_689_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0___redArg(v_exprToNatStructId_685_, v_e_675_, v_a_676_);
if (v_isShared_688_ == 0)
{
lean_ctor_set(v___x_687_, 7, v___x_689_);
v___x_691_ = v___x_687_;
goto v_reusejp_690_;
}
else
{
lean_object* v_reuseFailAlloc_692_; 
v_reuseFailAlloc_692_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_692_, 0, v_structs_678_);
lean_ctor_set(v_reuseFailAlloc_692_, 1, v_typeIdOf_679_);
lean_ctor_set(v_reuseFailAlloc_692_, 2, v_exprToStructId_680_);
lean_ctor_set(v_reuseFailAlloc_692_, 3, v_exprToStructIdEntries_681_);
lean_ctor_set(v_reuseFailAlloc_692_, 4, v_forbiddenNatModules_682_);
lean_ctor_set(v_reuseFailAlloc_692_, 5, v_natStructs_683_);
lean_ctor_set(v_reuseFailAlloc_692_, 6, v_natTypeIdOf_684_);
lean_ctor_set(v_reuseFailAlloc_692_, 7, v___x_689_);
v___x_691_ = v_reuseFailAlloc_692_;
goto v_reusejp_690_;
}
v_reusejp_690_:
{
return v___x_691_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___lam__0___boxed(lean_object* v_e_694_, lean_object* v_a_695_, lean_object* v_s_696_){
_start:
{
lean_object* v_res_697_; 
v_res_697_ = l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___lam__0(v_e_694_, v_a_695_, v_s_696_);
lean_dec(v_a_695_);
return v_res_697_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__1(void){
_start:
{
lean_object* v___x_699_; lean_object* v___x_700_; 
v___x_699_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__0));
v___x_700_ = l_Lean_stringToMessageData(v___x_699_);
return v___x_700_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg(lean_object* v_e_701_, lean_object* v_a_702_, lean_object* v_a_703_, lean_object* v_a_704_, lean_object* v_a_705_, lean_object* v_a_706_, lean_object* v_a_707_, lean_object* v_a_708_, lean_object* v_a_709_){
_start:
{
lean_object* v___f_714_; lean_object* v___y_715_; uint8_t v___y_716_; 
lean_inc(v_a_702_);
lean_inc_ref(v_e_701_);
v___f_714_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___lam__0___boxed), 3, 2);
lean_closure_set(v___f_714_, 0, v_e_701_);
lean_closure_set(v___f_714_, 1, v_a_702_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f___redArg(v_e_701_, v_a_703_, v_a_708_);
v___y_715_ = _res.v0;
v___y_716_ = _res.v1;
}
if (v___y_716_ == 0)
{
if (lean_obj_tag(v___y_715_) == 1)
{
lean_object* v_val_717_; uint8_t v___x_718_; 
lean_dec_ref(v___f_714_);
v_val_717_ = lean_ctor_get(v___y_715_, 0);
lean_inc(v_val_717_);
lean_dec_ref_known(v___y_715_, 1);
v___x_718_ = lean_nat_dec_eq(v_val_717_, v_a_702_);
lean_dec(v_val_717_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___y_722_; uint8_t v___y_723_; 
v___x_719_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__1, &l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__1_once, _init_l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___closed__1);
v___x_720_ = l_Lean_indentExpr(v_e_701_);
v___x_721_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_721_, 0, v___x_719_);
lean_ctor_set(v___x_721_, 1, v___x_720_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v_a_704_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
if (v___y_723_ == 0)
{
uint8_t v_verbose_724_; 
v_verbose_724_ = lean_ctor_get_uint8(v___y_722_, 0);
lean_dec(v___y_722_);
if (v_verbose_724_ == 0)
{
lean_dec_ref_known(v___x_721_, 2);
goto v___jp_711_;
}
else
{
lean_object* v___y_725_; uint8_t v___y_726_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_721_, v_a_704_, v_a_705_, v_a_706_, v_a_707_, v_a_708_, v_a_709_);
v___y_725_ = _res.v0;
v___y_726_ = _res.v1;
}
if (v___y_726_ == 0)
{
lean_dec(v___y_725_);
goto v___jp_711_;
}
else
{
struct lean_results_1 _res = {v___y_725_, v___y_726_};
return _res;
}
}
}
else
{
uint8_t v_tag_727_; 
lean_dec_ref_known(v___x_721_, 2);
v_tag_727_ = 1;
struct lean_results_1 _res = {v___y_722_, v_tag_727_};
return _res;
}
}
else
{
lean_dec_ref(v_e_701_);
goto v___jp_711_;
}
}
else
{
lean_object* v___x_728_; 
lean_dec(v___y_715_);
lean_dec_ref(v_e_701_);
v___x_728_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
return l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_728_, v___f_714_, v_a_703_);
}
}
else
{
uint8_t v_tag_731_; 
lean_dec_ref(v___f_714_);
lean_dec_ref(v_e_701_);
v_tag_731_ = 1;
struct lean_results_1 _res = {v___y_715_, v_tag_731_};
return _res;
}
v___jp_711_:
{
lean_object* v___x_712_; uint8_t v_tag_713_; 
v___x_712_ = lean_box(0);
v_tag_713_ = 0;
struct lean_results_1 _res = {v___x_712_, v_tag_713_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg___boxed(lean_object* v_e_732_, lean_object* v_a_733_, lean_object* v_a_734_, lean_object* v_a_735_, lean_object* v_a_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_){
_start:
{
lean_object* v_res_742_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg(v_e_732_, v_a_733_, v_a_734_, v_a_735_, v_a_736_, v_a_737_, v_a_738_, v_a_739_, v_a_740_);
v_res_742_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_742_, 0, _res.v0);
}
lean_dec(v_a_740_);
lean_dec_ref(v_a_739_);
lean_dec(v_a_738_);
lean_dec_ref(v_a_737_);
lean_dec(v_a_736_);
lean_dec_ref(v_a_735_);
lean_dec(v_a_734_);
lean_dec(v_a_733_);
return v_res_742_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId(lean_object* v_e_743_, lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_, lean_object* v_a_754_){
_start:
{
return l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg(v_e_743_, v_a_744_, v_a_745_, v_a_749_, v_a_750_, v_a_751_, v_a_752_, v_a_753_, v_a_754_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___boxed(lean_object* v_e_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_, lean_object* v_a_768_, lean_object* v_a_769_, lean_object* v_a_770_){
_start:
{
lean_object* v_res_771_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId(v_e_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_, v_a_767_, v_a_768_, v_a_769_);
v_res_771_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_771_, 0, _res.v0);
}
lean_dec(v_a_769_);
lean_dec_ref(v_a_768_);
lean_dec(v_a_767_);
lean_dec_ref(v_a_766_);
lean_dec(v_a_765_);
lean_dec_ref(v_a_764_);
lean_dec(v_a_763_);
lean_dec_ref(v_a_762_);
lean_dec(v_a_761_);
lean_dec(v_a_760_);
lean_dec(v_a_759_);
return v_res_771_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0(lean_object* v_00_u03b2_772_, lean_object* v_x_773_, lean_object* v_x_774_, lean_object* v_x_775_){
_start:
{
lean_object* v___x_776_; 
v___x_776_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0___redArg(v_x_773_, v_x_774_, v_x_775_);
return v___x_776_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0(lean_object* v_00_u03b2_777_, lean_object* v_x_778_, size_t v_x_779_, size_t v_x_780_, lean_object* v_x_781_, lean_object* v_x_782_){
_start:
{
lean_object* v___x_783_; 
v___x_783_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___redArg(v_x_778_, v_x_779_, v_x_780_, v_x_781_, v_x_782_);
return v___x_783_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0___boxed(lean_object* v_00_u03b2_784_, lean_object* v_x_785_, lean_object* v_x_786_, lean_object* v_x_787_, lean_object* v_x_788_, lean_object* v_x_789_){
_start:
{
size_t v_x_6250__boxed_790_; size_t v_x_6251__boxed_791_; lean_object* v_res_792_; 
v_x_6250__boxed_790_ = lean_unbox_usize(v_x_786_);
lean_dec(v_x_786_);
v_x_6251__boxed_791_ = lean_unbox_usize(v_x_787_);
lean_dec(v_x_787_);
v_res_792_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0(v_00_u03b2_784_, v_x_785_, v_x_6250__boxed_790_, v_x_6251__boxed_791_, v_x_788_, v_x_789_);
return v_res_792_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_793_, lean_object* v_n_794_, lean_object* v_k_795_, lean_object* v_v_796_){
_start:
{
lean_object* v___x_797_; 
v___x_797_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1___redArg(v_n_794_, v_k_795_, v_v_796_);
return v___x_797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_798_, size_t v_depth_799_, lean_object* v_keys_800_, lean_object* v_vals_801_, lean_object* v_heq_802_, lean_object* v_i_803_, lean_object* v_entries_804_){
_start:
{
lean_object* v___x_805_; 
v___x_805_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___redArg(v_depth_799_, v_keys_800_, v_vals_801_, v_i_803_, v_entries_804_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_806_, lean_object* v_depth_807_, lean_object* v_keys_808_, lean_object* v_vals_809_, lean_object* v_heq_810_, lean_object* v_i_811_, lean_object* v_entries_812_){
_start:
{
size_t v_depth_boxed_813_; lean_object* v_res_814_; 
v_depth_boxed_813_ = lean_unbox_usize(v_depth_807_);
lean_dec(v_depth_807_);
v_res_814_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__2(v_00_u03b2_806_, v_depth_boxed_813_, v_keys_808_, v_vals_809_, v_heq_810_, v_i_811_, v_entries_812_);
lean_dec_ref(v_vals_809_);
lean_dec_ref(v_keys_808_);
return v_res_814_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_815_, lean_object* v_x_816_, lean_object* v_x_817_, lean_object* v_x_818_, lean_object* v_x_819_){
_start:
{
lean_object* v___x_820_; 
v___x_820_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0_spec__0_spec__1_spec__2___redArg(v_x_816_, v_x_817_, v_x_818_, v_x_819_);
return v___x_820_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar___lam__0(lean_object* v_a_821_, lean_object* v_e_822_, lean_object* v___x_823_, lean_object* v_s_824_){
_start:
{
lean_object* v_structs_825_; lean_object* v_typeIdOf_826_; lean_object* v_exprToStructId_827_; lean_object* v_exprToStructIdEntries_828_; lean_object* v_forbiddenNatModules_829_; lean_object* v_natStructs_830_; lean_object* v_natTypeIdOf_831_; lean_object* v_exprToNatStructId_832_; lean_object* v___x_833_; uint8_t v___x_834_; 
v_structs_825_ = lean_ctor_get(v_s_824_, 0);
v_typeIdOf_826_ = lean_ctor_get(v_s_824_, 1);
v_exprToStructId_827_ = lean_ctor_get(v_s_824_, 2);
v_exprToStructIdEntries_828_ = lean_ctor_get(v_s_824_, 3);
v_forbiddenNatModules_829_ = lean_ctor_get(v_s_824_, 4);
v_natStructs_830_ = lean_ctor_get(v_s_824_, 5);
v_natTypeIdOf_831_ = lean_ctor_get(v_s_824_, 6);
v_exprToNatStructId_832_ = lean_ctor_get(v_s_824_, 7);
v___x_833_ = lean_array_get_size(v_natStructs_830_);
v___x_834_ = lean_nat_dec_lt(v_a_821_, v___x_833_);
if (v___x_834_ == 0)
{
lean_dec_ref(v___x_823_);
lean_dec_ref(v_e_822_);
return v_s_824_;
}
else
{
lean_object* v___x_836_; uint8_t v_isShared_837_; uint8_t v_isSharedCheck_871_; 
lean_inc_ref(v_exprToNatStructId_832_);
lean_inc_ref(v_natTypeIdOf_831_);
lean_inc_ref(v_natStructs_830_);
lean_inc_ref(v_forbiddenNatModules_829_);
lean_inc_ref(v_exprToStructIdEntries_828_);
lean_inc_ref(v_exprToStructId_827_);
lean_inc_ref(v_typeIdOf_826_);
lean_inc_ref(v_structs_825_);
v_isSharedCheck_871_ = !lean_is_exclusive(v_s_824_);
if (v_isSharedCheck_871_ == 0)
{
lean_object* v_unused_872_; lean_object* v_unused_873_; lean_object* v_unused_874_; lean_object* v_unused_875_; lean_object* v_unused_876_; lean_object* v_unused_877_; lean_object* v_unused_878_; lean_object* v_unused_879_; 
v_unused_872_ = lean_ctor_get(v_s_824_, 7);
lean_dec(v_unused_872_);
v_unused_873_ = lean_ctor_get(v_s_824_, 6);
lean_dec(v_unused_873_);
v_unused_874_ = lean_ctor_get(v_s_824_, 5);
lean_dec(v_unused_874_);
v_unused_875_ = lean_ctor_get(v_s_824_, 4);
lean_dec(v_unused_875_);
v_unused_876_ = lean_ctor_get(v_s_824_, 3);
lean_dec(v_unused_876_);
v_unused_877_ = lean_ctor_get(v_s_824_, 2);
lean_dec(v_unused_877_);
v_unused_878_ = lean_ctor_get(v_s_824_, 1);
lean_dec(v_unused_878_);
v_unused_879_ = lean_ctor_get(v_s_824_, 0);
lean_dec(v_unused_879_);
v___x_836_ = v_s_824_;
v_isShared_837_ = v_isSharedCheck_871_;
goto v_resetjp_835_;
}
else
{
lean_dec(v_s_824_);
v___x_836_ = lean_box(0);
v_isShared_837_ = v_isSharedCheck_871_;
goto v_resetjp_835_;
}
v_resetjp_835_:
{
lean_object* v_v_838_; lean_object* v_id_839_; lean_object* v_structId_840_; lean_object* v_type_841_; lean_object* v_u_842_; lean_object* v_natModuleInst_843_; lean_object* v_leInst_x3f_844_; lean_object* v_ltInst_x3f_845_; lean_object* v_lawfulOrderLTInst_x3f_846_; lean_object* v_isPreorderInst_x3f_847_; lean_object* v_orderedAddInst_x3f_848_; lean_object* v_isLinearInst_x3f_849_; lean_object* v_addRightCancelInst_x3f_850_; lean_object* v_rfl__q_851_; lean_object* v_zero_852_; lean_object* v_toQFn_853_; lean_object* v_addFn_854_; lean_object* v_smulFn_855_; lean_object* v_termMap_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_870_; 
v_v_838_ = lean_array_fget(v_natStructs_830_, v_a_821_);
v_id_839_ = lean_ctor_get(v_v_838_, 0);
v_structId_840_ = lean_ctor_get(v_v_838_, 1);
v_type_841_ = lean_ctor_get(v_v_838_, 2);
v_u_842_ = lean_ctor_get(v_v_838_, 3);
v_natModuleInst_843_ = lean_ctor_get(v_v_838_, 4);
v_leInst_x3f_844_ = lean_ctor_get(v_v_838_, 5);
v_ltInst_x3f_845_ = lean_ctor_get(v_v_838_, 6);
v_lawfulOrderLTInst_x3f_846_ = lean_ctor_get(v_v_838_, 7);
v_isPreorderInst_x3f_847_ = lean_ctor_get(v_v_838_, 8);
v_orderedAddInst_x3f_848_ = lean_ctor_get(v_v_838_, 9);
v_isLinearInst_x3f_849_ = lean_ctor_get(v_v_838_, 10);
v_addRightCancelInst_x3f_850_ = lean_ctor_get(v_v_838_, 11);
v_rfl__q_851_ = lean_ctor_get(v_v_838_, 12);
v_zero_852_ = lean_ctor_get(v_v_838_, 13);
v_toQFn_853_ = lean_ctor_get(v_v_838_, 14);
v_addFn_854_ = lean_ctor_get(v_v_838_, 15);
v_smulFn_855_ = lean_ctor_get(v_v_838_, 16);
v_termMap_856_ = lean_ctor_get(v_v_838_, 17);
v_isSharedCheck_870_ = !lean_is_exclusive(v_v_838_);
if (v_isSharedCheck_870_ == 0)
{
v___x_858_ = v_v_838_;
v_isShared_859_ = v_isSharedCheck_870_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_termMap_856_);
lean_inc(v_smulFn_855_);
lean_inc(v_addFn_854_);
lean_inc(v_toQFn_853_);
lean_inc(v_zero_852_);
lean_inc(v_rfl__q_851_);
lean_inc(v_addRightCancelInst_x3f_850_);
lean_inc(v_isLinearInst_x3f_849_);
lean_inc(v_orderedAddInst_x3f_848_);
lean_inc(v_isPreorderInst_x3f_847_);
lean_inc(v_lawfulOrderLTInst_x3f_846_);
lean_inc(v_ltInst_x3f_845_);
lean_inc(v_leInst_x3f_844_);
lean_inc(v_natModuleInst_843_);
lean_inc(v_u_842_);
lean_inc(v_type_841_);
lean_inc(v_structId_840_);
lean_inc(v_id_839_);
lean_dec(v_v_838_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_870_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
lean_object* v___x_860_; lean_object* v_xs_x27_861_; lean_object* v___x_862_; lean_object* v___x_864_; 
v___x_860_ = lean_box(0);
v_xs_x27_861_ = lean_array_fset(v_natStructs_830_, v_a_821_, v___x_860_);
v___x_862_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0___redArg(v_termMap_856_, v_e_822_, v___x_823_);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 17, v___x_862_);
v___x_864_ = v___x_858_;
goto v_reusejp_863_;
}
else
{
lean_object* v_reuseFailAlloc_869_; 
v_reuseFailAlloc_869_ = lean_alloc_ctor(0, 18, 0);
lean_ctor_set(v_reuseFailAlloc_869_, 0, v_id_839_);
lean_ctor_set(v_reuseFailAlloc_869_, 1, v_structId_840_);
lean_ctor_set(v_reuseFailAlloc_869_, 2, v_type_841_);
lean_ctor_set(v_reuseFailAlloc_869_, 3, v_u_842_);
lean_ctor_set(v_reuseFailAlloc_869_, 4, v_natModuleInst_843_);
lean_ctor_set(v_reuseFailAlloc_869_, 5, v_leInst_x3f_844_);
lean_ctor_set(v_reuseFailAlloc_869_, 6, v_ltInst_x3f_845_);
lean_ctor_set(v_reuseFailAlloc_869_, 7, v_lawfulOrderLTInst_x3f_846_);
lean_ctor_set(v_reuseFailAlloc_869_, 8, v_isPreorderInst_x3f_847_);
lean_ctor_set(v_reuseFailAlloc_869_, 9, v_orderedAddInst_x3f_848_);
lean_ctor_set(v_reuseFailAlloc_869_, 10, v_isLinearInst_x3f_849_);
lean_ctor_set(v_reuseFailAlloc_869_, 11, v_addRightCancelInst_x3f_850_);
lean_ctor_set(v_reuseFailAlloc_869_, 12, v_rfl__q_851_);
lean_ctor_set(v_reuseFailAlloc_869_, 13, v_zero_852_);
lean_ctor_set(v_reuseFailAlloc_869_, 14, v_toQFn_853_);
lean_ctor_set(v_reuseFailAlloc_869_, 15, v_addFn_854_);
lean_ctor_set(v_reuseFailAlloc_869_, 16, v_smulFn_855_);
lean_ctor_set(v_reuseFailAlloc_869_, 17, v___x_862_);
v___x_864_ = v_reuseFailAlloc_869_;
goto v_reusejp_863_;
}
v_reusejp_863_:
{
lean_object* v___x_865_; lean_object* v___x_867_; 
v___x_865_ = lean_array_fset(v_xs_x27_861_, v_a_821_, v___x_864_);
if (v_isShared_837_ == 0)
{
lean_ctor_set(v___x_836_, 5, v___x_865_);
v___x_867_ = v___x_836_;
goto v_reusejp_866_;
}
else
{
lean_object* v_reuseFailAlloc_868_; 
v_reuseFailAlloc_868_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_868_, 0, v_structs_825_);
lean_ctor_set(v_reuseFailAlloc_868_, 1, v_typeIdOf_826_);
lean_ctor_set(v_reuseFailAlloc_868_, 2, v_exprToStructId_827_);
lean_ctor_set(v_reuseFailAlloc_868_, 3, v_exprToStructIdEntries_828_);
lean_ctor_set(v_reuseFailAlloc_868_, 4, v_forbiddenNatModules_829_);
lean_ctor_set(v_reuseFailAlloc_868_, 5, v___x_865_);
lean_ctor_set(v_reuseFailAlloc_868_, 6, v_natTypeIdOf_831_);
lean_ctor_set(v_reuseFailAlloc_868_, 7, v_exprToNatStructId_832_);
v___x_867_ = v_reuseFailAlloc_868_;
goto v_reusejp_866_;
}
v_reusejp_866_:
{
return v___x_867_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar___lam__0___boxed(lean_object* v_a_880_, lean_object* v_e_881_, lean_object* v___x_882_, lean_object* v_s_883_){
_start:
{
lean_object* v_res_884_; 
v_res_884_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar___lam__0(v_a_880_, v_e_881_, v___x_882_, v_s_883_);
lean_dec(v_a_880_);
return v_res_884_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(lean_object* v_e_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_, lean_object* v_a_893_, lean_object* v_a_894_, lean_object* v_a_895_, lean_object* v_a_896_){
_start:
{
lean_object* v___y_898_; uint8_t v___y_899_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_);
v___y_898_ = _res.v0;
v___y_899_ = _res.v1;
}
if (v___y_899_ == 0)
{
lean_object* v_termMap_900_; lean_object* v___x_901_; 
v_termMap_900_ = lean_ctor_get(v___y_898_, 17);
lean_inc_ref(v_termMap_900_);
lean_dec(v___y_898_);
v___x_901_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg(v_termMap_900_, v_e_885_);
lean_dec_ref(v_termMap_900_);
if (lean_obj_tag(v___x_901_) == 1)
{
lean_object* v_val_902_; uint8_t v_tag_903_; 
lean_dec_ref(v_e_885_);
v_val_902_ = lean_ctor_get(v___x_901_, 0);
lean_inc(v_val_902_);
lean_dec_ref_known(v___x_901_, 1);
v_tag_903_ = 0;
struct lean_results_1 _res = {v_val_902_, v_tag_903_};
return _res;
}
else
{
lean_object* v___y_904_; uint8_t v___y_905_; 
lean_dec(v___x_901_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_);
v___y_904_ = _res.v0;
v___y_905_ = _res.v1;
}
if (v___y_905_ == 0)
{
lean_object* v_rfl__q_906_; lean_object* v_toQFn_907_; lean_object* v___x_908_; lean_object* v___y_909_; uint8_t v___y_910_; 
v_rfl__q_906_ = lean_ctor_get(v___y_904_, 12);
lean_inc_ref(v_rfl__q_906_);
v_toQFn_907_ = lean_ctor_get(v___y_904_, 14);
lean_inc_ref(v_toQFn_907_);
lean_dec(v___y_904_);
lean_inc_ref(v_e_885_);
v___x_908_ = l_Lean_Expr_app___override(v_toQFn_907_, v_e_885_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_908_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_);
v___y_909_ = _res.v0;
v___y_910_ = _res.v1;
}
if (v___y_910_ == 0)
{
lean_object* v___y_911_; uint8_t v___y_912_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_885_, v_a_887_);
v___y_911_ = _res.v0;
v___y_912_ = _res.v1;
}
if (v___y_912_ == 0)
{
lean_object* v___x_913_; lean_object* v___x_914_; 
v___x_913_ = lean_box(0);
lean_inc(v___y_909_);
v___x_914_ = lean_grind_internalize(v___y_909_, v___y_911_, v___x_913_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_);
if (lean_ptr_tag(v___x_914_) == 0)
{
lean_object* v___x_915_; lean_object* v___x_916_; lean_object* v___f_917_; lean_object* v___x_918_; lean_object* v___y_919_; uint8_t v___y_920_; 
lean_dec_ref_known(v___x_914_, 1);
lean_inc(v___y_909_);
v___x_915_ = l_Lean_Expr_app___override(v_rfl__q_906_, v___y_909_);
v___x_916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_916_, 0, v___y_909_);
lean_ctor_set(v___x_916_, 1, v___x_915_);
lean_inc_ref(v___x_916_);
lean_inc_ref(v_e_885_);
lean_inc(v_a_886_);
v___f_917_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar___lam__0___boxed), 4, 3);
lean_closure_set(v___f_917_, 0, v_a_886_);
lean_closure_set(v___f_917_, 1, v_e_885_);
lean_closure_set(v___f_917_, 2, v___x_916_);
v___x_918_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_918_, v___f_917_, v_a_887_);
v___y_919_ = _res.v0;
v___y_920_ = _res.v1;
}
if (v___y_920_ == 0)
{
lean_object* v___y_921_; uint8_t v___y_922_; 
lean_dec(v___y_919_);
lean_inc_ref(v_e_885_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg(v_e_885_, v_a_886_, v_a_887_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_);
v___y_921_ = _res.v0;
v___y_922_ = _res.v1;
}
if (v___y_922_ == 0)
{
lean_object* v___y_923_; uint8_t v___y_924_; 
lean_dec(v___y_921_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SolverExtension_markTerm___redArg(v___x_918_, v_e_885_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_, v_a_893_, v_a_894_, v_a_895_, v_a_896_);
v___y_923_ = _res.v0;
v___y_924_ = _res.v1;
}
if (v___y_924_ == 0)
{
uint8_t v_tag_925_; 
lean_dec(v___y_923_);
v_tag_925_ = 0;
struct lean_results_1 _res = {v___x_916_, v_tag_925_};
return _res;
}
else
{
uint8_t v_tag_926_; 
lean_dec_ref_known(v___x_916_, 2);
v_tag_926_ = 1;
struct lean_results_1 _res = {v___y_923_, v_tag_926_};
return _res;
}
}
else
{
uint8_t v_tag_927_; 
lean_dec_ref_known(v___x_916_, 2);
lean_dec_ref(v_e_885_);
v_tag_927_ = 1;
struct lean_results_1 _res = {v___y_921_, v_tag_927_};
return _res;
}
}
else
{
uint8_t v_tag_928_; 
lean_dec_ref_known(v___x_916_, 2);
lean_dec_ref(v_e_885_);
v_tag_928_ = 1;
struct lean_results_1 _res = {v___y_919_, v_tag_928_};
return _res;
}
}
else
{
lean_object* v_a_929_; uint8_t v_tag_930_; 
lean_dec(v___y_909_);
lean_dec_ref(v_rfl__q_906_);
lean_dec_ref(v_e_885_);
v_a_929_ = lean_ctor_get(v___x_914_, 0);
lean_inc(v_a_929_);
lean_dec_ref_known(v___x_914_, 1);
v_tag_930_ = 1;
struct lean_results_1 _res = {v_a_929_, v_tag_930_};
return _res;
}
}
else
{
uint8_t v_tag_931_; 
lean_dec(v___y_909_);
lean_dec_ref(v_rfl__q_906_);
lean_dec_ref(v_e_885_);
v_tag_931_ = 1;
struct lean_results_1 _res = {v___y_911_, v_tag_931_};
return _res;
}
}
else
{
uint8_t v_tag_932_; 
lean_dec_ref(v_rfl__q_906_);
lean_dec_ref(v_e_885_);
v_tag_932_ = 1;
struct lean_results_1 _res = {v___y_909_, v_tag_932_};
return _res;
}
}
else
{
uint8_t v_tag_933_; 
lean_dec_ref(v_e_885_);
v_tag_933_ = 1;
struct lean_results_1 _res = {v___y_904_, v_tag_933_};
return _res;
}
}
}
else
{
uint8_t v_tag_934_; 
lean_dec_ref(v_e_885_);
v_tag_934_ = 1;
struct lean_results_1 _res = {v___y_898_, v_tag_934_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar___boxed(lean_object* v_e_935_, lean_object* v_a_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_, lean_object* v_a_947_){
_start:
{
lean_object* v_res_948_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_935_, v_a_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v_res_948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_948_, 0, _res.v0);
}
lean_dec(v_a_946_);
lean_dec_ref(v_a_945_);
lean_dec(v_a_944_);
lean_dec_ref(v_a_943_);
lean_dec(v_a_942_);
lean_dec_ref(v_a_941_);
lean_dec(v_a_940_);
lean_dec_ref(v_a_939_);
lean_dec(v_a_938_);
lean_dec(v_a_937_);
lean_dec(v_a_936_);
return v_res_948_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isAddInst(lean_object* v_natStruct_949_, lean_object* v_inst_950_){
_start:
{
lean_object* v_addFn_951_; lean_object* v___x_952_; size_t v___x_953_; size_t v___x_954_; uint8_t v___x_955_; 
v_addFn_951_ = lean_ctor_get(v_natStruct_949_, 15);
v___x_952_ = l_Lean_Expr_appArg_x21(v_addFn_951_);
v___x_953_ = lean_ptr_addr(v___x_952_);
lean_dec_ref(v___x_952_);
v___x_954_ = lean_ptr_addr(v_inst_950_);
v___x_955_ = lean_usize_dec_eq(v___x_953_, v___x_954_);
return v___x_955_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isAddInst___boxed(lean_object* v_natStruct_956_, lean_object* v_inst_957_){
_start:
{
uint8_t v_res_958_; lean_object* v_r_959_; 
v_res_958_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isAddInst(v_natStruct_956_, v_inst_957_);
lean_dec_ref(v_inst_957_);
lean_dec_ref(v_natStruct_956_);
v_r_959_ = lean_box(v_res_958_);
return v_r_959_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isZeroInst(lean_object* v_natStruct_960_, lean_object* v_inst_961_){
_start:
{
lean_object* v_zero_962_; lean_object* v___x_963_; size_t v___x_964_; size_t v___x_965_; uint8_t v___x_966_; 
v_zero_962_ = lean_ctor_get(v_natStruct_960_, 13);
v___x_963_ = l_Lean_Expr_appArg_x21(v_zero_962_);
v___x_964_ = lean_ptr_addr(v___x_963_);
lean_dec_ref(v___x_963_);
v___x_965_ = lean_ptr_addr(v_inst_961_);
v___x_966_ = lean_usize_dec_eq(v___x_964_, v___x_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isZeroInst___boxed(lean_object* v_natStruct_967_, lean_object* v_inst_968_){
_start:
{
uint8_t v_res_969_; lean_object* v_r_970_; 
v_res_969_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isZeroInst(v_natStruct_967_, v_inst_968_);
lean_dec_ref(v_inst_968_);
lean_dec_ref(v_natStruct_967_);
v_r_970_ = lean_box(v_res_969_);
return v_r_970_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isSMulInst(lean_object* v_natStruct_971_, lean_object* v_inst_972_){
_start:
{
lean_object* v_smulFn_973_; lean_object* v___x_974_; size_t v___x_975_; size_t v___x_976_; uint8_t v___x_977_; 
v_smulFn_973_ = lean_ctor_get(v_natStruct_971_, 16);
v___x_974_ = l_Lean_Expr_appArg_x21(v_smulFn_973_);
v___x_975_ = lean_ptr_addr(v___x_974_);
lean_dec_ref(v___x_974_);
v___x_976_ = lean_ptr_addr(v_inst_972_);
v___x_977_ = lean_usize_dec_eq(v___x_975_, v___x_976_);
return v___x_977_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isSMulInst___boxed(lean_object* v_natStruct_978_, lean_object* v_inst_979_){
_start:
{
uint8_t v_res_980_; lean_object* v_r_981_; 
v_res_980_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isSMulInst(v_natStruct_978_, v_inst_979_);
lean_dec_ref(v_inst_979_);
lean_dec_ref(v_natStruct_978_);
v_r_981_ = lean_box(v_res_980_);
return v_r_981_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27(lean_object* v_e_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_, lean_object* v_a_1033_, lean_object* v_a_1034_, lean_object* v_a_1035_, lean_object* v_a_1036_, lean_object* v_a_1037_, lean_object* v_a_1038_){
_start:
{
lean_object* v___y_1040_; uint8_t v___y_1041_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_OfNatModuleM_getStruct(v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
v___y_1040_ = _res.v0;
v___y_1041_ = _res.v1;
}
if (v___y_1041_ == 0)
{
lean_object* v___y_1042_; uint8_t v___y_1043_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
v___y_1042_ = _res.v0;
v___y_1043_ = _res.v1;
}
if (v___y_1043_ == 0)
{
lean_object* v___y_1044_; uint8_t v___y_1045_; 
lean_inc_ref(v_e_1027_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1027_, v_a_1036_);
v___y_1044_ = _res.v0;
v___y_1045_ = _res.v1;
}
if (v___y_1045_ == 0)
{
lean_object* v___x_1046_; uint8_t v___x_1047_; 
v___x_1046_ = l_Lean_Expr_cleanupAnnotations(v___y_1044_);
lean_dec(v___y_1044_);
v___x_1047_ = l_Lean_Expr_isApp(v___x_1046_);
if (v___x_1047_ == 0)
{
lean_dec_ref(v___x_1046_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v___x_1050_; uint8_t v___x_1051_; 
v___x_1050_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1046_);
v___x_1051_ = l_Lean_Expr_isApp(v___x_1050_);
if (v___x_1051_ == 0)
{
lean_dec_ref(v___x_1050_);
lean_dec_ref(v___x_1046_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v_arg_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v___x_1057_; 
v_arg_1054_ = lean_ctor_get(v___x_1046_, 1);
lean_inc_ref(v_arg_1054_);
lean_dec_ref(v___x_1046_);
v___x_1055_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1050_);
v___x_1056_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__2));
v___x_1057_ = l_Lean_Expr_isConstOf(v___x_1055_, v___x_1056_);
if (v___x_1057_ == 0)
{
uint8_t v___x_1058_; 
v___x_1058_ = l_Lean_Expr_isApp(v___x_1055_);
if (v___x_1058_ == 0)
{
lean_dec_ref(v___x_1055_);
lean_dec_ref(v_arg_1054_);
lean_dec_ref(v___x_1050_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v___x_1061_; lean_object* v___x_1062_; uint8_t v___x_1063_; 
v___x_1061_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1055_);
v___x_1062_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__5));
v___x_1063_ = l_Lean_Expr_isConstOf(v___x_1061_, v___x_1062_);
if (v___x_1063_ == 0)
{
uint8_t v___x_1064_; 
v___x_1064_ = l_Lean_Expr_isApp(v___x_1061_);
if (v___x_1064_ == 0)
{
lean_dec_ref(v___x_1061_);
lean_dec_ref(v___x_1055_);
lean_dec_ref(v_arg_1054_);
lean_dec_ref(v___x_1050_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v___x_1067_; uint8_t v___x_1068_; 
v___x_1067_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1061_);
lean_dec_ref(v___x_1061_);
v___x_1068_ = l_Lean_Expr_isApp(v___x_1067_);
if (v___x_1068_ == 0)
{
lean_dec_ref(v___x_1067_);
lean_dec_ref(v___x_1055_);
lean_dec_ref(v_arg_1054_);
lean_dec_ref(v___x_1050_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v___x_1071_; uint8_t v___x_1072_; 
v___x_1071_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1067_);
lean_dec_ref(v___x_1067_);
v___x_1072_ = l_Lean_Expr_isApp(v___x_1071_);
if (v___x_1072_ == 0)
{
lean_dec_ref(v___x_1071_);
lean_dec_ref(v___x_1055_);
lean_dec_ref(v_arg_1054_);
lean_dec_ref(v___x_1050_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v_arg_1075_; lean_object* v_arg_1076_; lean_object* v___x_1077_; lean_object* v___x_1078_; uint8_t v___x_1079_; 
v_arg_1075_ = lean_ctor_get(v___x_1050_, 1);
lean_inc_ref(v_arg_1075_);
lean_dec_ref(v___x_1050_);
v_arg_1076_ = lean_ctor_get(v___x_1055_, 1);
lean_inc_ref(v_arg_1076_);
lean_dec_ref(v___x_1055_);
v___x_1077_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1071_);
lean_dec_ref(v___x_1071_);
v___x_1078_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__8));
v___x_1079_ = l_Lean_Expr_isConstOf(v___x_1077_, v___x_1078_);
if (v___x_1079_ == 0)
{
lean_object* v___x_1080_; uint8_t v___x_1081_; 
v___x_1080_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__11));
v___x_1081_ = l_Lean_Expr_isConstOf(v___x_1077_, v___x_1080_);
lean_dec_ref(v___x_1077_);
if (v___x_1081_ == 0)
{
lean_dec_ref(v_arg_1076_);
lean_dec_ref(v_arg_1075_);
lean_dec_ref(v_arg_1054_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
uint8_t v___x_1084_; 
v___x_1084_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isAddInst(v___y_1042_, v_arg_1076_);
lean_dec_ref(v_arg_1076_);
if (v___x_1084_ == 0)
{
lean_dec_ref(v_arg_1075_);
lean_dec_ref(v_arg_1054_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v___y_1087_; uint8_t v___y_1088_; 
lean_dec_ref(v_e_1027_);
lean_inc_ref(v_arg_1075_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27(v_arg_1075_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
v___y_1087_ = _res.v0;
v___y_1088_ = _res.v1;
}
if (v___y_1088_ == 0)
{
lean_object* v_fst_1089_; lean_object* v_snd_1090_; lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1118_; 
v_fst_1089_ = lean_ctor_get(v___y_1087_, 0);
v_snd_1090_ = lean_ctor_get(v___y_1087_, 1);
v_isSharedCheck_1118_ = !lean_is_exclusive(v___y_1087_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1092_ = v___y_1087_;
v_isShared_1093_ = v_isSharedCheck_1118_;
goto v_resetjp_1091_;
}
else
{
lean_inc(v_snd_1090_);
lean_inc(v_fst_1089_);
lean_dec(v___y_1087_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1118_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___y_1094_; uint8_t v___y_1095_; 
lean_inc_ref(v_arg_1054_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27(v_arg_1054_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
v___y_1094_ = _res.v0;
v___y_1095_ = _res.v1;
}
if (v___y_1095_ == 0)
{
lean_object* v_fst_1096_; lean_object* v_snd_1097_; lean_object* v___x_1099_; uint8_t v_isShared_1100_; uint8_t v_isSharedCheck_1117_; 
v_fst_1096_ = lean_ctor_get(v___y_1094_, 0);
v_snd_1097_ = lean_ctor_get(v___y_1094_, 1);
v_isSharedCheck_1117_ = !lean_is_exclusive(v___y_1094_);
if (v_isSharedCheck_1117_ == 0)
{
v___x_1099_ = v___y_1094_;
v_isShared_1100_ = v_isSharedCheck_1117_;
goto v_resetjp_1098_;
}
else
{
lean_inc(v_snd_1097_);
lean_inc(v_fst_1096_);
lean_dec(v___y_1094_);
v___x_1099_ = lean_box(0);
v_isShared_1100_ = v_isSharedCheck_1117_;
goto v_resetjp_1098_;
}
v_resetjp_1098_:
{
lean_object* v_addFn_1101_; lean_object* v_type_1102_; lean_object* v_u_1103_; lean_object* v_natModuleInst_1104_; lean_object* v___x_1105_; lean_object* v___x_1106_; lean_object* v___x_1107_; lean_object* v___x_1109_; 
v_addFn_1101_ = lean_ctor_get(v___y_1040_, 22);
lean_inc_ref(v_addFn_1101_);
lean_dec(v___y_1040_);
v_type_1102_ = lean_ctor_get(v___y_1042_, 2);
lean_inc_ref(v_type_1102_);
v_u_1103_ = lean_ctor_get(v___y_1042_, 3);
lean_inc(v_u_1103_);
v_natModuleInst_1104_ = lean_ctor_get(v___y_1042_, 4);
lean_inc_ref(v_natModuleInst_1104_);
lean_dec(v___y_1042_);
lean_inc(v_fst_1096_);
lean_inc(v_fst_1089_);
v___x_1105_ = l_Lean_mkAppB(v_addFn_1101_, v_fst_1089_, v_fst_1096_);
v___x_1106_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__17));
v___x_1107_ = lean_box(0);
if (v_isShared_1093_ == 0)
{
lean_ctor_set_tag(v___x_1092_, 1);
lean_ctor_set(v___x_1092_, 1, v___x_1107_);
lean_ctor_set(v___x_1092_, 0, v_u_1103_);
v___x_1109_ = v___x_1092_;
goto v_reusejp_1108_;
}
else
{
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v_u_1103_);
lean_ctor_set(v_reuseFailAlloc_1116_, 1, v___x_1107_);
v___x_1109_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1108_;
}
v_reusejp_1108_:
{
lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1113_; 
v___x_1110_ = l_Lean_mkConst(v___x_1106_, v___x_1109_);
v___x_1111_ = l_Lean_mkApp8(v___x_1110_, v_type_1102_, v_natModuleInst_1104_, v_arg_1075_, v_arg_1054_, v_fst_1089_, v_fst_1096_, v_snd_1090_, v_snd_1097_);
if (v_isShared_1100_ == 0)
{
lean_ctor_set(v___x_1099_, 1, v___x_1111_);
lean_ctor_set(v___x_1099_, 0, v___x_1105_);
v___x_1113_ = v___x_1099_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1115_; 
v_reuseFailAlloc_1115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1115_, 0, v___x_1105_);
lean_ctor_set(v_reuseFailAlloc_1115_, 1, v___x_1111_);
v___x_1113_ = v_reuseFailAlloc_1115_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
uint8_t v_tag_1114_; 
v_tag_1114_ = 0;
struct lean_results_1 _res = {v___x_1113_, v_tag_1114_};
return _res;
}
}
}
}
else
{
lean_del_object(v___x_1092_);
lean_dec(v_snd_1090_);
lean_dec(v_fst_1089_);
lean_dec_ref(v_arg_1075_);
lean_dec_ref(v_arg_1054_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
struct lean_results_1 _res = {v___y_1094_, v___y_1095_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_1075_);
lean_dec_ref(v_arg_1054_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
struct lean_results_1 _res = {v___y_1087_, v___y_1088_};
return _res;
}
}
}
}
else
{
uint8_t v___x_1119_; 
lean_dec_ref(v___x_1077_);
v___x_1119_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isSMulInst(v___y_1042_, v_arg_1076_);
lean_dec_ref(v_arg_1076_);
if (v___x_1119_ == 0)
{
lean_dec_ref(v_arg_1075_);
lean_dec_ref(v_arg_1054_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v___y_1122_; uint8_t v___y_1123_; 
lean_dec_ref(v_e_1027_);
lean_inc_ref(v_arg_1054_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27(v_arg_1054_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
v___y_1122_ = _res.v0;
v___y_1123_ = _res.v1;
}
if (v___y_1123_ == 0)
{
lean_object* v_fst_1124_; lean_object* v_snd_1125_; lean_object* v___x_1127_; uint8_t v_isShared_1128_; uint8_t v_isSharedCheck_1143_; 
v_fst_1124_ = lean_ctor_get(v___y_1122_, 0);
v_snd_1125_ = lean_ctor_get(v___y_1122_, 1);
v_isSharedCheck_1143_ = !lean_is_exclusive(v___y_1122_);
if (v_isSharedCheck_1143_ == 0)
{
v___x_1127_ = v___y_1122_;
v_isShared_1128_ = v_isSharedCheck_1143_;
goto v_resetjp_1126_;
}
else
{
lean_inc(v_snd_1125_);
lean_inc(v_fst_1124_);
lean_dec(v___y_1122_);
v___x_1127_ = lean_box(0);
v_isShared_1128_ = v_isSharedCheck_1143_;
goto v_resetjp_1126_;
}
v_resetjp_1126_:
{
lean_object* v_nsmulFn_1129_; lean_object* v_type_1130_; lean_object* v_u_1131_; lean_object* v_natModuleInst_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1140_; 
v_nsmulFn_1129_ = lean_ctor_get(v___y_1040_, 24);
lean_inc_ref(v_nsmulFn_1129_);
lean_dec(v___y_1040_);
v_type_1130_ = lean_ctor_get(v___y_1042_, 2);
lean_inc_ref(v_type_1130_);
v_u_1131_ = lean_ctor_get(v___y_1042_, 3);
lean_inc(v_u_1131_);
v_natModuleInst_1132_ = lean_ctor_get(v___y_1042_, 4);
lean_inc_ref(v_natModuleInst_1132_);
lean_dec(v___y_1042_);
lean_inc(v_fst_1124_);
lean_inc_ref(v_arg_1075_);
v___x_1133_ = l_Lean_mkAppB(v_nsmulFn_1129_, v_arg_1075_, v_fst_1124_);
v___x_1134_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__19));
v___x_1135_ = lean_box(0);
v___x_1136_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1136_, 0, v_u_1131_);
lean_ctor_set(v___x_1136_, 1, v___x_1135_);
v___x_1137_ = l_Lean_mkConst(v___x_1134_, v___x_1136_);
v___x_1138_ = l_Lean_mkApp6(v___x_1137_, v_type_1130_, v_natModuleInst_1132_, v_arg_1075_, v_arg_1054_, v_fst_1124_, v_snd_1125_);
if (v_isShared_1128_ == 0)
{
lean_ctor_set(v___x_1127_, 1, v___x_1138_);
lean_ctor_set(v___x_1127_, 0, v___x_1133_);
v___x_1140_ = v___x_1127_;
goto v_reusejp_1139_;
}
else
{
lean_object* v_reuseFailAlloc_1142_; 
v_reuseFailAlloc_1142_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1142_, 0, v___x_1133_);
lean_ctor_set(v_reuseFailAlloc_1142_, 1, v___x_1138_);
v___x_1140_ = v_reuseFailAlloc_1142_;
goto v_reusejp_1139_;
}
v_reusejp_1139_:
{
uint8_t v_tag_1141_; 
v_tag_1141_ = 0;
struct lean_results_1 _res = {v___x_1140_, v_tag_1141_};
return _res;
}
}
}
else
{
lean_dec_ref(v_arg_1075_);
lean_dec_ref(v_arg_1054_);
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
struct lean_results_1 _res = {v___y_1122_, v___y_1123_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v_type_1144_; lean_object* v_u_1145_; lean_object* v_natModuleInst_1146_; lean_object* v_zero_1147_; lean_object* v___y_1148_; uint8_t v___y_1149_; 
lean_dec_ref(v___x_1061_);
lean_dec_ref(v___x_1055_);
lean_dec_ref(v_arg_1054_);
lean_dec_ref(v___x_1050_);
v_type_1144_ = lean_ctor_get(v___y_1042_, 2);
lean_inc_ref(v_type_1144_);
v_u_1145_ = lean_ctor_get(v___y_1042_, 3);
lean_inc(v_u_1145_);
v_natModuleInst_1146_ = lean_ctor_get(v___y_1042_, 4);
lean_inc_ref(v_natModuleInst_1146_);
v_zero_1147_ = lean_ctor_get(v___y_1042_, 13);
lean_inc_ref(v_zero_1147_);
lean_dec(v___y_1042_);
lean_inc_ref(v_e_1027_);
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqD(v_e_1027_, v_zero_1147_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
v___y_1148_ = _res.v0;
v___y_1149_ = _res.v1;
}
if (v___y_1149_ == 0)
{
uint8_t v___x_1150_; 
v___x_1150_ = lean_unbox(v___y_1148_);
lean_dec(v___y_1148_);
if (v___x_1150_ == 0)
{
lean_dec_ref(v_natModuleInst_1146_);
lean_dec(v_u_1145_);
lean_dec_ref(v_type_1144_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v_zero_1153_; lean_object* v___x_1154_; lean_object* v___x_1155_; lean_object* v___x_1156_; lean_object* v___x_1157_; lean_object* v___x_1158_; lean_object* v___x_1159_; uint8_t v_tag_1160_; 
lean_dec_ref(v_e_1027_);
v_zero_1153_ = lean_ctor_get(v___y_1040_, 17);
lean_inc_ref(v_zero_1153_);
lean_dec(v___y_1040_);
v___x_1154_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21));
v___x_1155_ = lean_box(0);
v___x_1156_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1156_, 0, v_u_1145_);
lean_ctor_set(v___x_1156_, 1, v___x_1155_);
v___x_1157_ = l_Lean_mkConst(v___x_1154_, v___x_1156_);
v___x_1158_ = l_Lean_mkAppB(v___x_1157_, v_type_1144_, v_natModuleInst_1146_);
v___x_1159_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1159_, 0, v_zero_1153_);
lean_ctor_set(v___x_1159_, 1, v___x_1158_);
v_tag_1160_ = 0;
struct lean_results_1 _res = {v___x_1159_, v_tag_1160_};
return _res;
}
}
else
{
uint8_t v_tag_1161_; 
lean_dec_ref(v_natModuleInst_1146_);
lean_dec(v_u_1145_);
lean_dec_ref(v_type_1144_);
lean_dec(v___y_1040_);
lean_dec_ref(v_e_1027_);
v_tag_1161_ = 1;
struct lean_results_1 _res = {v___y_1148_, v_tag_1161_};
return _res;
}
}
}
}
else
{
uint8_t v___x_1162_; 
lean_dec_ref(v___x_1055_);
lean_dec_ref(v___x_1050_);
v___x_1162_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isZeroInst(v___y_1042_, v_arg_1054_);
lean_dec_ref(v_arg_1054_);
if (v___x_1162_ == 0)
{
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_mkOfNatModuleVar(v_e_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_, v_a_1032_, v_a_1033_, v_a_1034_, v_a_1035_, v_a_1036_, v_a_1037_, v_a_1038_);
}
else
{
lean_object* v_zero_1165_; lean_object* v_type_1166_; lean_object* v_u_1167_; lean_object* v_natModuleInst_1168_; lean_object* v___x_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; uint8_t v_tag_1175_; 
lean_dec_ref(v_e_1027_);
v_zero_1165_ = lean_ctor_get(v___y_1040_, 17);
lean_inc_ref(v_zero_1165_);
lean_dec(v___y_1040_);
v_type_1166_ = lean_ctor_get(v___y_1042_, 2);
lean_inc_ref(v_type_1166_);
v_u_1167_ = lean_ctor_get(v___y_1042_, 3);
lean_inc(v_u_1167_);
v_natModuleInst_1168_ = lean_ctor_get(v___y_1042_, 4);
lean_inc_ref(v_natModuleInst_1168_);
lean_dec(v___y_1042_);
v___x_1169_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__21));
v___x_1170_ = lean_box(0);
v___x_1171_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1171_, 0, v_u_1167_);
lean_ctor_set(v___x_1171_, 1, v___x_1170_);
v___x_1172_ = l_Lean_mkConst(v___x_1169_, v___x_1171_);
v___x_1173_ = l_Lean_mkAppB(v___x_1172_, v_type_1166_, v_natModuleInst_1168_);
v___x_1174_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1174_, 0, v_zero_1165_);
lean_ctor_set(v___x_1174_, 1, v___x_1173_);
v_tag_1175_ = 0;
struct lean_results_1 _res = {v___x_1174_, v_tag_1175_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1176_; 
lean_dec(v___y_1042_);
lean_dec(v___y_1040_);
lean_dec_ref(v_e_1027_);
v_tag_1176_ = 1;
struct lean_results_1 _res = {v___y_1044_, v_tag_1176_};
return _res;
}
}
else
{
uint8_t v_tag_1177_; 
lean_dec(v___y_1040_);
lean_dec_ref(v_e_1027_);
v_tag_1177_ = 1;
struct lean_results_1 _res = {v___y_1042_, v_tag_1177_};
return _res;
}
}
else
{
uint8_t v_tag_1178_; 
lean_dec_ref(v_e_1027_);
v_tag_1178_ = 1;
struct lean_results_1 _res = {v___y_1040_, v_tag_1178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___boxed(lean_object* v_e_1179_, lean_object* v_a_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v_res_1192_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27(v_e_1179_, v_a_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_);
v_res_1192_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1192_, 0, _res.v0);
}
lean_dec(v_a_1190_);
lean_dec_ref(v_a_1189_);
lean_dec(v_a_1188_);
lean_dec_ref(v_a_1187_);
lean_dec(v_a_1186_);
lean_dec_ref(v_a_1185_);
lean_dec(v_a_1184_);
lean_dec_ref(v_a_1183_);
lean_dec(v_a_1182_);
lean_dec(v_a_1181_);
lean_dec(v_a_1180_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule___lam__0(lean_object* v___y_1193_, lean_object* v_e_1194_, lean_object* v_____x_1195_, lean_object* v_s_1196_){
_start:
{
lean_object* v_structs_1197_; lean_object* v_typeIdOf_1198_; lean_object* v_exprToStructId_1199_; lean_object* v_exprToStructIdEntries_1200_; lean_object* v_forbiddenNatModules_1201_; lean_object* v_natStructs_1202_; lean_object* v_natTypeIdOf_1203_; lean_object* v_exprToNatStructId_1204_; lean_object* v___x_1205_; uint8_t v___x_1206_; 
v_structs_1197_ = lean_ctor_get(v_s_1196_, 0);
v_typeIdOf_1198_ = lean_ctor_get(v_s_1196_, 1);
v_exprToStructId_1199_ = lean_ctor_get(v_s_1196_, 2);
v_exprToStructIdEntries_1200_ = lean_ctor_get(v_s_1196_, 3);
v_forbiddenNatModules_1201_ = lean_ctor_get(v_s_1196_, 4);
v_natStructs_1202_ = lean_ctor_get(v_s_1196_, 5);
v_natTypeIdOf_1203_ = lean_ctor_get(v_s_1196_, 6);
v_exprToNatStructId_1204_ = lean_ctor_get(v_s_1196_, 7);
v___x_1205_ = lean_array_get_size(v_natStructs_1202_);
v___x_1206_ = lean_nat_dec_lt(v___y_1193_, v___x_1205_);
if (v___x_1206_ == 0)
{
lean_dec_ref(v_____x_1195_);
lean_dec_ref(v_e_1194_);
return v_s_1196_;
}
else
{
lean_object* v___x_1208_; uint8_t v_isShared_1209_; uint8_t v_isSharedCheck_1243_; 
lean_inc_ref(v_exprToNatStructId_1204_);
lean_inc_ref(v_natTypeIdOf_1203_);
lean_inc_ref(v_natStructs_1202_);
lean_inc_ref(v_forbiddenNatModules_1201_);
lean_inc_ref(v_exprToStructIdEntries_1200_);
lean_inc_ref(v_exprToStructId_1199_);
lean_inc_ref(v_typeIdOf_1198_);
lean_inc_ref(v_structs_1197_);
v_isSharedCheck_1243_ = !lean_is_exclusive(v_s_1196_);
if (v_isSharedCheck_1243_ == 0)
{
lean_object* v_unused_1244_; lean_object* v_unused_1245_; lean_object* v_unused_1246_; lean_object* v_unused_1247_; lean_object* v_unused_1248_; lean_object* v_unused_1249_; lean_object* v_unused_1250_; lean_object* v_unused_1251_; 
v_unused_1244_ = lean_ctor_get(v_s_1196_, 7);
lean_dec(v_unused_1244_);
v_unused_1245_ = lean_ctor_get(v_s_1196_, 6);
lean_dec(v_unused_1245_);
v_unused_1246_ = lean_ctor_get(v_s_1196_, 5);
lean_dec(v_unused_1246_);
v_unused_1247_ = lean_ctor_get(v_s_1196_, 4);
lean_dec(v_unused_1247_);
v_unused_1248_ = lean_ctor_get(v_s_1196_, 3);
lean_dec(v_unused_1248_);
v_unused_1249_ = lean_ctor_get(v_s_1196_, 2);
lean_dec(v_unused_1249_);
v_unused_1250_ = lean_ctor_get(v_s_1196_, 1);
lean_dec(v_unused_1250_);
v_unused_1251_ = lean_ctor_get(v_s_1196_, 0);
lean_dec(v_unused_1251_);
v___x_1208_ = v_s_1196_;
v_isShared_1209_ = v_isSharedCheck_1243_;
goto v_resetjp_1207_;
}
else
{
lean_dec(v_s_1196_);
v___x_1208_ = lean_box(0);
v_isShared_1209_ = v_isSharedCheck_1243_;
goto v_resetjp_1207_;
}
v_resetjp_1207_:
{
lean_object* v_v_1210_; lean_object* v_id_1211_; lean_object* v_structId_1212_; lean_object* v_type_1213_; lean_object* v_u_1214_; lean_object* v_natModuleInst_1215_; lean_object* v_leInst_x3f_1216_; lean_object* v_ltInst_x3f_1217_; lean_object* v_lawfulOrderLTInst_x3f_1218_; lean_object* v_isPreorderInst_x3f_1219_; lean_object* v_orderedAddInst_x3f_1220_; lean_object* v_isLinearInst_x3f_1221_; lean_object* v_addRightCancelInst_x3f_1222_; lean_object* v_rfl__q_1223_; lean_object* v_zero_1224_; lean_object* v_toQFn_1225_; lean_object* v_addFn_1226_; lean_object* v_smulFn_1227_; lean_object* v_termMap_1228_; lean_object* v___x_1230_; uint8_t v_isShared_1231_; uint8_t v_isSharedCheck_1242_; 
v_v_1210_ = lean_array_fget(v_natStructs_1202_, v___y_1193_);
v_id_1211_ = lean_ctor_get(v_v_1210_, 0);
v_structId_1212_ = lean_ctor_get(v_v_1210_, 1);
v_type_1213_ = lean_ctor_get(v_v_1210_, 2);
v_u_1214_ = lean_ctor_get(v_v_1210_, 3);
v_natModuleInst_1215_ = lean_ctor_get(v_v_1210_, 4);
v_leInst_x3f_1216_ = lean_ctor_get(v_v_1210_, 5);
v_ltInst_x3f_1217_ = lean_ctor_get(v_v_1210_, 6);
v_lawfulOrderLTInst_x3f_1218_ = lean_ctor_get(v_v_1210_, 7);
v_isPreorderInst_x3f_1219_ = lean_ctor_get(v_v_1210_, 8);
v_orderedAddInst_x3f_1220_ = lean_ctor_get(v_v_1210_, 9);
v_isLinearInst_x3f_1221_ = lean_ctor_get(v_v_1210_, 10);
v_addRightCancelInst_x3f_1222_ = lean_ctor_get(v_v_1210_, 11);
v_rfl__q_1223_ = lean_ctor_get(v_v_1210_, 12);
v_zero_1224_ = lean_ctor_get(v_v_1210_, 13);
v_toQFn_1225_ = lean_ctor_get(v_v_1210_, 14);
v_addFn_1226_ = lean_ctor_get(v_v_1210_, 15);
v_smulFn_1227_ = lean_ctor_get(v_v_1210_, 16);
v_termMap_1228_ = lean_ctor_get(v_v_1210_, 17);
v_isSharedCheck_1242_ = !lean_is_exclusive(v_v_1210_);
if (v_isSharedCheck_1242_ == 0)
{
v___x_1230_ = v_v_1210_;
v_isShared_1231_ = v_isSharedCheck_1242_;
goto v_resetjp_1229_;
}
else
{
lean_inc(v_termMap_1228_);
lean_inc(v_smulFn_1227_);
lean_inc(v_addFn_1226_);
lean_inc(v_toQFn_1225_);
lean_inc(v_zero_1224_);
lean_inc(v_rfl__q_1223_);
lean_inc(v_addRightCancelInst_x3f_1222_);
lean_inc(v_isLinearInst_x3f_1221_);
lean_inc(v_orderedAddInst_x3f_1220_);
lean_inc(v_isPreorderInst_x3f_1219_);
lean_inc(v_lawfulOrderLTInst_x3f_1218_);
lean_inc(v_ltInst_x3f_1217_);
lean_inc(v_leInst_x3f_1216_);
lean_inc(v_natModuleInst_1215_);
lean_inc(v_u_1214_);
lean_inc(v_type_1213_);
lean_inc(v_structId_1212_);
lean_inc(v_id_1211_);
lean_dec(v_v_1210_);
v___x_1230_ = lean_box(0);
v_isShared_1231_ = v_isSharedCheck_1242_;
goto v_resetjp_1229_;
}
v_resetjp_1229_:
{
lean_object* v___x_1232_; lean_object* v_xs_x27_1233_; lean_object* v___x_1234_; lean_object* v___x_1236_; 
v___x_1232_ = lean_box(0);
v_xs_x27_1233_ = lean_array_fset(v_natStructs_1202_, v___y_1193_, v___x_1232_);
v___x_1234_ = l_Lean_PersistentHashMap_insert___at___00Lean_Meta_Grind_Arith_Linear_setTermNatStructId_spec__0___redArg(v_termMap_1228_, v_e_1194_, v_____x_1195_);
if (v_isShared_1231_ == 0)
{
lean_ctor_set(v___x_1230_, 17, v___x_1234_);
v___x_1236_ = v___x_1230_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1241_; 
v_reuseFailAlloc_1241_ = lean_alloc_ctor(0, 18, 0);
lean_ctor_set(v_reuseFailAlloc_1241_, 0, v_id_1211_);
lean_ctor_set(v_reuseFailAlloc_1241_, 1, v_structId_1212_);
lean_ctor_set(v_reuseFailAlloc_1241_, 2, v_type_1213_);
lean_ctor_set(v_reuseFailAlloc_1241_, 3, v_u_1214_);
lean_ctor_set(v_reuseFailAlloc_1241_, 4, v_natModuleInst_1215_);
lean_ctor_set(v_reuseFailAlloc_1241_, 5, v_leInst_x3f_1216_);
lean_ctor_set(v_reuseFailAlloc_1241_, 6, v_ltInst_x3f_1217_);
lean_ctor_set(v_reuseFailAlloc_1241_, 7, v_lawfulOrderLTInst_x3f_1218_);
lean_ctor_set(v_reuseFailAlloc_1241_, 8, v_isPreorderInst_x3f_1219_);
lean_ctor_set(v_reuseFailAlloc_1241_, 9, v_orderedAddInst_x3f_1220_);
lean_ctor_set(v_reuseFailAlloc_1241_, 10, v_isLinearInst_x3f_1221_);
lean_ctor_set(v_reuseFailAlloc_1241_, 11, v_addRightCancelInst_x3f_1222_);
lean_ctor_set(v_reuseFailAlloc_1241_, 12, v_rfl__q_1223_);
lean_ctor_set(v_reuseFailAlloc_1241_, 13, v_zero_1224_);
lean_ctor_set(v_reuseFailAlloc_1241_, 14, v_toQFn_1225_);
lean_ctor_set(v_reuseFailAlloc_1241_, 15, v_addFn_1226_);
lean_ctor_set(v_reuseFailAlloc_1241_, 16, v_smulFn_1227_);
lean_ctor_set(v_reuseFailAlloc_1241_, 17, v___x_1234_);
v___x_1236_ = v_reuseFailAlloc_1241_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
lean_object* v___x_1237_; lean_object* v___x_1239_; 
v___x_1237_ = lean_array_fset(v_xs_x27_1233_, v___y_1193_, v___x_1236_);
if (v_isShared_1209_ == 0)
{
lean_ctor_set(v___x_1208_, 5, v___x_1237_);
v___x_1239_ = v___x_1208_;
goto v_reusejp_1238_;
}
else
{
lean_object* v_reuseFailAlloc_1240_; 
v_reuseFailAlloc_1240_ = lean_alloc_ctor(0, 8, 0);
lean_ctor_set(v_reuseFailAlloc_1240_, 0, v_structs_1197_);
lean_ctor_set(v_reuseFailAlloc_1240_, 1, v_typeIdOf_1198_);
lean_ctor_set(v_reuseFailAlloc_1240_, 2, v_exprToStructId_1199_);
lean_ctor_set(v_reuseFailAlloc_1240_, 3, v_exprToStructIdEntries_1200_);
lean_ctor_set(v_reuseFailAlloc_1240_, 4, v_forbiddenNatModules_1201_);
lean_ctor_set(v_reuseFailAlloc_1240_, 5, v___x_1237_);
lean_ctor_set(v_reuseFailAlloc_1240_, 6, v_natTypeIdOf_1203_);
lean_ctor_set(v_reuseFailAlloc_1240_, 7, v_exprToNatStructId_1204_);
v___x_1239_ = v_reuseFailAlloc_1240_;
goto v_reusejp_1238_;
}
v_reusejp_1238_:
{
return v___x_1239_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule___lam__0___boxed(lean_object* v___y_1252_, lean_object* v_e_1253_, lean_object* v_____x_1254_, lean_object* v_s_1255_){
_start:
{
lean_object* v_res_1256_; 
v_res_1256_ = l_Lean_Meta_Grind_Arith_Linear_ofNatModule___lam__0(v___y_1252_, v_e_1253_, v_____x_1254_, v_s_1255_);
lean_dec(v___y_1252_);
return v_res_1256_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Arith_Linear_ofNatModule___closed__0(void){
_start:
{
lean_object* v___x_1257_; lean_object* v___x_1258_; 
v___x_1257_ = l_Lean_Meta_Grind_Arith_getIntModuleVirtualParent;
v___x_1258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1258_, 0, v___x_1257_);
return v___x_1258_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_ofNatModule(lean_object* v_e_1259_, lean_object* v_a_1260_, lean_object* v_a_1261_, lean_object* v_a_1262_, lean_object* v_a_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_, lean_object* v_a_1269_, lean_object* v_a_1270_){
_start:
{
lean_object* v_____x_1273_; lean_object* v_fst_1274_; lean_object* v___y_1275_; lean_object* v___y_1276_; lean_object* v___y_1277_; lean_object* v___y_1278_; lean_object* v___y_1279_; lean_object* v___y_1280_; lean_object* v___y_1281_; lean_object* v___y_1282_; lean_object* v___y_1283_; lean_object* v___y_1284_; lean_object* v___y_1285_; lean_object* v___y_1302_; uint8_t v___y_1303_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_);
v___y_1302_ = _res.v0;
v___y_1303_ = _res.v1;
}
if (v___y_1303_ == 0)
{
lean_object* v_termMap_1304_; lean_object* v___x_1305_; 
v_termMap_1304_ = lean_ctor_get(v___y_1302_, 17);
lean_inc_ref(v_termMap_1304_);
lean_dec(v___y_1302_);
v___x_1305_ = l_Lean_PersistentHashMap_find_x3f___at___00Lean_Meta_Grind_Arith_Linear_getTermNatStructId_x3f_spec__0___redArg(v_termMap_1304_, v_e_1259_);
lean_dec_ref(v_termMap_1304_);
if (lean_obj_tag(v___x_1305_) == 1)
{
lean_object* v_val_1306_; uint8_t v_tag_1307_; 
lean_dec_ref(v_e_1259_);
v_val_1306_ = lean_ctor_get(v___x_1305_, 0);
lean_inc(v_val_1306_);
lean_dec_ref_known(v___x_1305_, 1);
v_tag_1307_ = 0;
struct lean_results_1 _res = {v_val_1306_, v_tag_1307_};
return _res;
}
else
{
lean_object* v___y_1308_; uint8_t v___y_1309_; 
lean_dec(v___x_1305_);
lean_inc_ref(v_e_1259_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27(v_e_1259_, v_a_1260_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_);
v___y_1308_ = _res.v0;
v___y_1309_ = _res.v1;
}
if (v___y_1309_ == 0)
{
lean_object* v_fst_1310_; lean_object* v_snd_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1332_; 
v_fst_1310_ = lean_ctor_get(v___y_1308_, 0);
v_snd_1311_ = lean_ctor_get(v___y_1308_, 1);
v_isSharedCheck_1332_ = !lean_is_exclusive(v___y_1308_);
if (v_isSharedCheck_1332_ == 0)
{
v___x_1313_ = v___y_1308_;
v_isShared_1314_ = v_isSharedCheck_1332_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_snd_1311_);
lean_inc(v_fst_1310_);
lean_dec(v___y_1308_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1332_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
lean_object* v___x_1315_; 
v___x_1315_ = lean_grind_preprocess(v_fst_1310_, v_a_1261_, v_a_1262_, v_a_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_);
if (lean_ptr_tag(v___x_1315_) == 0)
{
lean_object* v_a_1316_; lean_object* v_proof_x3f_1317_; 
v_a_1316_ = lean_ctor_get(v___x_1315_, 0);
lean_inc(v_a_1316_);
lean_dec_ref_known(v___x_1315_, 1);
v_proof_x3f_1317_ = lean_ctor_get(v_a_1316_, 1);
if (lean_obj_tag(v_proof_x3f_1317_) == 1)
{
lean_object* v_expr_1318_; lean_object* v_val_1319_; lean_object* v___y_1320_; uint8_t v___y_1321_; 
lean_inc_ref(v_proof_x3f_1317_);
v_expr_1318_ = lean_ctor_get(v_a_1316_, 0);
lean_inc_ref(v_expr_1318_);
lean_dec(v_a_1316_);
v_val_1319_ = lean_ctor_get(v_proof_x3f_1317_, 0);
lean_inc(v_val_1319_);
lean_dec_ref_known(v_proof_x3f_1317_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v_snd_1311_, v_val_1319_, v_a_1267_, v_a_1268_, v_a_1269_, v_a_1270_);
v___y_1320_ = _res.v0;
v___y_1321_ = _res.v1;
}
if (v___y_1321_ == 0)
{
lean_object* v___x_1323_; 
lean_inc_ref(v_expr_1318_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 1, v___y_1320_);
lean_ctor_set(v___x_1313_, 0, v_expr_1318_);
v___x_1323_ = v___x_1313_;
goto v_reusejp_1322_;
}
else
{
lean_object* v_reuseFailAlloc_1324_; 
v_reuseFailAlloc_1324_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1324_, 0, v_expr_1318_);
lean_ctor_set(v_reuseFailAlloc_1324_, 1, v___y_1320_);
v___x_1323_ = v_reuseFailAlloc_1324_;
goto v_reusejp_1322_;
}
v_reusejp_1322_:
{
v_____x_1273_ = v___x_1323_;
v_fst_1274_ = v_expr_1318_;
v___y_1275_ = v_a_1260_;
v___y_1276_ = v_a_1261_;
v___y_1277_ = v_a_1262_;
v___y_1278_ = v_a_1263_;
v___y_1279_ = v_a_1264_;
v___y_1280_ = v_a_1265_;
v___y_1281_ = v_a_1266_;
v___y_1282_ = v_a_1267_;
v___y_1283_ = v_a_1268_;
v___y_1284_ = v_a_1269_;
v___y_1285_ = v_a_1270_;
goto v___jp_1272_;
}
}
else
{
uint8_t v_tag_1325_; 
lean_dec_ref(v_expr_1318_);
lean_del_object(v___x_1313_);
lean_dec_ref(v_e_1259_);
v_tag_1325_ = 1;
struct lean_results_1 _res = {v___y_1320_, v_tag_1325_};
return _res;
}
}
else
{
lean_object* v_expr_1326_; lean_object* v___x_1328_; 
v_expr_1326_ = lean_ctor_get(v_a_1316_, 0);
lean_inc_ref_n(v_expr_1326_, 2);
lean_dec(v_a_1316_);
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 0, v_expr_1326_);
v___x_1328_ = v___x_1313_;
goto v_reusejp_1327_;
}
else
{
lean_object* v_reuseFailAlloc_1329_; 
v_reuseFailAlloc_1329_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1329_, 0, v_expr_1326_);
lean_ctor_set(v_reuseFailAlloc_1329_, 1, v_snd_1311_);
v___x_1328_ = v_reuseFailAlloc_1329_;
goto v_reusejp_1327_;
}
v_reusejp_1327_:
{
v_____x_1273_ = v___x_1328_;
v_fst_1274_ = v_expr_1326_;
v___y_1275_ = v_a_1260_;
v___y_1276_ = v_a_1261_;
v___y_1277_ = v_a_1262_;
v___y_1278_ = v_a_1263_;
v___y_1279_ = v_a_1264_;
v___y_1280_ = v_a_1265_;
v___y_1281_ = v_a_1266_;
v___y_1282_ = v_a_1267_;
v___y_1283_ = v_a_1268_;
v___y_1284_ = v_a_1269_;
v___y_1285_ = v_a_1270_;
goto v___jp_1272_;
}
}
}
else
{
lean_object* v_a_1330_; uint8_t v_tag_1331_; 
lean_del_object(v___x_1313_);
lean_dec(v_snd_1311_);
lean_dec_ref(v_e_1259_);
v_a_1330_ = lean_ctor_get(v___x_1315_, 0);
lean_inc(v_a_1330_);
lean_dec_ref_known(v___x_1315_, 1);
v_tag_1331_ = 1;
struct lean_results_1 _res = {v_a_1330_, v_tag_1331_};
return _res;
}
}
}
else
{
lean_dec_ref(v_e_1259_);
struct lean_results_1 _res = {v___y_1308_, v___y_1309_};
return _res;
}
}
}
else
{
uint8_t v_tag_1333_; 
lean_dec_ref(v_e_1259_);
v_tag_1333_ = 1;
struct lean_results_1 _res = {v___y_1302_, v_tag_1333_};
return _res;
}
v___jp_1272_:
{
lean_object* v___f_1286_; lean_object* v___y_1287_; uint8_t v___y_1288_; 
lean_inc_ref(v_____x_1273_);
lean_inc_ref(v_e_1259_);
lean_inc(v___y_1275_);
v___f_1286_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_ofNatModule___lam__0___boxed), 4, 3);
lean_closure_set(v___f_1286_, 0, v___y_1275_);
lean_closure_set(v___f_1286_, 1, v_e_1259_);
lean_closure_set(v___f_1286_, 2, v_____x_1273_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_e_1259_, v___y_1276_);
v___y_1287_ = _res.v0;
v___y_1288_ = _res.v1;
}
if (v___y_1288_ == 0)
{
lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1289_ = lean_obj_once(&l_Lean_Meta_Grind_Arith_Linear_ofNatModule___closed__0, &l_Lean_Meta_Grind_Arith_Linear_ofNatModule___closed__0_once, _init_l_Lean_Meta_Grind_Arith_Linear_ofNatModule___closed__0);
v___x_1290_ = lean_grind_internalize(v_fst_1274_, v___y_1287_, v___x_1289_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_);
if (lean_ptr_tag(v___x_1290_) == 0)
{
lean_object* v___y_1291_; uint8_t v___y_1292_; 
lean_dec_ref_known(v___x_1290_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_setTermNatStructId___redArg(v_e_1259_, v___y_1275_, v___y_1276_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_);
v___y_1291_ = _res.v0;
v___y_1292_ = _res.v1;
}
if (v___y_1292_ == 0)
{
lean_object* v___x_1293_; lean_object* v___y_1294_; uint8_t v___y_1295_; 
lean_dec(v___y_1291_);
v___x_1293_ = l_Lean_Meta_Grind_Arith_Linear_linearExt;
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_SolverExtension_modifyStateImpl___redArg(v___x_1293_, v___f_1286_, v___y_1276_);
v___y_1294_ = _res.v0;
v___y_1295_ = _res.v1;
}
if (v___y_1295_ == 0)
{
uint8_t v_tag_1296_; 
lean_dec(v___y_1294_);
v_tag_1296_ = 0;
struct lean_results_1 _res = {v_____x_1273_, v_tag_1296_};
return _res;
}
else
{
uint8_t v_tag_1297_; 
lean_dec_ref(v_____x_1273_);
v_tag_1297_ = 1;
struct lean_results_1 _res = {v___y_1294_, v_tag_1297_};
return _res;
}
}
else
{
uint8_t v_tag_1298_; 
lean_dec_ref(v___f_1286_);
lean_dec_ref(v_____x_1273_);
v_tag_1298_ = 1;
struct lean_results_1 _res = {v___y_1291_, v_tag_1298_};
return _res;
}
}
else
{
lean_object* v_a_1299_; uint8_t v_tag_1300_; 
lean_dec_ref(v___f_1286_);
lean_dec_ref(v_____x_1273_);
lean_dec_ref(v_e_1259_);
v_a_1299_ = lean_ctor_get(v___x_1290_, 0);
lean_inc(v_a_1299_);
lean_dec_ref_known(v___x_1290_, 1);
v_tag_1300_ = 1;
struct lean_results_1 _res = {v_a_1299_, v_tag_1300_};
return _res;
}
}
else
{
uint8_t v_tag_1301_; 
lean_dec_ref(v___f_1286_);
lean_dec_ref(v_fst_1274_);
lean_dec_ref(v_____x_1273_);
lean_dec_ref(v_e_1259_);
v_tag_1301_ = 1;
struct lean_results_1 _res = {v___y_1287_, v_tag_1301_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_ofNatModule___boxed(lean_object* v_e_1334_, lean_object* v_a_1335_, lean_object* v_a_1336_, lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_a_1339_, lean_object* v_a_1340_, lean_object* v_a_1341_, lean_object* v_a_1342_, lean_object* v_a_1343_, lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_a_1346_){
_start:
{
lean_object* v_res_1347_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_ofNatModule(v_e_1334_, v_a_1335_, v_a_1336_, v_a_1337_, v_a_1338_, v_a_1339_, v_a_1340_, v_a_1341_, v_a_1342_, v_a_1343_, v_a_1344_, v_a_1345_);
v_res_1347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1347_, 0, _res.v0);
}
lean_dec(v_a_1345_);
lean_dec_ref(v_a_1344_);
lean_dec(v_a_1343_);
lean_dec_ref(v_a_1342_);
lean_dec(v_a_1341_);
lean_dec_ref(v_a_1340_);
lean_dec(v_a_1339_);
lean_dec_ref(v_a_1338_);
lean_dec(v_a_1337_);
lean_dec(v_a_1336_);
lean_dec(v_a_1335_);
return v_res_1347_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__0(void){
_start:
{
lean_object* v___x_1348_; lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1348_ = lean_box(0);
v___x_1349_ = lean_unsigned_to_nat(16u);
v___x_1350_ = lean_mk_array(v___x_1349_, v___x_1348_);
return v___x_1350_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__1(void){
_start:
{
lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1351_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__0, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__0);
v___x_1352_ = lean_unsigned_to_nat(0u);
v___x_1353_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1353_, 0, v___x_1352_);
lean_ctor_set(v___x_1353_, 1, v___x_1351_);
return v___x_1353_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3(void){
_start:
{
lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; 
v___x_1356_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__2));
v___x_1357_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__1, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__1);
v___x_1358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1358_, 0, v___x_1357_);
lean_ctor_set(v___x_1358_, 1, v___x_1356_);
return v___x_1358_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg(lean_object* v_x_1359_, lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_){
_start:
{
lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; 
v___x_1372_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3);
v___x_1373_ = lean_st_mk_ref(v___x_1372_);
lean_inc(v_a_1370_);
lean_inc_ref(v_a_1369_);
lean_inc(v_a_1368_);
lean_inc_ref(v_a_1367_);
lean_inc(v_a_1366_);
lean_inc_ref(v_a_1365_);
lean_inc(v_a_1364_);
lean_inc_ref(v_a_1363_);
lean_inc(v_a_1362_);
lean_inc(v_a_1361_);
lean_inc(v_a_1360_);
lean_inc(v___x_1373_);
v___x_1374_ = lean_apply_13(v_x_1359_, v___x_1373_, v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_, v_a_1370_, lean_box(0));
if (lean_ptr_tag(v___x_1374_) == 0)
{
lean_object* v_a_1375_; lean_object* v___x_1376_; uint8_t v_tag_1377_; 
v_a_1375_ = lean_ctor_get(v___x_1374_, 0);
lean_inc(v_a_1375_);
lean_dec_ref_known(v___x_1374_, 1);
v___x_1376_ = lean_st_ref_get(v___x_1373_);
lean_dec(v___x_1373_);
lean_dec(v___x_1376_);
v_tag_1377_ = 0;
struct lean_results_1 _res = {v_a_1375_, v_tag_1377_};
return _res;
}
else
{
lean_dec(v___x_1373_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1374_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1374_);
lean_dec_ref(v___x_1374_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___boxed(lean_object* v_x_1378_, lean_object* v_a_1379_, lean_object* v_a_1380_, lean_object* v_a_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_){
_start:
{
lean_object* v_res_1391_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg(v_x_1378_, v_a_1379_, v_a_1380_, v_a_1381_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_, v_a_1386_, v_a_1387_, v_a_1388_, v_a_1389_);
v_res_1391_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1391_, 0, _res.v0);
}
lean_dec(v_a_1389_);
lean_dec_ref(v_a_1388_);
lean_dec(v_a_1387_);
lean_dec_ref(v_a_1386_);
lean_dec(v_a_1385_);
lean_dec_ref(v_a_1384_);
lean_dec(v_a_1383_);
lean_dec_ref(v_a_1382_);
lean_dec(v_a_1381_);
lean_dec(v_a_1380_);
lean_dec(v_a_1379_);
return v_res_1391_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run(lean_object* v_00_u03b1_1392_, lean_object* v_x_1393_, lean_object* v_a_1394_, lean_object* v_a_1395_, lean_object* v_a_1396_, lean_object* v_a_1397_, lean_object* v_a_1398_, lean_object* v_a_1399_, lean_object* v_a_1400_, lean_object* v_a_1401_, lean_object* v_a_1402_, lean_object* v_a_1403_, lean_object* v_a_1404_){
_start:
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; 
v___x_1406_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3);
v___x_1407_ = lean_st_mk_ref(v___x_1406_);
lean_inc(v_a_1404_);
lean_inc_ref(v_a_1403_);
lean_inc(v_a_1402_);
lean_inc_ref(v_a_1401_);
lean_inc(v_a_1400_);
lean_inc_ref(v_a_1399_);
lean_inc(v_a_1398_);
lean_inc_ref(v_a_1397_);
lean_inc(v_a_1396_);
lean_inc(v_a_1395_);
lean_inc(v_a_1394_);
lean_inc(v___x_1407_);
v___x_1408_ = lean_apply_13(v_x_1393_, v___x_1407_, v_a_1394_, v_a_1395_, v_a_1396_, v_a_1397_, v_a_1398_, v_a_1399_, v_a_1400_, v_a_1401_, v_a_1402_, v_a_1403_, v_a_1404_, lean_box(0));
if (lean_ptr_tag(v___x_1408_) == 0)
{
lean_object* v_a_1409_; lean_object* v___x_1410_; uint8_t v_tag_1411_; 
v_a_1409_ = lean_ctor_get(v___x_1408_, 0);
lean_inc(v_a_1409_);
lean_dec_ref_known(v___x_1408_, 1);
v___x_1410_ = lean_st_ref_get(v___x_1407_);
lean_dec(v___x_1407_);
lean_dec(v___x_1410_);
v_tag_1411_ = 0;
struct lean_results_1 _res = {v_a_1409_, v_tag_1411_};
return _res;
}
else
{
lean_dec(v___x_1407_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1408_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1408_);
lean_dec_ref(v___x_1408_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___boxed(lean_object* v_00_u03b1_1412_, lean_object* v_x_1413_, lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_a_1416_, lean_object* v_a_1417_, lean_object* v_a_1418_, lean_object* v_a_1419_, lean_object* v_a_1420_, lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_a_1423_, lean_object* v_a_1424_, lean_object* v_a_1425_){
_start:
{
lean_object* v_res_1426_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run(v_00_u03b1_1412_, v_x_1413_, v_a_1414_, v_a_1415_, v_a_1416_, v_a_1417_, v_a_1418_, v_a_1419_, v_a_1420_, v_a_1421_, v_a_1422_, v_a_1423_, v_a_1424_);
v_res_1426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1426_, 0, _res.v0);
}
lean_dec(v_a_1424_);
lean_dec_ref(v_a_1423_);
lean_dec(v_a_1422_);
lean_dec_ref(v_a_1421_);
lean_dec(v_a_1420_);
lean_dec_ref(v_a_1419_);
lean_dec(v_a_1418_);
lean_dec_ref(v_a_1417_);
lean_dec(v_a_1416_);
lean_dec(v_a_1415_);
lean_dec(v_a_1414_);
return v_res_1426_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__4___redArg(lean_object* v_a_1427_, lean_object* v_b_1428_, lean_object* v_x_1429_){
_start:
{
if (!lean_is_scalar(v_x_1429_))
{
lean_object* v_key_1430_; lean_object* v_value_1431_; lean_object* v_tail_1432_; lean_object* v___x_1434_; uint8_t v_isShared_1435_; uint8_t v_isSharedCheck_1446_; 
v_key_1430_ = lean_ctor_get(v_x_1429_, 0);
v_value_1431_ = lean_ctor_get(v_x_1429_, 1);
v_tail_1432_ = lean_ctor_get(v_x_1429_, 2);
v_isSharedCheck_1446_ = !lean_is_exclusive(v_x_1429_);
if (v_isSharedCheck_1446_ == 0)
{
v___x_1434_ = v_x_1429_;
v_isShared_1435_ = v_isSharedCheck_1446_;
goto v_resetjp_1433_;
}
else
{
lean_inc(v_tail_1432_);
lean_inc(v_value_1431_);
lean_inc(v_key_1430_);
lean_dec(v_x_1429_);
v___x_1434_ = lean_box(0);
v_isShared_1435_ = v_isSharedCheck_1446_;
goto v_resetjp_1433_;
}
v_resetjp_1433_:
{
size_t v___x_1436_; size_t v___x_1437_; uint8_t v___x_1438_; 
v___x_1436_ = lean_ptr_addr(v_key_1430_);
v___x_1437_ = lean_ptr_addr(v_a_1427_);
v___x_1438_ = lean_usize_dec_eq(v___x_1436_, v___x_1437_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; lean_object* v___x_1441_; 
v___x_1439_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__4___redArg(v_a_1427_, v_b_1428_, v_tail_1432_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 2, v___x_1439_);
v___x_1441_ = v___x_1434_;
goto v_reusejp_1440_;
}
else
{
lean_object* v_reuseFailAlloc_1442_; 
v_reuseFailAlloc_1442_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1442_, 0, v_key_1430_);
lean_ctor_set(v_reuseFailAlloc_1442_, 1, v_value_1431_);
lean_ctor_set(v_reuseFailAlloc_1442_, 2, v___x_1439_);
v___x_1441_ = v_reuseFailAlloc_1442_;
goto v_reusejp_1440_;
}
v_reusejp_1440_:
{
return v___x_1441_;
}
}
else
{
lean_object* v___x_1444_; 
lean_dec(v_value_1431_);
lean_dec(v_key_1430_);
if (v_isShared_1435_ == 0)
{
lean_ctor_set(v___x_1434_, 1, v_b_1428_);
lean_ctor_set(v___x_1434_, 0, v_a_1427_);
v___x_1444_ = v___x_1434_;
goto v_reusejp_1443_;
}
else
{
lean_object* v_reuseFailAlloc_1445_; 
v_reuseFailAlloc_1445_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1445_, 0, v_a_1427_);
lean_ctor_set(v_reuseFailAlloc_1445_, 1, v_b_1428_);
lean_ctor_set(v_reuseFailAlloc_1445_, 2, v_tail_1432_);
v___x_1444_ = v_reuseFailAlloc_1445_;
goto v_reusejp_1443_;
}
v_reusejp_1443_:
{
return v___x_1444_;
}
}
}
}
else
{
lean_dec(v_b_1428_);
lean_dec_ref(v_a_1427_);
return v_x_1429_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4_spec__5___redArg(lean_object* v_x_1447_, lean_object* v_x_1448_){
_start:
{
if (!lean_is_scalar(v_x_1448_))
{
lean_object* v_key_1449_; lean_object* v_value_1450_; lean_object* v_tail_1451_; lean_object* v___x_1453_; uint8_t v_isShared_1454_; uint8_t v_isSharedCheck_1477_; 
v_key_1449_ = lean_ctor_get(v_x_1448_, 0);
v_value_1450_ = lean_ctor_get(v_x_1448_, 1);
v_tail_1451_ = lean_ctor_get(v_x_1448_, 2);
v_isSharedCheck_1477_ = !lean_is_exclusive(v_x_1448_);
if (v_isSharedCheck_1477_ == 0)
{
v___x_1453_ = v_x_1448_;
v_isShared_1454_ = v_isSharedCheck_1477_;
goto v_resetjp_1452_;
}
else
{
lean_inc(v_tail_1451_);
lean_inc(v_value_1450_);
lean_inc(v_key_1449_);
lean_dec(v_x_1448_);
v___x_1453_ = lean_box(0);
v_isShared_1454_ = v_isSharedCheck_1477_;
goto v_resetjp_1452_;
}
v_resetjp_1452_:
{
lean_object* v___x_1455_; size_t v___x_1456_; size_t v___x_1457_; size_t v___x_1458_; uint64_t v___x_1459_; uint64_t v___x_1460_; uint64_t v___x_1461_; uint64_t v_fold_1462_; uint64_t v___x_1463_; uint64_t v___x_1464_; uint64_t v___x_1465_; size_t v___x_1466_; size_t v___x_1467_; size_t v___x_1468_; size_t v___x_1469_; size_t v___x_1470_; lean_object* v___x_1471_; lean_object* v___x_1473_; 
v___x_1455_ = lean_array_get_size(v_x_1447_);
v___x_1456_ = lean_ptr_addr(v_key_1449_);
v___x_1457_ = ((size_t)3ULL);
v___x_1458_ = lean_usize_shift_right(v___x_1456_, v___x_1457_);
v___x_1459_ = lean_usize_to_uint64(v___x_1458_);
v___x_1460_ = 32ULL;
v___x_1461_ = lean_uint64_shift_right(v___x_1459_, v___x_1460_);
v_fold_1462_ = lean_uint64_xor(v___x_1459_, v___x_1461_);
v___x_1463_ = 16ULL;
v___x_1464_ = lean_uint64_shift_right(v_fold_1462_, v___x_1463_);
v___x_1465_ = lean_uint64_xor(v_fold_1462_, v___x_1464_);
v___x_1466_ = lean_uint64_to_usize(v___x_1465_);
v___x_1467_ = lean_usize_of_nat(v___x_1455_);
v___x_1468_ = ((size_t)1ULL);
v___x_1469_ = lean_usize_sub(v___x_1467_, v___x_1468_);
v___x_1470_ = lean_usize_land(v___x_1466_, v___x_1469_);
v___x_1471_ = lean_array_uget_borrowed(v_x_1447_, v___x_1470_);
lean_inc(v___x_1471_);
if (v_isShared_1454_ == 0)
{
lean_ctor_set(v___x_1453_, 2, v___x_1471_);
v___x_1473_ = v___x_1453_;
goto v_reusejp_1472_;
}
else
{
lean_object* v_reuseFailAlloc_1476_; 
v_reuseFailAlloc_1476_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1476_, 0, v_key_1449_);
lean_ctor_set(v_reuseFailAlloc_1476_, 1, v_value_1450_);
lean_ctor_set(v_reuseFailAlloc_1476_, 2, v___x_1471_);
v___x_1473_ = v_reuseFailAlloc_1476_;
goto v_reusejp_1472_;
}
v_reusejp_1472_:
{
lean_object* v___x_1474_; 
v___x_1474_ = lean_array_uset(v_x_1447_, v___x_1470_, v___x_1473_);
v_x_1447_ = v___x_1474_;
v_x_1448_ = v_tail_1451_;
goto _start;
}
}
}
else
{
return v_x_1447_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4___redArg(lean_object* v_i_1478_, lean_object* v_source_1479_, lean_object* v_target_1480_){
_start:
{
lean_object* v___x_1481_; uint8_t v___x_1482_; 
v___x_1481_ = lean_array_get_size(v_source_1479_);
v___x_1482_ = lean_nat_dec_lt(v_i_1478_, v___x_1481_);
if (v___x_1482_ == 0)
{
lean_dec_ref(v_source_1479_);
lean_dec(v_i_1478_);
return v_target_1480_;
}
else
{
lean_object* v_xs_1483_; lean_object* v_es_1484_; lean_object* v___x_1485_; lean_object* v_source_1486_; lean_object* v_target_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; 
v_xs_1483_ = lean_ensure_exclusive_array(v_source_1479_);
v_es_1484_ = lean_array_fget_borrowed(v_xs_1483_, v_i_1478_);
v___x_1485_ = lean_box(0);
v_source_1486_ = lean_array_fset_exclusive_no_dec(v_xs_1483_, v_i_1478_, v___x_1485_);
v_target_1487_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4_spec__5___redArg(v_target_1480_, v_es_1484_);
v___x_1488_ = lean_unsigned_to_nat(1u);
v___x_1489_ = lean_nat_add(v_i_1478_, v___x_1488_);
lean_dec(v_i_1478_);
v_i_1478_ = v___x_1489_;
v_source_1479_ = v_source_1486_;
v_target_1480_ = v_target_1487_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3___redArg(lean_object* v_data_1491_){
_start:
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v_nbuckets_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___x_1497_; lean_object* v___x_1498_; lean_object* v___x_1499_; 
v___x_1492_ = lean_array_get_size(v_data_1491_);
v___x_1493_ = lean_unsigned_to_nat(2u);
v_nbuckets_1494_ = lean_nat_mul(v___x_1492_, v___x_1493_);
v___x_1495_ = lean_unsigned_to_nat(0u);
v___x_1496_ = lean_box(0);
v___x_1497_ = lean_mk_array(v_nbuckets_1494_, v___x_1496_);
v___x_1498_ = lean_array_propagate_mark(v_data_1491_, v___x_1497_);
v___x_1499_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4___redArg(v___x_1495_, v_data_1491_, v___x_1498_);
return v___x_1499_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___redArg(lean_object* v_a_1500_, lean_object* v_x_1501_){
_start:
{
if (!lean_is_scalar(v_x_1501_))
{
lean_object* v_key_1503_; lean_object* v_tail_1504_; size_t v___x_1505_; size_t v___x_1506_; uint8_t v___x_1507_; 
v_key_1503_ = lean_ctor_get(v_x_1501_, 0);
v_tail_1504_ = lean_ctor_get(v_x_1501_, 2);
v___x_1505_ = lean_ptr_addr(v_key_1503_);
v___x_1506_ = lean_ptr_addr(v_a_1500_);
v___x_1507_ = lean_usize_dec_eq(v___x_1505_, v___x_1506_);
if (v___x_1507_ == 0)
{
v_x_1501_ = v_tail_1504_;
goto _start;
}
else
{
return v___x_1507_;
}
}
else
{
uint8_t v___x_1502_; 
v___x_1502_ = 0;
return v___x_1502_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___redArg___boxed(lean_object* v_a_1509_, lean_object* v_x_1510_){
_start:
{
uint8_t v_res_1511_; lean_object* v_r_1512_; 
v_res_1511_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___redArg(v_a_1509_, v_x_1510_);
lean_dec(v_x_1510_);
lean_dec_ref(v_a_1509_);
v_r_1512_ = lean_box(v_res_1511_);
return v_r_1512_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1___redArg(lean_object* v_m_1513_, lean_object* v_a_1514_, lean_object* v_b_1515_){
_start:
{
lean_object* v_size_1516_; lean_object* v_buckets_1517_; lean_object* v___x_1519_; uint8_t v_isShared_1520_; uint8_t v_isSharedCheck_1563_; 
v_size_1516_ = lean_ctor_get(v_m_1513_, 0);
v_buckets_1517_ = lean_ctor_get(v_m_1513_, 1);
v_isSharedCheck_1563_ = !lean_is_exclusive(v_m_1513_);
if (v_isSharedCheck_1563_ == 0)
{
v___x_1519_ = v_m_1513_;
v_isShared_1520_ = v_isSharedCheck_1563_;
goto v_resetjp_1518_;
}
else
{
lean_inc(v_buckets_1517_);
lean_inc(v_size_1516_);
lean_dec(v_m_1513_);
v___x_1519_ = lean_box(0);
v_isShared_1520_ = v_isSharedCheck_1563_;
goto v_resetjp_1518_;
}
v_resetjp_1518_:
{
lean_object* v___x_1521_; size_t v___x_1522_; size_t v___x_1523_; size_t v___x_1524_; uint64_t v___x_1525_; uint64_t v___x_1526_; uint64_t v___x_1527_; uint64_t v_fold_1528_; uint64_t v___x_1529_; uint64_t v___x_1530_; uint64_t v___x_1531_; size_t v___x_1532_; size_t v___x_1533_; size_t v___x_1534_; size_t v___x_1535_; size_t v___x_1536_; lean_object* v_bkt_1537_; uint8_t v___x_1538_; 
v___x_1521_ = lean_array_get_size(v_buckets_1517_);
v___x_1522_ = lean_ptr_addr(v_a_1514_);
v___x_1523_ = ((size_t)3ULL);
v___x_1524_ = lean_usize_shift_right(v___x_1522_, v___x_1523_);
v___x_1525_ = lean_usize_to_uint64(v___x_1524_);
v___x_1526_ = 32ULL;
v___x_1527_ = lean_uint64_shift_right(v___x_1525_, v___x_1526_);
v_fold_1528_ = lean_uint64_xor(v___x_1525_, v___x_1527_);
v___x_1529_ = 16ULL;
v___x_1530_ = lean_uint64_shift_right(v_fold_1528_, v___x_1529_);
v___x_1531_ = lean_uint64_xor(v_fold_1528_, v___x_1530_);
v___x_1532_ = lean_uint64_to_usize(v___x_1531_);
v___x_1533_ = lean_usize_of_nat(v___x_1521_);
v___x_1534_ = ((size_t)1ULL);
v___x_1535_ = lean_usize_sub(v___x_1533_, v___x_1534_);
v___x_1536_ = lean_usize_land(v___x_1532_, v___x_1535_);
v_bkt_1537_ = lean_array_uget_borrowed(v_buckets_1517_, v___x_1536_);
v___x_1538_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___redArg(v_a_1514_, v_bkt_1537_);
if (v___x_1538_ == 0)
{
lean_object* v___x_1539_; lean_object* v_size_x27_1540_; lean_object* v___x_1541_; lean_object* v_buckets_x27_1542_; lean_object* v___x_1543_; lean_object* v___x_1544_; lean_object* v___x_1545_; lean_object* v___x_1546_; lean_object* v___x_1547_; uint8_t v___x_1548_; 
v___x_1539_ = lean_unsigned_to_nat(1u);
v_size_x27_1540_ = lean_nat_add(v_size_1516_, v___x_1539_);
lean_dec(v_size_1516_);
lean_inc(v_bkt_1537_);
v___x_1541_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_1541_, 0, v_a_1514_);
lean_ctor_set(v___x_1541_, 1, v_b_1515_);
lean_ctor_set(v___x_1541_, 2, v_bkt_1537_);
v_buckets_x27_1542_ = lean_array_uset(v_buckets_1517_, v___x_1536_, v___x_1541_);
v___x_1543_ = lean_unsigned_to_nat(4u);
v___x_1544_ = lean_nat_mul(v_size_x27_1540_, v___x_1543_);
v___x_1545_ = lean_unsigned_to_nat(3u);
v___x_1546_ = lean_nat_div(v___x_1544_, v___x_1545_);
lean_dec(v___x_1544_);
v___x_1547_ = lean_array_get_size(v_buckets_x27_1542_);
v___x_1548_ = lean_nat_dec_le(v___x_1546_, v___x_1547_);
lean_dec(v___x_1546_);
if (v___x_1548_ == 0)
{
lean_object* v_val_1549_; lean_object* v___x_1551_; 
v_val_1549_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3___redArg(v_buckets_x27_1542_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 1, v_val_1549_);
lean_ctor_set(v___x_1519_, 0, v_size_x27_1540_);
v___x_1551_ = v___x_1519_;
goto v_reusejp_1550_;
}
else
{
lean_object* v_reuseFailAlloc_1552_; 
v_reuseFailAlloc_1552_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1552_, 0, v_size_x27_1540_);
lean_ctor_set(v_reuseFailAlloc_1552_, 1, v_val_1549_);
v___x_1551_ = v_reuseFailAlloc_1552_;
goto v_reusejp_1550_;
}
v_reusejp_1550_:
{
return v___x_1551_;
}
}
else
{
lean_object* v___x_1554_; 
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 1, v_buckets_x27_1542_);
lean_ctor_set(v___x_1519_, 0, v_size_x27_1540_);
v___x_1554_ = v___x_1519_;
goto v_reusejp_1553_;
}
else
{
lean_object* v_reuseFailAlloc_1555_; 
v_reuseFailAlloc_1555_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1555_, 0, v_size_x27_1540_);
lean_ctor_set(v_reuseFailAlloc_1555_, 1, v_buckets_x27_1542_);
v___x_1554_ = v_reuseFailAlloc_1555_;
goto v_reusejp_1553_;
}
v_reusejp_1553_:
{
return v___x_1554_;
}
}
}
else
{
lean_object* v___x_1556_; lean_object* v_buckets_x27_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1561_; 
lean_inc(v_bkt_1537_);
v___x_1556_ = lean_box(0);
v_buckets_x27_1557_ = lean_array_uset(v_buckets_1517_, v___x_1536_, v___x_1556_);
v___x_1558_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__4___redArg(v_a_1514_, v_b_1515_, v_bkt_1537_);
v___x_1559_ = lean_array_uset(v_buckets_x27_1557_, v___x_1536_, v___x_1558_);
if (v_isShared_1520_ == 0)
{
lean_ctor_set(v___x_1519_, 1, v___x_1559_);
v___x_1561_ = v___x_1519_;
goto v_reusejp_1560_;
}
else
{
lean_object* v_reuseFailAlloc_1562_; 
v_reuseFailAlloc_1562_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1562_, 0, v_size_1516_);
lean_ctor_set(v_reuseFailAlloc_1562_, 1, v___x_1559_);
v___x_1561_ = v_reuseFailAlloc_1562_;
goto v_reusejp_1560_;
}
v_reusejp_1560_:
{
return v___x_1561_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___redArg(lean_object* v_a_1564_, lean_object* v_x_1565_){
_start:
{
if (!lean_is_scalar(v_x_1565_))
{
lean_object* v_key_1567_; lean_object* v_value_1568_; lean_object* v_tail_1569_; size_t v___x_1570_; size_t v___x_1571_; uint8_t v___x_1572_; 
v_key_1567_ = lean_ctor_get(v_x_1565_, 0);
v_value_1568_ = lean_ctor_get(v_x_1565_, 1);
v_tail_1569_ = lean_ctor_get(v_x_1565_, 2);
v___x_1570_ = lean_ptr_addr(v_key_1567_);
v___x_1571_ = lean_ptr_addr(v_a_1564_);
v___x_1572_ = lean_usize_dec_eq(v___x_1570_, v___x_1571_);
if (v___x_1572_ == 0)
{
v_x_1565_ = v_tail_1569_;
goto _start;
}
else
{
lean_object* v___x_1574_; 
lean_inc(v_value_1568_);
v___x_1574_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1574_, 0, v_value_1568_);
return v___x_1574_;
}
}
else
{
lean_object* v___x_1566_; 
v___x_1566_ = lean_box(0);
return v___x_1566_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___redArg___boxed(lean_object* v_a_1575_, lean_object* v_x_1576_){
_start:
{
lean_object* v_res_1577_; 
v_res_1577_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___redArg(v_a_1575_, v_x_1576_);
lean_dec(v_x_1576_);
lean_dec_ref(v_a_1575_);
return v_res_1577_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___redArg(lean_object* v_m_1578_, lean_object* v_a_1579_){
_start:
{
lean_object* v_buckets_1580_; lean_object* v___x_1581_; size_t v___x_1582_; size_t v___x_1583_; size_t v___x_1584_; uint64_t v___x_1585_; uint64_t v___x_1586_; uint64_t v___x_1587_; uint64_t v_fold_1588_; uint64_t v___x_1589_; uint64_t v___x_1590_; uint64_t v___x_1591_; size_t v___x_1592_; size_t v___x_1593_; size_t v___x_1594_; size_t v___x_1595_; size_t v___x_1596_; lean_object* v___x_1597_; lean_object* v___x_1598_; 
v_buckets_1580_ = lean_ctor_get(v_m_1578_, 1);
v___x_1581_ = lean_array_get_size(v_buckets_1580_);
v___x_1582_ = lean_ptr_addr(v_a_1579_);
v___x_1583_ = ((size_t)3ULL);
v___x_1584_ = lean_usize_shift_right(v___x_1582_, v___x_1583_);
v___x_1585_ = lean_usize_to_uint64(v___x_1584_);
v___x_1586_ = 32ULL;
v___x_1587_ = lean_uint64_shift_right(v___x_1585_, v___x_1586_);
v_fold_1588_ = lean_uint64_xor(v___x_1585_, v___x_1587_);
v___x_1589_ = 16ULL;
v___x_1590_ = lean_uint64_shift_right(v_fold_1588_, v___x_1589_);
v___x_1591_ = lean_uint64_xor(v_fold_1588_, v___x_1590_);
v___x_1592_ = lean_uint64_to_usize(v___x_1591_);
v___x_1593_ = lean_usize_of_nat(v___x_1581_);
v___x_1594_ = ((size_t)1ULL);
v___x_1595_ = lean_usize_sub(v___x_1593_, v___x_1594_);
v___x_1596_ = lean_usize_land(v___x_1592_, v___x_1595_);
v___x_1597_ = lean_array_uget_borrowed(v_buckets_1580_, v___x_1596_);
v___x_1598_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___redArg(v_a_1579_, v___x_1597_);
return v___x_1598_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___redArg___boxed(lean_object* v_m_1599_, lean_object* v_a_1600_){
_start:
{
lean_object* v_res_1601_; 
v_res_1601_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___redArg(v_m_1599_, v_a_1600_);
lean_dec_ref(v_a_1600_);
lean_dec_ref(v_m_1599_);
return v_res_1601_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(lean_object* v_e_1602_, lean_object* v_a_1603_){
_start:
{
lean_object* v___x_1605_; lean_object* v_varMap_1606_; lean_object* v___x_1607_; 
v___x_1605_ = lean_st_ref_get(v_a_1603_);
v_varMap_1606_ = lean_ctor_get(v___x_1605_, 0);
lean_inc_ref(v_varMap_1606_);
lean_dec(v___x_1605_);
v___x_1607_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___redArg(v_varMap_1606_, v_e_1602_);
lean_dec_ref(v_varMap_1606_);
if (lean_obj_tag(v___x_1607_) == 1)
{
lean_object* v_val_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1616_; 
lean_dec_ref(v_e_1602_);
v_val_1608_ = lean_ctor_get(v___x_1607_, 0);
v_isSharedCheck_1616_ = !lean_is_exclusive(v___x_1607_);
if (v_isSharedCheck_1616_ == 0)
{
v___x_1610_ = v___x_1607_;
v_isShared_1611_ = v_isSharedCheck_1616_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_val_1608_);
lean_dec(v___x_1607_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1616_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1611_ == 0)
{
v___x_1613_ = v___x_1610_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1615_; 
v_reuseFailAlloc_1615_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1615_, 0, v_val_1608_);
v___x_1613_ = v_reuseFailAlloc_1615_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
uint8_t v_tag_1614_; 
v_tag_1614_ = 0;
struct lean_results_1 _res = {v___x_1613_, v_tag_1614_};
return _res;
}
}
}
else
{
lean_object* v___x_1617_; lean_object* v_vars_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v_varMap_1621_; lean_object* v_vars_1622_; lean_object* v___x_1624_; uint8_t v_isShared_1625_; uint8_t v_isSharedCheck_1634_; 
lean_dec(v___x_1607_);
v___x_1617_ = lean_st_ref_get(v_a_1603_);
v_vars_1618_ = lean_ctor_get(v___x_1617_, 1);
lean_inc_ref(v_vars_1618_);
lean_dec(v___x_1617_);
v___x_1619_ = lean_array_get_size(v_vars_1618_);
lean_dec_ref(v_vars_1618_);
v___x_1620_ = lean_st_ref_take(v_a_1603_);
v_varMap_1621_ = lean_ctor_get(v___x_1620_, 0);
v_vars_1622_ = lean_ctor_get(v___x_1620_, 1);
v_isSharedCheck_1634_ = !lean_is_exclusive(v___x_1620_);
if (v_isSharedCheck_1634_ == 0)
{
v___x_1624_ = v___x_1620_;
v_isShared_1625_ = v_isSharedCheck_1634_;
goto v_resetjp_1623_;
}
else
{
lean_inc(v_vars_1622_);
lean_inc(v_varMap_1621_);
lean_dec(v___x_1620_);
v___x_1624_ = lean_box(0);
v_isShared_1625_ = v_isSharedCheck_1634_;
goto v_resetjp_1623_;
}
v_resetjp_1623_:
{
lean_object* v___x_1626_; lean_object* v___x_1627_; lean_object* v___x_1629_; 
lean_inc_ref(v_e_1602_);
v___x_1626_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1___redArg(v_varMap_1621_, v_e_1602_, v___x_1619_);
v___x_1627_ = lean_array_push(v_vars_1622_, v_e_1602_);
if (v_isShared_1625_ == 0)
{
lean_ctor_set(v___x_1624_, 1, v___x_1627_);
lean_ctor_set(v___x_1624_, 0, v___x_1626_);
v___x_1629_ = v___x_1624_;
goto v_reusejp_1628_;
}
else
{
lean_object* v_reuseFailAlloc_1633_; 
v_reuseFailAlloc_1633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1633_, 0, v___x_1626_);
lean_ctor_set(v_reuseFailAlloc_1633_, 1, v___x_1627_);
v___x_1629_ = v_reuseFailAlloc_1633_;
goto v_reusejp_1628_;
}
v_reusejp_1628_:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; uint8_t v_tag_1632_; 
v___x_1630_ = lean_st_ref_put(v_a_1603_, v___x_1629_);
v___x_1631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1619_);
v_tag_1632_ = 0;
struct lean_results_1 _res = {v___x_1631_, v_tag_1632_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg___boxed(lean_object* v_e_1635_, lean_object* v_a_1636_, lean_object* v_a_1637_){
_start:
{
lean_object* v_res_1638_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1635_, v_a_1636_);
v_res_1638_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1638_, 0, _res.v0);
}
lean_dec(v_a_1636_);
return v_res_1638_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar(lean_object* v_e_1639_, lean_object* v_a_1640_, lean_object* v_a_1641_, lean_object* v_a_1642_, lean_object* v_a_1643_, lean_object* v_a_1644_, lean_object* v_a_1645_, lean_object* v_a_1646_, lean_object* v_a_1647_, lean_object* v_a_1648_, lean_object* v_a_1649_, lean_object* v_a_1650_, lean_object* v_a_1651_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1639_, v_a_1640_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___boxed(lean_object* v_e_1655_, lean_object* v_a_1656_, lean_object* v_a_1657_, lean_object* v_a_1658_, lean_object* v_a_1659_, lean_object* v_a_1660_, lean_object* v_a_1661_, lean_object* v_a_1662_, lean_object* v_a_1663_, lean_object* v_a_1664_, lean_object* v_a_1665_, lean_object* v_a_1666_, lean_object* v_a_1667_, lean_object* v_a_1668_){
_start:
{
lean_object* v_res_1669_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar(v_e_1655_, v_a_1656_, v_a_1657_, v_a_1658_, v_a_1659_, v_a_1660_, v_a_1661_, v_a_1662_, v_a_1663_, v_a_1664_, v_a_1665_, v_a_1666_, v_a_1667_);
v_res_1669_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1669_, 0, _res.v0);
}
lean_dec(v_a_1667_);
lean_dec_ref(v_a_1666_);
lean_dec(v_a_1665_);
lean_dec_ref(v_a_1664_);
lean_dec(v_a_1663_);
lean_dec_ref(v_a_1662_);
lean_dec(v_a_1661_);
lean_dec_ref(v_a_1660_);
lean_dec(v_a_1659_);
lean_dec(v_a_1658_);
lean_dec(v_a_1657_);
lean_dec(v_a_1656_);
return v_res_1669_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0(lean_object* v_00_u03b2_1670_, lean_object* v_m_1671_, lean_object* v_a_1672_){
_start:
{
lean_object* v___x_1673_; 
v___x_1673_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___redArg(v_m_1671_, v_a_1672_);
return v___x_1673_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0___boxed(lean_object* v_00_u03b2_1674_, lean_object* v_m_1675_, lean_object* v_a_1676_){
_start:
{
lean_object* v_res_1677_; 
v_res_1677_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0(v_00_u03b2_1674_, v_m_1675_, v_a_1676_);
lean_dec_ref(v_a_1676_);
lean_dec_ref(v_m_1675_);
return v_res_1677_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1(lean_object* v_00_u03b2_1678_, lean_object* v_m_1679_, lean_object* v_a_1680_, lean_object* v_b_1681_){
_start:
{
lean_object* v___x_1682_; 
v___x_1682_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1___redArg(v_m_1679_, v_a_1680_, v_b_1681_);
return v___x_1682_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0(lean_object* v_00_u03b2_1683_, lean_object* v_a_1684_, lean_object* v_x_1685_){
_start:
{
lean_object* v___x_1686_; 
v___x_1686_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___redArg(v_a_1684_, v_x_1685_);
return v___x_1686_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1687_, lean_object* v_a_1688_, lean_object* v_x_1689_){
_start:
{
lean_object* v_res_1690_; 
v_res_1690_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__0_spec__0(v_00_u03b2_1687_, v_a_1688_, v_x_1689_);
lean_dec(v_x_1689_);
lean_dec_ref(v_a_1688_);
return v_res_1690_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2(lean_object* v_00_u03b2_1691_, lean_object* v_a_1692_, lean_object* v_x_1693_){
_start:
{
uint8_t v___x_1694_; 
v___x_1694_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___redArg(v_a_1692_, v_x_1693_);
return v___x_1694_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1695_, lean_object* v_a_1696_, lean_object* v_x_1697_){
_start:
{
uint8_t v_res_1698_; lean_object* v_r_1699_; 
v_res_1698_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__2(v_00_u03b2_1695_, v_a_1696_, v_x_1697_);
lean_dec(v_x_1697_);
lean_dec_ref(v_a_1696_);
v_r_1699_ = lean_box(v_res_1698_);
return v_r_1699_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3(lean_object* v_00_u03b2_1700_, lean_object* v_data_1701_){
_start:
{
lean_object* v___x_1702_; 
v___x_1702_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3___redArg(v_data_1701_);
return v___x_1702_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__4(lean_object* v_00_u03b2_1703_, lean_object* v_a_1704_, lean_object* v_b_1705_, lean_object* v_x_1706_){
_start:
{
lean_object* v___x_1707_; 
v___x_1707_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__4___redArg(v_a_1704_, v_b_1705_, v_x_1706_);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4(lean_object* v_00_u03b2_1708_, lean_object* v_i_1709_, lean_object* v_source_1710_, lean_object* v_target_1711_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4___redArg(v_i_1709_, v_source_1710_, v_target_1711_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4_spec__5(lean_object* v_00_u03b2_1713_, lean_object* v_x_1714_, lean_object* v_x_1715_){
_start:
{
lean_object* v___x_1716_; 
v___x_1716_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar_spec__1_spec__3_spec__4_spec__5___redArg(v_x_1714_, v_x_1715_);
return v___x_1716_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify(lean_object* v_e_1717_, lean_object* v_a_1718_, lean_object* v_a_1719_, lean_object* v_a_1720_, lean_object* v_a_1721_, lean_object* v_a_1722_, lean_object* v_a_1723_, lean_object* v_a_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_){
_start:
{
lean_object* v___y_1731_; uint8_t v___y_1732_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
v___y_1731_ = _res.v0;
v___y_1732_ = _res.v1;
}
if (v___y_1732_ == 0)
{
lean_object* v___y_1733_; uint8_t v___y_1734_; 
lean_inc_ref(v_e_1717_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1717_, v_a_1727_);
v___y_1733_ = _res.v0;
v___y_1734_ = _res.v1;
}
if (v___y_1734_ == 0)
{
lean_object* v___x_1735_; uint8_t v___x_1736_; 
v___x_1735_ = l_Lean_Expr_cleanupAnnotations(v___y_1733_);
lean_dec(v___y_1733_);
v___x_1736_ = l_Lean_Expr_isApp(v___x_1735_);
if (v___x_1736_ == 0)
{
lean_dec_ref(v___x_1735_);
lean_dec(v___y_1731_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v___x_1739_; uint8_t v___x_1740_; 
v___x_1739_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1735_);
v___x_1740_ = l_Lean_Expr_isApp(v___x_1739_);
if (v___x_1740_ == 0)
{
lean_dec_ref(v___x_1739_);
lean_dec_ref(v___x_1735_);
lean_dec(v___y_1731_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v_arg_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; uint8_t v___x_1746_; 
v_arg_1743_ = lean_ctor_get(v___x_1735_, 1);
lean_inc_ref(v_arg_1743_);
lean_dec_ref(v___x_1735_);
v___x_1744_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1739_);
v___x_1745_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__2));
v___x_1746_ = l_Lean_Expr_isConstOf(v___x_1744_, v___x_1745_);
if (v___x_1746_ == 0)
{
uint8_t v___x_1747_; 
v___x_1747_ = l_Lean_Expr_isApp(v___x_1744_);
if (v___x_1747_ == 0)
{
lean_dec_ref(v___x_1744_);
lean_dec_ref(v_arg_1743_);
lean_dec_ref(v___x_1739_);
lean_dec(v___y_1731_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v___x_1750_; lean_object* v___x_1751_; uint8_t v___x_1752_; 
v___x_1750_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1744_);
v___x_1751_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__5));
v___x_1752_ = l_Lean_Expr_isConstOf(v___x_1750_, v___x_1751_);
if (v___x_1752_ == 0)
{
uint8_t v___x_1753_; 
v___x_1753_ = l_Lean_Expr_isApp(v___x_1750_);
if (v___x_1753_ == 0)
{
lean_dec_ref(v___x_1750_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v_arg_1743_);
lean_dec_ref(v___x_1739_);
lean_dec(v___y_1731_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v___x_1756_; uint8_t v___x_1757_; 
v___x_1756_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1750_);
lean_dec_ref(v___x_1750_);
v___x_1757_ = l_Lean_Expr_isApp(v___x_1756_);
if (v___x_1757_ == 0)
{
lean_dec_ref(v___x_1756_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v_arg_1743_);
lean_dec_ref(v___x_1739_);
lean_dec(v___y_1731_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v___x_1760_; uint8_t v___x_1761_; 
v___x_1760_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1756_);
lean_dec_ref(v___x_1756_);
v___x_1761_ = l_Lean_Expr_isApp(v___x_1760_);
if (v___x_1761_ == 0)
{
lean_dec_ref(v___x_1760_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v_arg_1743_);
lean_dec_ref(v___x_1739_);
lean_dec(v___y_1731_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v_arg_1764_; lean_object* v_arg_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; uint8_t v___x_1768_; 
v_arg_1764_ = lean_ctor_get(v___x_1739_, 1);
lean_inc_ref(v_arg_1764_);
lean_dec_ref(v___x_1739_);
v_arg_1765_ = lean_ctor_get(v___x_1744_, 1);
lean_inc_ref(v_arg_1765_);
lean_dec_ref(v___x_1744_);
v___x_1766_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1760_);
lean_dec_ref(v___x_1760_);
v___x_1767_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__8));
v___x_1768_ = l_Lean_Expr_isConstOf(v___x_1766_, v___x_1767_);
if (v___x_1768_ == 0)
{
lean_object* v___x_1769_; uint8_t v___x_1770_; 
v___x_1769_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ofNatModule_x27___closed__11));
v___x_1770_ = l_Lean_Expr_isConstOf(v___x_1766_, v___x_1769_);
lean_dec_ref(v___x_1766_);
if (v___x_1770_ == 0)
{
lean_dec_ref(v_arg_1765_);
lean_dec_ref(v_arg_1764_);
lean_dec_ref(v_arg_1743_);
lean_dec(v___y_1731_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
uint8_t v___x_1773_; 
v___x_1773_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isAddInst(v___y_1731_, v_arg_1765_);
lean_dec_ref(v_arg_1765_);
lean_dec(v___y_1731_);
if (v___x_1773_ == 0)
{
lean_dec_ref(v_arg_1764_);
lean_dec_ref(v_arg_1743_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v___y_1776_; uint8_t v___y_1777_; 
lean_dec_ref(v_e_1717_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify(v_arg_1764_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
v___y_1776_ = _res.v0;
v___y_1777_ = _res.v1;
}
if (v___y_1777_ == 0)
{
lean_object* v___y_1778_; uint8_t v___y_1779_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify(v_arg_1743_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
v___y_1778_ = _res.v0;
v___y_1779_ = _res.v1;
}
if (v___y_1779_ == 0)
{
lean_object* v___x_1780_; uint8_t v_tag_1781_; 
v___x_1780_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_1780_, 0, v___y_1776_);
lean_ctor_set(v___x_1780_, 1, v___y_1778_);
v_tag_1781_ = 0;
struct lean_results_1 _res = {v___x_1780_, v_tag_1781_};
return _res;
}
else
{
lean_dec(v___y_1776_);
struct lean_results_1 _res = {v___y_1778_, v___y_1779_};
return _res;
}
}
else
{
lean_dec_ref(v_arg_1743_);
struct lean_results_1 _res = {v___y_1776_, v___y_1777_};
return _res;
}
}
}
}
else
{
uint8_t v___x_1782_; 
lean_dec_ref(v___x_1766_);
v___x_1782_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isSMulInst(v___y_1731_, v_arg_1765_);
lean_dec_ref(v_arg_1765_);
lean_dec(v___y_1731_);
if (v___x_1782_ == 0)
{
lean_dec_ref(v_arg_1764_);
lean_dec_ref(v_arg_1743_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v___y_1785_; uint8_t v___y_1786_; 
{
struct lean_results_1 _res = l_Lean_Meta_getNatValue_x3f(v_arg_1764_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
v___y_1785_ = _res.v0;
v___y_1786_ = _res.v1;
}
lean_dec_ref(v_arg_1764_);
if (v___y_1786_ == 0)
{
if (lean_obj_tag(v___y_1785_) == 1)
{
lean_object* v_val_1787_; lean_object* v___y_1788_; uint8_t v___y_1789_; 
lean_dec_ref(v_e_1717_);
v_val_1787_ = lean_ctor_get(v___y_1785_, 0);
lean_inc(v_val_1787_);
lean_dec_ref_known(v___y_1785_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify(v_arg_1743_, v_a_1718_, v_a_1719_, v_a_1720_, v_a_1721_, v_a_1722_, v_a_1723_, v_a_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
v___y_1788_ = _res.v0;
v___y_1789_ = _res.v1;
}
if (v___y_1789_ == 0)
{
lean_object* v___x_1790_; uint8_t v_tag_1791_; 
v___x_1790_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1790_, 0, v_val_1787_);
lean_ctor_set(v___x_1790_, 1, v___y_1788_);
v_tag_1791_ = 0;
struct lean_results_1 _res = {v___x_1790_, v_tag_1791_};
return _res;
}
else
{
lean_dec(v_val_1787_);
struct lean_results_1 _res = {v___y_1788_, v___y_1789_};
return _res;
}
}
else
{
lean_dec(v___y_1785_);
lean_dec_ref(v_arg_1743_);
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
}
else
{
uint8_t v_tag_1794_; 
lean_dec_ref(v_arg_1743_);
lean_dec_ref(v_e_1717_);
v_tag_1794_ = 1;
struct lean_results_1 _res = {v___y_1785_, v_tag_1794_};
return _res;
}
}
}
}
}
}
}
else
{
lean_object* v_zero_1795_; lean_object* v___y_1796_; uint8_t v___y_1797_; 
lean_dec_ref(v___x_1750_);
lean_dec_ref(v___x_1744_);
lean_dec_ref(v_arg_1743_);
lean_dec_ref(v___x_1739_);
v_zero_1795_ = lean_ctor_get(v___y_1731_, 13);
lean_inc_ref(v_zero_1795_);
lean_dec(v___y_1731_);
lean_inc_ref(v_e_1717_);
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqD(v_e_1717_, v_zero_1795_, v_a_1726_, v_a_1727_, v_a_1728_, v_a_1729_);
v___y_1796_ = _res.v0;
v___y_1797_ = _res.v1;
}
if (v___y_1797_ == 0)
{
uint8_t v___x_1798_; 
v___x_1798_ = lean_unbox(v___y_1796_);
lean_dec(v___y_1796_);
if (v___x_1798_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v___x_1801_; uint8_t v_tag_1802_; 
lean_dec_ref(v_e_1717_);
v___x_1801_ = lean_box(0);
v_tag_1802_ = 0;
struct lean_results_1 _res = {v___x_1801_, v_tag_1802_};
return _res;
}
}
else
{
uint8_t v_tag_1803_; 
lean_dec_ref(v_e_1717_);
v_tag_1803_ = 1;
struct lean_results_1 _res = {v___y_1796_, v_tag_1803_};
return _res;
}
}
}
}
else
{
uint8_t v___x_1804_; 
lean_dec_ref(v___x_1744_);
lean_dec_ref(v___x_1739_);
v___x_1804_ = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_isZeroInst(v___y_1731_, v_arg_1743_);
lean_dec_ref(v_arg_1743_);
lean_dec(v___y_1731_);
if (v___x_1804_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reifyVar___redArg(v_e_1717_, v_a_1718_);
}
else
{
lean_object* v___x_1807_; uint8_t v_tag_1808_; 
lean_dec_ref(v_e_1717_);
v___x_1807_ = lean_box(0);
v_tag_1808_ = 0;
struct lean_results_1 _res = {v___x_1807_, v_tag_1808_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1809_; 
lean_dec(v___y_1731_);
lean_dec_ref(v_e_1717_);
v_tag_1809_ = 1;
struct lean_results_1 _res = {v___y_1733_, v_tag_1809_};
return _res;
}
}
else
{
uint8_t v_tag_1810_; 
lean_dec_ref(v_e_1717_);
v_tag_1810_ = 1;
struct lean_results_1 _res = {v___y_1731_, v_tag_1810_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify___boxed(lean_object* v_e_1811_, lean_object* v_a_1812_, lean_object* v_a_1813_, lean_object* v_a_1814_, lean_object* v_a_1815_, lean_object* v_a_1816_, lean_object* v_a_1817_, lean_object* v_a_1818_, lean_object* v_a_1819_, lean_object* v_a_1820_, lean_object* v_a_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_){
_start:
{
lean_object* v_res_1825_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify(v_e_1811_, v_a_1812_, v_a_1813_, v_a_1814_, v_a_1815_, v_a_1816_, v_a_1817_, v_a_1818_, v_a_1819_, v_a_1820_, v_a_1821_, v_a_1822_, v_a_1823_);
v_res_1825_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1825_, 0, _res.v0);
}
lean_dec(v_a_1823_);
lean_dec_ref(v_a_1822_);
lean_dec(v_a_1821_);
lean_dec_ref(v_a_1820_);
lean_dec(v_a_1819_);
lean_dec_ref(v_a_1818_);
lean_dec(v_a_1817_);
lean_dec_ref(v_a_1816_);
lean_dec(v_a_1815_);
lean_dec(v_a_1814_);
lean_dec(v_a_1813_);
lean_dec(v_a_1812_);
return v_res_1825_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__0(lean_object* v___y_1826_){
_start:
{
lean_inc_ref(v___y_1826_);
return v___y_1826_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__0___boxed(lean_object* v___y_1827_){
_start:
{
lean_object* v_res_1828_; 
v_res_1828_ = l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__0(v___y_1827_);
lean_dec_ref(v___y_1827_);
return v_res_1828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2(lean_object* v_a_1836_, lean_object* v_a_1837_, lean_object* v_a_1838_, lean_object* v_a_1839_, lean_object* v_b_1840_, lean_object* v_ctx_1841_, lean_object* v___y_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_){
_start:
{
lean_object* v_type_1855_; lean_object* v_u_1856_; lean_object* v_natModuleInst_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; lean_object* v___x_1861_; lean_object* v___x_1862_; lean_object* v___x_1863_; lean_object* v___x_1864_; lean_object* v___x_1865_; lean_object* v___y_1866_; uint8_t v___y_1867_; 
v_type_1855_ = lean_ctor_get(v_a_1836_, 2);
lean_inc_ref(v_type_1855_);
v_u_1856_ = lean_ctor_get(v_a_1836_, 3);
lean_inc(v_u_1856_);
v_natModuleInst_1857_ = lean_ctor_get(v_a_1836_, 4);
lean_inc_ref(v_natModuleInst_1857_);
lean_dec_ref(v_a_1836_);
v___x_1858_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___closed__2));
v___x_1859_ = lean_box(0);
v___x_1860_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1860_, 0, v_u_1856_);
lean_ctor_set(v___x_1860_, 1, v___x_1859_);
v___x_1861_ = l_Lean_mkConst(v___x_1858_, v___x_1860_);
v___x_1862_ = l_Lean_Meta_Grind_Arith_Linear_ofLinExpr(v_a_1837_);
v___x_1863_ = l_Lean_Meta_Grind_Arith_Linear_ofLinExpr(v_a_1838_);
v___x_1864_ = l_Lean_eagerReflBoolTrue;
v___x_1865_ = l_Lean_mkApp6(v___x_1861_, v_type_1855_, v_natModuleInst_1857_, v_ctx_1841_, v___x_1862_, v___x_1863_, v___x_1864_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkDiseqProof(v_a_1839_, v_b_1840_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_);
v___y_1866_ = _res.v0;
v___y_1867_ = _res.v1;
}
if (v___y_1867_ == 0)
{
lean_object* v___x_1868_; 
v___x_1868_ = l_Lean_Expr_app___override(v___y_1866_, v___x_1865_);
return l_Lean_Meta_Grind_closeGoal(v___x_1868_, v___y_1844_, v___y_1845_, v___y_1846_, v___y_1847_, v___y_1848_, v___y_1849_, v___y_1850_, v___y_1851_, v___y_1852_, v___y_1853_);
}
else
{
uint8_t v_tag_1871_; 
lean_dec_ref(v___x_1865_);
v_tag_1871_ = 1;
struct lean_results_1 _res = {v___y_1866_, v_tag_1871_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2___boxed(lean_object** _args){
lean_object* v_a_1872_ = _args[0];
lean_object* v_a_1873_ = _args[1];
lean_object* v_a_1874_ = _args[2];
lean_object* v_a_1875_ = _args[3];
lean_object* v_b_1876_ = _args[4];
lean_object* v_ctx_1877_ = _args[5];
lean_object* v___y_1878_ = _args[6];
lean_object* v___y_1879_ = _args[7];
lean_object* v___y_1880_ = _args[8];
lean_object* v___y_1881_ = _args[9];
lean_object* v___y_1882_ = _args[10];
lean_object* v___y_1883_ = _args[11];
lean_object* v___y_1884_ = _args[12];
lean_object* v___y_1885_ = _args[13];
lean_object* v___y_1886_ = _args[14];
lean_object* v___y_1887_ = _args[15];
lean_object* v___y_1888_ = _args[16];
lean_object* v___y_1889_ = _args[17];
lean_object* v___y_1890_ = _args[18];
_start:
{
lean_object* v_res_1891_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2(v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_b_1876_, v_ctx_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_);
v_res_1891_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1891_, 0, _res.v0);
}
lean_dec(v___y_1889_);
lean_dec_ref(v___y_1888_);
lean_dec(v___y_1887_);
lean_dec_ref(v___y_1886_);
lean_dec(v___y_1885_);
lean_dec_ref(v___y_1884_);
lean_dec(v___y_1883_);
lean_dec_ref(v___y_1882_);
lean_dec(v___y_1881_);
lean_dec(v___y_1880_);
lean_dec(v___y_1879_);
lean_dec(v___y_1878_);
return v_res_1891_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__1(lean_object* v_vars_1892_, lean_object* v_x_1893_){
_start:
{
lean_object* v___x_1894_; 
v___x_1894_ = lean_array_fget_borrowed(v_vars_1892_, v_x_1893_);
lean_inc(v___x_1894_);
return v___x_1894_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__1___boxed(lean_object* v_vars_1895_, lean_object* v_x_1896_){
_start:
{
lean_object* v_res_1897_; 
v_res_1897_ = l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__1(v_vars_1895_, v_x_1896_);
lean_dec(v_x_1896_);
lean_dec_ref(v_vars_1895_);
return v_res_1897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(lean_object* v_a_1899_, lean_object* v_b_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_, lean_object* v_a_1903_, lean_object* v_a_1904_, lean_object* v_a_1905_, lean_object* v_a_1906_, lean_object* v_a_1907_, lean_object* v_a_1908_, lean_object* v_a_1909_, lean_object* v_a_1910_, lean_object* v_a_1911_){
_start:
{
lean_object* v___f_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; lean_object* v___x_1916_; lean_object* v_a_1918_; lean_object* v___y_1922_; lean_object* v___y_1924_; uint8_t v___y_1925_; 
v___f_1913_ = ((lean_object*)(l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___closed__0));
v___x_1914_ = lean_unsigned_to_nat(0u);
v___x_1915_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3, &l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_ReifyM_run___redArg___closed__3);
v___x_1916_ = lean_st_mk_ref(v___x_1915_);
lean_inc_ref(v_a_1899_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify(v_a_1899_, v___x_1916_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_);
v___y_1924_ = _res.v0;
v___y_1925_ = _res.v1;
}
if (v___y_1925_ == 0)
{
lean_object* v___y_1926_; uint8_t v___y_1927_; 
lean_inc_ref(v_b_1900_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule_0__Lean_Meta_Grind_Arith_Linear_reify(v_b_1900_, v___x_1916_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_);
v___y_1926_ = _res.v0;
v___y_1927_ = _res.v1;
}
if (v___y_1927_ == 0)
{
lean_object* v___x_1928_; lean_object* v___x_1929_; uint8_t v___x_1930_; 
lean_inc(v___y_1924_);
v___x_1928_ = l_Lean_Grind_Linarith_Expr_toPolyN(v___y_1924_);
lean_inc(v___y_1926_);
v___x_1929_ = l_Lean_Grind_Linarith_Expr_toPolyN(v___y_1926_);
v___x_1930_ = l_Lean_Grind_Linarith_instBEqPoly_beq(v___x_1928_, v___x_1929_);
lean_dec(v___x_1929_);
lean_dec(v___x_1928_);
if (v___x_1930_ == 0)
{
lean_object* v___x_1931_; 
lean_dec(v___y_1926_);
lean_dec(v___y_1924_);
lean_dec_ref(v_b_1900_);
lean_dec_ref(v_a_1899_);
v___x_1931_ = lean_box(0);
v_a_1918_ = v___x_1931_;
goto v___jp_1917_;
}
else
{
lean_object* v___y_1932_; uint8_t v___y_1933_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_getNatStruct(v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
if (v___y_1933_ == 0)
{
lean_object* v___x_1934_; lean_object* v_vars_1935_; lean_object* v___x_1936_; uint8_t v___x_1937_; 
v___x_1934_ = lean_st_ref_get(v___x_1916_);
v_vars_1935_ = lean_ctor_get(v___x_1934_, 1);
lean_inc_ref(v_vars_1935_);
lean_dec(v___x_1934_);
v___x_1936_ = lean_array_get_size(v_vars_1935_);
v___x_1937_ = lean_nat_dec_lt(v___x_1914_, v___x_1936_);
if (v___x_1937_ == 0)
{
lean_object* v_type_1938_; lean_object* v_zero_1939_; lean_object* v___x_1940_; lean_object* v___y_1941_; uint8_t v___y_1942_; 
lean_dec_ref(v_vars_1935_);
v_type_1938_ = lean_ctor_get(v___y_1932_, 2);
v_zero_1939_ = lean_ctor_get(v___y_1932_, 13);
lean_inc_ref(v_zero_1939_);
v___x_1940_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1940_, 0, v_zero_1939_);
lean_inc_ref(v_type_1938_);
{
struct lean_results_1 _res = l_Lean_RArray_toExpr___redArg(v_type_1938_, v___f_1913_, v___x_1940_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_);
v___y_1941_ = _res.v0;
v___y_1942_ = _res.v1;
}
if (v___y_1942_ == 0)
{
lean_object* v___x_1943_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2(v___y_1932_, v___y_1924_, v___y_1926_, v_a_1899_, v_b_1900_, v___y_1941_, v___x_1916_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_);
v___x_1943_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1943_, 0, _res.v0);
}
v___y_1922_ = v___x_1943_;
goto v___jp_1921_;
}
else
{
uint8_t v_tag_1944_; 
lean_dec(v___y_1932_);
lean_dec(v___y_1926_);
lean_dec(v___y_1924_);
lean_dec(v___x_1916_);
lean_dec_ref(v_b_1900_);
lean_dec_ref(v_a_1899_);
v_tag_1944_ = 1;
struct lean_results_1 _res = {v___y_1941_, v_tag_1944_};
return _res;
}
}
else
{
lean_object* v_type_1945_; lean_object* v___f_1946_; lean_object* v___x_1947_; lean_object* v___y_1948_; uint8_t v___y_1949_; 
v_type_1945_ = lean_ctor_get(v___y_1932_, 2);
v___f_1946_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__1___boxed), 2, 1);
lean_closure_set(v___f_1946_, 0, v_vars_1935_);
v___x_1947_ = l_Lean_RArray_ofFn___redArg(v___x_1936_, v___f_1946_);
lean_inc_ref(v_type_1945_);
{
struct lean_results_1 _res = l_Lean_RArray_toExpr___redArg(v_type_1945_, v___f_1913_, v___x_1947_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_);
v___y_1948_ = _res.v0;
v___y_1949_ = _res.v1;
}
if (v___y_1949_ == 0)
{
lean_object* v___x_1950_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___lam__2(v___y_1932_, v___y_1924_, v___y_1926_, v_a_1899_, v_b_1900_, v___y_1948_, v___x_1916_, v_a_1901_, v_a_1902_, v_a_1903_, v_a_1904_, v_a_1905_, v_a_1906_, v_a_1907_, v_a_1908_, v_a_1909_, v_a_1910_, v_a_1911_);
v___x_1950_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1950_, 0, _res.v0);
}
v___y_1922_ = v___x_1950_;
goto v___jp_1921_;
}
else
{
uint8_t v_tag_1951_; 
lean_dec(v___y_1932_);
lean_dec(v___y_1926_);
lean_dec(v___y_1924_);
lean_dec(v___x_1916_);
lean_dec_ref(v_b_1900_);
lean_dec_ref(v_a_1899_);
v_tag_1951_ = 1;
struct lean_results_1 _res = {v___y_1948_, v_tag_1951_};
return _res;
}
}
}
else
{
uint8_t v_tag_1952_; 
lean_dec(v___y_1926_);
lean_dec(v___y_1924_);
lean_dec(v___x_1916_);
lean_dec_ref(v_b_1900_);
lean_dec_ref(v_a_1899_);
v_tag_1952_ = 1;
struct lean_results_1 _res = {v___y_1932_, v_tag_1952_};
return _res;
}
}
}
else
{
uint8_t v_tag_1953_; 
lean_dec(v___y_1924_);
lean_dec(v___x_1916_);
lean_dec_ref(v_b_1900_);
lean_dec_ref(v_a_1899_);
v_tag_1953_ = 1;
struct lean_results_1 _res = {v___y_1926_, v_tag_1953_};
return _res;
}
}
else
{
uint8_t v_tag_1954_; 
lean_dec(v___x_1916_);
lean_dec_ref(v_b_1900_);
lean_dec_ref(v_a_1899_);
v_tag_1954_ = 1;
struct lean_results_1 _res = {v___y_1924_, v_tag_1954_};
return _res;
}
v___jp_1917_:
{
lean_object* v___x_1919_; uint8_t v_tag_1920_; 
v___x_1919_ = lean_st_ref_get(v___x_1916_);
lean_dec(v___x_1916_);
lean_dec(v___x_1919_);
v_tag_1920_ = 0;
struct lean_results_1 _res = {v_a_1918_, v_tag_1920_};
return _res;
}
v___jp_1921_:
{
if (lean_ptr_tag(v___y_1922_) == 0)
{
lean_object* v_a_1923_; 
v_a_1923_ = lean_ctor_get(v___y_1922_, 0);
lean_inc(v_a_1923_);
lean_dec_ref_known(v___y_1922_, 1);
v_a_1918_ = v_a_1923_;
goto v___jp_1917_;
}
else
{
lean_dec(v___x_1916_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_1922_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_1922_);
lean_dec_ref(v___y_1922_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq___boxed(lean_object* v_a_1955_, lean_object* v_b_1956_, lean_object* v_a_1957_, lean_object* v_a_1958_, lean_object* v_a_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_){
_start:
{
lean_object* v_res_1969_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Arith_Linear_normNatModuleDiseq(v_a_1955_, v_b_1956_, v_a_1957_, v_a_1958_, v_a_1959_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_);
v_res_1969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1969_, 0, _res.v0);
}
lean_dec(v_a_1967_);
lean_dec_ref(v_a_1966_);
lean_dec(v_a_1965_);
lean_dec_ref(v_a_1964_);
lean_dec(v_a_1963_);
lean_dec_ref(v_a_1962_);
lean_dec(v_a_1961_);
lean_dec_ref(v_a_1960_);
lean_dec(v_a_1959_);
lean_dec(v_a_1958_);
lean_dec(v_a_1957_);
return v_res_1969_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Module_OfNatModule(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Module_NatModuleNorm(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Diseq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Nat_Order(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_Order_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Lean_Data_RArray(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Module_OfNatModule(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Module_NatModuleNorm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Diseq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Nat_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(uint8_t builtin);
lean_object* initialize_Init_Grind_Module_OfNatModule(uint8_t builtin);
lean_object* initialize_Init_Grind_Module_NatModuleNorm(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Diseq(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr(uint8_t builtin);
lean_object* initialize_Init_Data_Nat_Order(uint8_t builtin);
lean_object* initialize_Init_Data_Order_Lemmas(uint8_t builtin);
lean_object* initialize_Lean_Data_RArray(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_LinearM(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Module_OfNatModule(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Module_NatModuleNorm(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Diseq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Arith_Linear_ToExpr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Nat_Order(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_Order_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Data_RArray(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Arith_Linear_OfNatModule(builtin);
}
#ifdef __cplusplus
}
#endif
