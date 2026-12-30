// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Core
// Imports: public import Lean.Meta.Tactic.Grind.Types import Lean.Meta.Tactic.Grind.Inv import Lean.Meta.Tactic.Grind.Util import Lean.Meta.Tactic.Grind.PP import Lean.Meta.Tactic.Grind.Ctor import Lean.Meta.Tactic.Grind.Beta import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.Tactic.Grind.Internalize import Init.Omega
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
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_getParents___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_ParentSet_elems(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_setENode___redArg(lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_stringToMessageData(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_propagateDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
struct lean_results_1 l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_checkInvariants(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_ppState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
extern lean_object* l_Lean_eagerReflBoolFalse;
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_propagateCtor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_propagateUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_synthInstance_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushNewFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_PendingSolverPropagations_propagate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_DelayedTheoremInstance_check(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Meta_Grind_Goal_getRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_propagateBetaEqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_mergeTerms___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_resetParentsOf___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_copyParentsTo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addCongrTable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint8_t l_Lean_Expr_isArrow(lean_object*);
uint8_t l_Lean_Meta_Grind_isMatchCond(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isCongrRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getEqc(lean_object*, lean_object*, uint8_t);
uint64_t l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(lean_object*, lean_object*);
uint8_t l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_isFalseExpr___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_ENode_isCongrRoot(lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
struct lean_results_1 l_Lean_Meta_Grind_ppENodeRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getFnRoots(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getEqcLambdas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_markAsInconsistent___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_process_to_do(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_newEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Solvers_newDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "parent"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3_value_aux_0),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3_value_aux_1),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(5, 81, 119, 21, 241, 124, 41, 97)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3_value;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__4_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6;
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "remove: "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__7 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__7_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "reinsert: "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__1_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "True"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "intro"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__5_value),LEAN_SCALAR_PTR_LITERAL(78, 21, 103, 131, 118, 13, 187, 164)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__6_value),LEAN_SCALAR_PTR_LITERAL(177, 152, 123, 219, 220, 182, 189, 250)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "eq_false_of_decide"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__0_value),LEAN_SCALAR_PTR_LITERAL(171, 157, 112, 124, 91, 52, 64, 56)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "beta"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1_value_aux_1),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 64, 101, 181, 200, 140, 42, 219)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "curr: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__3_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "parent: "};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "fn: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ", parents: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_propagateBeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "fns: "};
static const lean_object* l_Lean_Meta_Grind_propagateBeta___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBeta___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBeta___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBeta___closed__1;
static const lean_string_object l_Lean_Meta_Grind_propagateBeta___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ", lams: "};
static const lean_object* l_Lean_Meta_Grind_propagateBeta___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBeta___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBeta___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBeta___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBeta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___boxed(lean_object**);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "Inhabited"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 88, 86, 106, 191, 136, 33, 185)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "default"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(164, 88, 86, 106, 191, 136, 33, 185)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(174, 152, 115, 107, 166, 56, 116, 8)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "Subsingleton"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(23, 130, 42, 228, 248, 162, 23, 186)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__5_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5(lean_object*, lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0_value_aux_0),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " new root "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "adding "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__6_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 3, .m_data = " ↦ "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__8_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "after addEqStep, "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "eqc"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__2_value),LEAN_SCALAR_PTR_LITERAL(49, 235, 244, 178, 10, 61, 92, 220)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " and "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__5_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = " are already in the same equivalence class"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addNewEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNewEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__0_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "assert"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__2_value),LEAN_SCALAR_PTR_LITERAL(157, 181, 250, 47, 64, 71, 92, 131)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_grind_process_to_do(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_add(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addHypothesis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addHypothesis___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(lean_object* v_e_1_, uint8_t v_flippedNew_2_, lean_object* v_targetNew_x3f_3_, lean_object* v_proofNew_x3f_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
lean_object* v___x_11_; lean_object* v___y_12_; uint8_t v___y_13_; 
v___x_11_ = lean_st_ref_get(v_a_5_);
lean_inc_ref(v_e_1_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_11_, v_e_1_, v_a_6_, v_a_7_, v_a_8_, v_a_9_);
v___y_12_ = _res.v0;
v___y_13_ = _res.v1;
}
lean_dec(v___x_11_);
if (v___y_13_ == 0)
{
lean_object* v_self_14_; lean_object* v_next_15_; lean_object* v_root_16_; lean_object* v_congr_17_; lean_object* v_target_x3f_18_; lean_object* v_proof_x3f_19_; uint8_t v_flipped_20_; lean_object* v_size_21_; uint8_t v_interpreted_22_; uint8_t v_ctor_23_; uint8_t v_hasLambdas_24_; uint8_t v_heqProofs_25_; lean_object* v_idx_26_; lean_object* v_generation_27_; lean_object* v_mt_28_; lean_object* v_sTerms_29_; uint8_t v_funCC_30_; lean_object* v_ematchDiagSource_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_56_; 
v_self_14_ = lean_ctor_get(v___y_12_, 0);
v_next_15_ = lean_ctor_get(v___y_12_, 1);
v_root_16_ = lean_ctor_get(v___y_12_, 2);
v_congr_17_ = lean_ctor_get(v___y_12_, 3);
v_target_x3f_18_ = lean_ctor_get(v___y_12_, 4);
v_proof_x3f_19_ = lean_ctor_get(v___y_12_, 5);
v_flipped_20_ = lean_ctor_get_uint8(v___y_12_, sizeof(void*)*12);
v_size_21_ = lean_ctor_get(v___y_12_, 6);
v_interpreted_22_ = lean_ctor_get_uint8(v___y_12_, sizeof(void*)*12 + 1);
v_ctor_23_ = lean_ctor_get_uint8(v___y_12_, sizeof(void*)*12 + 2);
v_hasLambdas_24_ = lean_ctor_get_uint8(v___y_12_, sizeof(void*)*12 + 3);
v_heqProofs_25_ = lean_ctor_get_uint8(v___y_12_, sizeof(void*)*12 + 4);
v_idx_26_ = lean_ctor_get(v___y_12_, 7);
v_generation_27_ = lean_ctor_get(v___y_12_, 8);
v_mt_28_ = lean_ctor_get(v___y_12_, 9);
v_sTerms_29_ = lean_ctor_get(v___y_12_, 10);
v_funCC_30_ = lean_ctor_get_uint8(v___y_12_, sizeof(void*)*12 + 5);
v_ematchDiagSource_31_ = lean_ctor_get(v___y_12_, 11);
v_isSharedCheck_56_ = !lean_is_exclusive(v___y_12_);
if (v_isSharedCheck_56_ == 0)
{
v___x_33_ = v___y_12_;
v_isShared_34_ = v_isSharedCheck_56_;
goto v_resetjp_32_;
}
else
{
lean_inc(v_ematchDiagSource_31_);
lean_inc(v_sTerms_29_);
lean_inc(v_mt_28_);
lean_inc(v_generation_27_);
lean_inc(v_idx_26_);
lean_inc(v_size_21_);
lean_inc(v_proof_x3f_19_);
lean_inc(v_target_x3f_18_);
lean_inc(v_congr_17_);
lean_inc(v_root_16_);
lean_inc(v_next_15_);
lean_inc(v_self_14_);
lean_dec(v___y_12_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_56_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___y_36_; 
if (lean_obj_tag(v_target_x3f_18_) == 1)
{
lean_object* v_val_42_; lean_object* v___x_44_; uint8_t v_isShared_45_; uint8_t v_isSharedCheck_55_; 
v_val_42_ = lean_ctor_get(v_target_x3f_18_, 0);
v_isSharedCheck_55_ = !lean_is_exclusive(v_target_x3f_18_);
if (v_isSharedCheck_55_ == 0)
{
v___x_44_ = v_target_x3f_18_;
v_isShared_45_ = v_isSharedCheck_55_;
goto v_resetjp_43_;
}
else
{
lean_inc(v_val_42_);
lean_dec(v_target_x3f_18_);
v___x_44_ = lean_box(0);
v_isShared_45_ = v_isSharedCheck_55_;
goto v_resetjp_43_;
}
v_resetjp_43_:
{
uint8_t v___y_47_; 
if (v_flipped_20_ == 0)
{
uint8_t v___x_53_; 
v___x_53_ = 1;
v___y_47_ = v___x_53_;
goto v___jp_46_;
}
else
{
uint8_t v___x_54_; 
v___x_54_ = 0;
v___y_47_ = v___x_54_;
goto v___jp_46_;
}
v___jp_46_:
{
lean_object* v___x_49_; 
lean_inc_ref(v_e_1_);
if (v_isShared_45_ == 0)
{
lean_ctor_set(v___x_44_, 0, v_e_1_);
v___x_49_ = v___x_44_;
goto v_reusejp_48_;
}
else
{
lean_object* v_reuseFailAlloc_52_; 
v_reuseFailAlloc_52_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_52_, 0, v_e_1_);
v___x_49_ = v_reuseFailAlloc_52_;
goto v_reusejp_48_;
}
v_reusejp_48_:
{
lean_object* v___y_50_; uint8_t v___y_51_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(v_val_42_, v___y_47_, v___x_49_, v_proof_x3f_19_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_);
v___y_50_ = _res.v0;
v___y_51_ = _res.v1;
}
if (v___y_51_ == 0)
{
lean_dec(v___y_50_);
v___y_36_ = v_a_5_;
goto v___jp_35_;
}
else
{
lean_del_object(v___x_33_);
lean_dec(v_ematchDiagSource_31_);
lean_dec(v_sTerms_29_);
lean_dec(v_mt_28_);
lean_dec(v_generation_27_);
lean_dec(v_idx_26_);
lean_dec(v_size_21_);
lean_dec_ref(v_congr_17_);
lean_dec_ref(v_root_16_);
lean_dec_ref(v_next_15_);
lean_dec_ref(v_self_14_);
lean_dec(v_proofNew_x3f_4_);
lean_dec(v_targetNew_x3f_3_);
lean_dec_ref(v_e_1_);
struct lean_results_1 _res = {v___y_50_, v___y_51_};
return _res;
}
}
}
}
}
else
{
lean_dec(v_proof_x3f_19_);
lean_dec(v_target_x3f_18_);
v___y_36_ = v_a_5_;
goto v___jp_35_;
}
v___jp_35_:
{
lean_object* v___x_38_; 
if (v_isShared_34_ == 0)
{
lean_ctor_set(v___x_33_, 5, v_proofNew_x3f_4_);
lean_ctor_set(v___x_33_, 4, v_targetNew_x3f_3_);
v___x_38_ = v___x_33_;
goto v_reusejp_37_;
}
else
{
lean_object* v_reuseFailAlloc_41_; 
v_reuseFailAlloc_41_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_41_, 0, v_self_14_);
lean_ctor_set(v_reuseFailAlloc_41_, 1, v_next_15_);
lean_ctor_set(v_reuseFailAlloc_41_, 2, v_root_16_);
lean_ctor_set(v_reuseFailAlloc_41_, 3, v_congr_17_);
lean_ctor_set(v_reuseFailAlloc_41_, 4, v_targetNew_x3f_3_);
lean_ctor_set(v_reuseFailAlloc_41_, 5, v_proofNew_x3f_4_);
lean_ctor_set(v_reuseFailAlloc_41_, 6, v_size_21_);
lean_ctor_set(v_reuseFailAlloc_41_, 7, v_idx_26_);
lean_ctor_set(v_reuseFailAlloc_41_, 8, v_generation_27_);
lean_ctor_set(v_reuseFailAlloc_41_, 9, v_mt_28_);
lean_ctor_set(v_reuseFailAlloc_41_, 10, v_sTerms_29_);
lean_ctor_set(v_reuseFailAlloc_41_, 11, v_ematchDiagSource_31_);
lean_ctor_set_uint8(v_reuseFailAlloc_41_, sizeof(void*)*12 + 1, v_interpreted_22_);
lean_ctor_set_uint8(v_reuseFailAlloc_41_, sizeof(void*)*12 + 2, v_ctor_23_);
lean_ctor_set_uint8(v_reuseFailAlloc_41_, sizeof(void*)*12 + 3, v_hasLambdas_24_);
lean_ctor_set_uint8(v_reuseFailAlloc_41_, sizeof(void*)*12 + 4, v_heqProofs_25_);
lean_ctor_set_uint8(v_reuseFailAlloc_41_, sizeof(void*)*12 + 5, v_funCC_30_);
v___x_38_ = v_reuseFailAlloc_41_;
goto v_reusejp_37_;
}
v_reusejp_37_:
{
lean_ctor_set_uint8(v___x_38_, sizeof(void*)*12, v_flippedNew_2_);
return l_Lean_Meta_Grind_setENode___redArg(v_e_1_, v___x_38_, v___y_36_);
}
}
}
}
else
{
uint8_t v_tag_57_; 
lean_dec(v_proofNew_x3f_4_);
lean_dec(v_targetNew_x3f_3_);
lean_dec_ref(v_e_1_);
v_tag_57_ = 1;
struct lean_results_1 _res = {v___y_12_, v_tag_57_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg___boxed(lean_object* v_e_58_, lean_object* v_flippedNew_59_, lean_object* v_targetNew_x3f_60_, lean_object* v_proofNew_x3f_61_, lean_object* v_a_62_, lean_object* v_a_63_, lean_object* v_a_64_, lean_object* v_a_65_, lean_object* v_a_66_, lean_object* v_a_67_){
_start:
{
uint8_t v_flippedNew_boxed_68_; lean_object* v_res_69_; 
v_flippedNew_boxed_68_ = lean_unbox(v_flippedNew_59_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(v_e_58_, v_flippedNew_boxed_68_, v_targetNew_x3f_60_, v_proofNew_x3f_61_, v_a_62_, v_a_63_, v_a_64_, v_a_65_, v_a_66_);
v_res_69_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_69_, 0, _res.v0);
}
lean_dec(v_a_66_);
lean_dec_ref(v_a_65_);
lean_dec(v_a_64_);
lean_dec_ref(v_a_63_);
lean_dec(v_a_62_);
return v_res_69_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go(lean_object* v_e_70_, uint8_t v_flippedNew_71_, lean_object* v_targetNew_x3f_72_, lean_object* v_proofNew_x3f_73_, lean_object* v_a_74_, lean_object* v_a_75_, lean_object* v_a_76_, lean_object* v_a_77_, lean_object* v_a_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(v_e_70_, v_flippedNew_71_, v_targetNew_x3f_72_, v_proofNew_x3f_73_, v_a_74_, v_a_80_, v_a_81_, v_a_82_, v_a_83_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___boxed(lean_object* v_e_87_, lean_object* v_flippedNew_88_, lean_object* v_targetNew_x3f_89_, lean_object* v_proofNew_x3f_90_, lean_object* v_a_91_, lean_object* v_a_92_, lean_object* v_a_93_, lean_object* v_a_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_){
_start:
{
uint8_t v_flippedNew_boxed_102_; lean_object* v_res_103_; 
v_flippedNew_boxed_102_ = lean_unbox(v_flippedNew_88_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go(v_e_87_, v_flippedNew_boxed_102_, v_targetNew_x3f_89_, v_proofNew_x3f_90_, v_a_91_, v_a_92_, v_a_93_, v_a_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_);
v_res_103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_103_, 0, _res.v0);
}
lean_dec(v_a_100_);
lean_dec_ref(v_a_99_);
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec_ref(v_a_95_);
lean_dec(v_a_94_);
lean_dec_ref(v_a_93_);
lean_dec(v_a_92_);
lean_dec(v_a_91_);
return v_res_103_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(lean_object* v_e_104_, lean_object* v_a_105_, lean_object* v_a_106_, lean_object* v_a_107_, lean_object* v_a_108_, lean_object* v_a_109_){
_start:
{
uint8_t v___x_111_; lean_object* v___x_112_; 
v___x_111_ = 0;
v___x_112_ = lean_box(0);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(v_e_104_, v___x_111_, v___x_112_, v___x_112_, v_a_105_, v_a_106_, v_a_107_, v_a_108_, v_a_109_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg___boxed(lean_object* v_e_115_, lean_object* v_a_116_, lean_object* v_a_117_, lean_object* v_a_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_){
_start:
{
lean_object* v_res_122_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(v_e_115_, v_a_116_, v_a_117_, v_a_118_, v_a_119_, v_a_120_);
v_res_122_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_122_, 0, _res.v0);
}
lean_dec(v_a_120_);
lean_dec_ref(v_a_119_);
lean_dec(v_a_118_);
lean_dec_ref(v_a_117_);
lean_dec(v_a_116_);
return v_res_122_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans(lean_object* v_e_123_, lean_object* v_a_124_, lean_object* v_a_125_, lean_object* v_a_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(v_e_123_, v_a_124_, v_a_130_, v_a_131_, v_a_132_, v_a_133_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___boxed(lean_object* v_e_137_, lean_object* v_a_138_, lean_object* v_a_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
lean_object* v_res_149_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans(v_e_137_, v_a_138_, v_a_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_);
v_res_149_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_149_, 0, _res.v0);
}
lean_dec(v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec_ref(v_a_140_);
lean_dec(v_a_139_);
lean_dec(v_a_138_);
return v_res_149_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(lean_object* v_parent_150_){
_start:
{
uint8_t v___x_151_; 
v___x_151_ = l_Lean_Expr_isApp(v_parent_150_);
if (v___x_151_ == 0)
{
uint8_t v___x_152_; 
v___x_152_ = l_Lean_Expr_isArrow(v_parent_150_);
return v___x_152_;
}
else
{
uint8_t v___x_153_; 
v___x_153_ = l_Lean_Meta_Grind_isMatchCond(v_parent_150_);
if (v___x_153_ == 0)
{
return v___x_151_;
}
else
{
uint8_t v___x_154_; 
v___x_154_ = l_Lean_Expr_isArrow(v_parent_150_);
return v___x_154_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant___boxed(lean_object* v_parent_155_){
_start:
{
uint8_t v_res_156_; lean_object* v_r_157_; 
v_res_156_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(v_parent_155_);
lean_dec_ref(v_parent_155_);
v_r_157_ = lean_box(v_res_156_);
return v_r_157_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(lean_object* v_msgData_158_, lean_object* v___y_159_, lean_object* v___y_160_, lean_object* v___y_161_, lean_object* v___y_162_){
_start:
{
lean_object* v___x_164_; lean_object* v_env_165_; uint8_t v___x_166_; lean_object* v_env_167_; lean_object* v___x_168_; lean_object* v_toCold_169_; lean_object* v_mctx_170_; lean_object* v_lctx_171_; lean_object* v_options_172_; lean_object* v___x_173_; lean_object* v___x_174_; uint8_t v_tag_175_; 
v___x_164_ = lean_st_ref_get(v___y_162_);
v_env_165_ = lean_ctor_get(v___x_164_, 0);
lean_inc_ref(v_env_165_);
lean_dec(v___x_164_);
v___x_166_ = 0;
v_env_167_ = l_Lean_Environment_setRecordingDeps(v_env_165_, v___x_166_);
v___x_168_ = lean_st_ref_get(v___y_160_);
v_toCold_169_ = lean_ctor_get(v___y_161_, 0);
v_mctx_170_ = lean_ctor_get(v___x_168_, 0);
lean_inc_ref(v_mctx_170_);
lean_dec(v___x_168_);
v_lctx_171_ = lean_ctor_get(v___y_159_, 2);
v_options_172_ = lean_ctor_get(v_toCold_169_, 2);
lean_inc_ref(v_options_172_);
lean_inc_ref(v_lctx_171_);
v___x_173_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_173_, 0, v_env_167_);
lean_ctor_set(v___x_173_, 1, v_mctx_170_);
lean_ctor_set(v___x_173_, 2, v_lctx_171_);
lean_ctor_set(v___x_173_, 3, v_options_172_);
v___x_174_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_174_, 0, v___x_173_);
lean_ctor_set(v___x_174_, 1, v_msgData_158_);
v_tag_175_ = 0;
struct lean_results_1 _res = {v___x_174_, v_tag_175_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2___boxed(lean_object* v_msgData_176_, lean_object* v___y_177_, lean_object* v___y_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_){
_start:
{
lean_object* v_res_182_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(v_msgData_176_, v___y_177_, v___y_178_, v___y_179_, v___y_180_);
v_res_182_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_182_, 0, _res.v0);
}
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
lean_dec(v___y_178_);
lean_dec_ref(v___y_177_);
return v_res_182_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(lean_object* v_cls_186_, lean_object* v_msg_187_, lean_object* v___y_188_, lean_object* v___y_189_, lean_object* v___y_190_, lean_object* v___y_191_){
_start:
{
lean_object* v_ref_193_; lean_object* v___y_194_; uint8_t v___y_195_; lean_object* v___x_196_; lean_object* v_traceState_197_; lean_object* v_env_198_; lean_object* v_nextMacroScope_199_; lean_object* v_ngen_200_; lean_object* v_auxDeclNGen_201_; lean_object* v_cache_202_; lean_object* v_recordedDeps_203_; lean_object* v_messages_204_; lean_object* v_infoState_205_; lean_object* v_snapshotTasks_206_; lean_object* v___x_208_; uint8_t v_isShared_209_; uint8_t v_isSharedCheck_234_; 
v_ref_193_ = lean_ctor_get(v___y_190_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(v_msg_187_, v___y_188_, v___y_189_, v___y_190_, v___y_191_);
v___y_194_ = _res.v0;
v___y_195_ = _res.v1;
}
v___x_196_ = lean_st_ref_take(v___y_191_);
v_traceState_197_ = lean_ctor_get(v___x_196_, 4);
v_env_198_ = lean_ctor_get(v___x_196_, 0);
v_nextMacroScope_199_ = lean_ctor_get(v___x_196_, 1);
v_ngen_200_ = lean_ctor_get(v___x_196_, 2);
v_auxDeclNGen_201_ = lean_ctor_get(v___x_196_, 3);
v_cache_202_ = lean_ctor_get(v___x_196_, 5);
v_recordedDeps_203_ = lean_ctor_get(v___x_196_, 6);
v_messages_204_ = lean_ctor_get(v___x_196_, 7);
v_infoState_205_ = lean_ctor_get(v___x_196_, 8);
v_snapshotTasks_206_ = lean_ctor_get(v___x_196_, 9);
v_isSharedCheck_234_ = !lean_is_exclusive(v___x_196_);
if (v_isSharedCheck_234_ == 0)
{
v___x_208_ = v___x_196_;
v_isShared_209_ = v_isSharedCheck_234_;
goto v_resetjp_207_;
}
else
{
lean_inc(v_snapshotTasks_206_);
lean_inc(v_infoState_205_);
lean_inc(v_messages_204_);
lean_inc(v_recordedDeps_203_);
lean_inc(v_cache_202_);
lean_inc(v_traceState_197_);
lean_inc(v_auxDeclNGen_201_);
lean_inc(v_ngen_200_);
lean_inc(v_nextMacroScope_199_);
lean_inc(v_env_198_);
lean_dec(v___x_196_);
v___x_208_ = lean_box(0);
v_isShared_209_ = v_isSharedCheck_234_;
goto v_resetjp_207_;
}
v_resetjp_207_:
{
uint64_t v_tid_210_; lean_object* v_traces_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_233_; 
v_tid_210_ = lean_ctor_get_uint64(v_traceState_197_, sizeof(void*)*1);
v_traces_211_ = lean_ctor_get(v_traceState_197_, 0);
v_isSharedCheck_233_ = !lean_is_exclusive(v_traceState_197_);
if (v_isSharedCheck_233_ == 0)
{
v___x_213_ = v_traceState_197_;
v_isShared_214_ = v_isSharedCheck_233_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_traces_211_);
lean_dec(v_traceState_197_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_233_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
lean_object* v___x_215_; lean_object* v___x_216_; double v___x_217_; uint8_t v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; lean_object* v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_226_; 
v___x_215_ = lean_box(0);
v___x_216_ = lean_box(0);
v___x_217_ = lean_float_of_bits(0ULL);
v___x_218_ = 0;
v___x_219_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0));
v___x_220_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_220_, 0, v_cls_186_);
lean_ctor_set(v___x_220_, 1, v___x_216_);
lean_ctor_set(v___x_220_, 2, v___x_219_);
lean_ctor_set_float(v___x_220_, sizeof(void*)*3, v___x_217_);
lean_ctor_set_float(v___x_220_, sizeof(void*)*3 + 8, v___x_217_);
lean_ctor_set_uint8(v___x_220_, sizeof(void*)*3 + 16, v___x_218_);
v___x_221_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1));
v___x_222_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_222_, 0, v___x_220_);
lean_ctor_set(v___x_222_, 1, v___y_194_);
lean_ctor_set(v___x_222_, 2, v___x_221_);
lean_inc(v_ref_193_);
v___x_223_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_223_, 0, v_ref_193_);
lean_ctor_set(v___x_223_, 1, v___x_222_);
v___x_224_ = l_Lean_PersistentArray_push___redArg(v_traces_211_, v___x_223_);
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 0, v___x_224_);
v___x_226_ = v___x_213_;
goto v_reusejp_225_;
}
else
{
lean_object* v_reuseFailAlloc_232_; 
v_reuseFailAlloc_232_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_232_, 0, v___x_224_);
lean_ctor_set_uint64(v_reuseFailAlloc_232_, sizeof(void*)*1, v_tid_210_);
v___x_226_ = v_reuseFailAlloc_232_;
goto v_reusejp_225_;
}
v_reusejp_225_:
{
lean_object* v___x_228_; 
if (v_isShared_209_ == 0)
{
lean_ctor_set(v___x_208_, 4, v___x_226_);
v___x_228_ = v___x_208_;
goto v_reusejp_227_;
}
else
{
lean_object* v_reuseFailAlloc_231_; 
v_reuseFailAlloc_231_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_231_, 0, v_env_198_);
lean_ctor_set(v_reuseFailAlloc_231_, 1, v_nextMacroScope_199_);
lean_ctor_set(v_reuseFailAlloc_231_, 2, v_ngen_200_);
lean_ctor_set(v_reuseFailAlloc_231_, 3, v_auxDeclNGen_201_);
lean_ctor_set(v_reuseFailAlloc_231_, 4, v___x_226_);
lean_ctor_set(v_reuseFailAlloc_231_, 5, v_cache_202_);
lean_ctor_set(v_reuseFailAlloc_231_, 6, v_recordedDeps_203_);
lean_ctor_set(v_reuseFailAlloc_231_, 7, v_messages_204_);
lean_ctor_set(v_reuseFailAlloc_231_, 8, v_infoState_205_);
lean_ctor_set(v_reuseFailAlloc_231_, 9, v_snapshotTasks_206_);
v___x_228_ = v_reuseFailAlloc_231_;
goto v_reusejp_227_;
}
v_reusejp_227_:
{
lean_object* v___x_229_; uint8_t v_tag_230_; 
v___x_229_ = lean_st_ref_put(v___y_191_, v___x_228_);
v_tag_230_ = 0;
struct lean_results_1 _res = {v___x_215_, v_tag_230_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___boxed(lean_object* v_cls_235_, lean_object* v_msg_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_, lean_object* v___y_240_, lean_object* v___y_241_){
_start:
{
lean_object* v_res_242_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_235_, v_msg_236_, v___y_237_, v___y_238_, v___y_239_, v___y_240_);
v_res_242_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_242_, 0, _res.v0);
}
lean_dec(v___y_240_);
lean_dec_ref(v___y_239_);
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
return v_res_242_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(lean_object* v___x_243_, lean_object* v_xs_244_, lean_object* v_v_245_, lean_object* v_i_246_){
_start:
{
lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_247_ = lean_array_get_size(v_xs_244_);
v___x_248_ = lean_nat_dec_lt(v_i_246_, v___x_247_);
if (v___x_248_ == 0)
{
lean_object* v___x_249_; 
lean_dec(v_i_246_);
lean_dec_ref(v_v_245_);
v___x_249_ = lean_box(0);
return v___x_249_;
}
else
{
lean_object* v___x_250_; uint8_t v___x_251_; 
v___x_250_ = lean_array_fget_borrowed(v_xs_244_, v_i_246_);
lean_inc_ref(v_v_245_);
lean_inc(v___x_250_);
v___x_251_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_243_, v___x_250_, v_v_245_);
if (v___x_251_ == 0)
{
lean_object* v___x_252_; lean_object* v___x_253_; 
v___x_252_ = lean_unsigned_to_nat(1u);
v___x_253_ = lean_nat_add(v_i_246_, v___x_252_);
lean_dec(v_i_246_);
v_i_246_ = v___x_253_;
goto _start;
}
else
{
lean_object* v___x_255_; 
lean_dec_ref(v_v_245_);
v___x_255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_255_, 0, v_i_246_);
return v___x_255_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v___x_256_, lean_object* v_xs_257_, lean_object* v_v_258_, lean_object* v_i_259_){
_start:
{
lean_object* v_res_260_; 
v_res_260_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(v___x_256_, v_xs_257_, v_v_258_, v_i_259_);
lean_dec_ref(v_xs_257_);
lean_dec_ref(v___x_256_);
return v_res_260_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(lean_object* v___x_261_, lean_object* v_xs_262_, lean_object* v_v_263_){
_start:
{
lean_object* v___x_264_; lean_object* v___x_265_; 
v___x_264_ = lean_unsigned_to_nat(0u);
v___x_265_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(v___x_261_, v_xs_262_, v_v_263_, v___x_264_);
return v___x_265_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1___boxed(lean_object* v___x_266_, lean_object* v_xs_267_, lean_object* v_v_268_){
_start:
{
lean_object* v_res_269_; 
v_res_269_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(v___x_266_, v_xs_267_, v_v_268_);
lean_dec_ref(v_xs_267_);
lean_dec_ref(v___x_266_);
return v_res_269_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(lean_object* v___x_270_, lean_object* v_x_271_, size_t v_x_272_, lean_object* v_x_273_){
_start:
{
if (lean_ptr_tag(v_x_271_) == 0)
{
lean_object* v_es_274_; lean_object* v___x_275_; size_t v___x_276_; size_t v___x_277_; lean_object* v_j_278_; lean_object* v_entry_279_; 
v_es_274_ = lean_ctor_get(v_x_271_, 0);
v___x_275_ = lean_box(2);
v___x_276_ = ((size_t)31ULL);
v___x_277_ = lean_usize_land(v_x_272_, v___x_276_);
v_j_278_ = lean_usize_to_nat(v___x_277_);
v_entry_279_ = lean_array_get(v___x_275_, v_es_274_, v_j_278_);
switch(lean_obj_tag(v_entry_279_))
{
case 0:
{
lean_object* v_key_280_; uint8_t v___x_281_; 
v_key_280_ = lean_ctor_get(v_entry_279_, 0);
lean_inc(v_key_280_);
lean_dec_ref_known(v_entry_279_, 2);
v___x_281_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_270_, v_x_273_, v_key_280_);
if (v___x_281_ == 0)
{
lean_dec(v_j_278_);
return v_x_271_;
}
else
{
lean_object* v___x_283_; uint8_t v_isShared_284_; uint8_t v_isSharedCheck_289_; 
lean_inc_ref(v_es_274_);
v_isSharedCheck_289_ = !lean_is_exclusive(v_x_271_);
if (v_isSharedCheck_289_ == 0)
{
lean_object* v_unused_290_; 
v_unused_290_ = lean_ctor_get(v_x_271_, 0);
lean_dec(v_unused_290_);
v___x_283_ = v_x_271_;
v_isShared_284_ = v_isSharedCheck_289_;
goto v_resetjp_282_;
}
else
{
lean_dec(v_x_271_);
v___x_283_ = lean_box(0);
v_isShared_284_ = v_isSharedCheck_289_;
goto v_resetjp_282_;
}
v_resetjp_282_:
{
lean_object* v___x_285_; lean_object* v___x_287_; 
v___x_285_ = lean_array_set(v_es_274_, v_j_278_, v___x_275_);
lean_dec(v_j_278_);
if (v_isShared_284_ == 0)
{
lean_ctor_set(v___x_283_, 0, v___x_285_);
v___x_287_ = v___x_283_;
goto v_reusejp_286_;
}
else
{
lean_object* v_reuseFailAlloc_288_; 
v_reuseFailAlloc_288_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_288_, 0, v___x_285_);
v___x_287_ = v_reuseFailAlloc_288_;
goto v_reusejp_286_;
}
v_reusejp_286_:
{
return v___x_287_;
}
}
}
}
case 1:
{
lean_object* v___x_292_; uint8_t v_isShared_293_; uint8_t v_isSharedCheck_325_; 
lean_inc_ref(v_es_274_);
v_isSharedCheck_325_ = !lean_is_exclusive(v_x_271_);
if (v_isSharedCheck_325_ == 0)
{
lean_object* v_unused_326_; 
v_unused_326_ = lean_ctor_get(v_x_271_, 0);
lean_dec(v_unused_326_);
v___x_292_ = v_x_271_;
v_isShared_293_ = v_isSharedCheck_325_;
goto v_resetjp_291_;
}
else
{
lean_dec(v_x_271_);
v___x_292_ = lean_box(0);
v_isShared_293_ = v_isSharedCheck_325_;
goto v_resetjp_291_;
}
v_resetjp_291_:
{
lean_object* v_node_294_; lean_object* v___x_296_; uint8_t v_isShared_297_; uint8_t v_isSharedCheck_324_; 
v_node_294_ = lean_ctor_get(v_entry_279_, 0);
v_isSharedCheck_324_ = !lean_is_exclusive(v_entry_279_);
if (v_isSharedCheck_324_ == 0)
{
v___x_296_ = v_entry_279_;
v_isShared_297_ = v_isSharedCheck_324_;
goto v_resetjp_295_;
}
else
{
lean_inc(v_node_294_);
lean_dec(v_entry_279_);
v___x_296_ = lean_box(0);
v_isShared_297_ = v_isSharedCheck_324_;
goto v_resetjp_295_;
}
v_resetjp_295_:
{
size_t v___x_298_; lean_object* v_entries_299_; size_t v___x_300_; lean_object* v_newNode_301_; lean_object* v___x_302_; 
v___x_298_ = ((size_t)5ULL);
v_entries_299_ = lean_array_set(v_es_274_, v_j_278_, v___x_275_);
v___x_300_ = lean_usize_shift_right(v_x_272_, v___x_298_);
v_newNode_301_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_270_, v_node_294_, v___x_300_, v_x_273_);
lean_inc_ref(v_newNode_301_);
v___x_302_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_301_);
if (!lean_is_scalar(v___x_302_))
{
lean_object* v_val_310_; lean_object* v_fst_311_; lean_object* v_snd_312_; lean_object* v___x_314_; uint8_t v_isShared_315_; uint8_t v_isSharedCheck_323_; 
lean_dec_ref(v_newNode_301_);
lean_del_object(v___x_296_);
v_val_310_ = lean_ctor_get(v___x_302_, 0);
lean_inc(v_val_310_);
lean_dec_ref_known(v___x_302_, 1);
v_fst_311_ = lean_ctor_get(v_val_310_, 0);
v_snd_312_ = lean_ctor_get(v_val_310_, 1);
v_isSharedCheck_323_ = !lean_is_exclusive(v_val_310_);
if (v_isSharedCheck_323_ == 0)
{
v___x_314_ = v_val_310_;
v_isShared_315_ = v_isSharedCheck_323_;
goto v_resetjp_313_;
}
else
{
lean_inc(v_snd_312_);
lean_inc(v_fst_311_);
lean_dec(v_val_310_);
v___x_314_ = lean_box(0);
v_isShared_315_ = v_isSharedCheck_323_;
goto v_resetjp_313_;
}
v_resetjp_313_:
{
lean_object* v___x_317_; 
if (v_isShared_315_ == 0)
{
v___x_317_ = v___x_314_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_322_; 
v_reuseFailAlloc_322_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_322_, 0, v_fst_311_);
lean_ctor_set(v_reuseFailAlloc_322_, 1, v_snd_312_);
v___x_317_ = v_reuseFailAlloc_322_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
lean_object* v___x_318_; lean_object* v___x_320_; 
v___x_318_ = lean_array_set(v_entries_299_, v_j_278_, v___x_317_);
lean_dec(v_j_278_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v___x_318_);
v___x_320_ = v___x_292_;
goto v_reusejp_319_;
}
else
{
lean_object* v_reuseFailAlloc_321_; 
v_reuseFailAlloc_321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_321_, 0, v___x_318_);
v___x_320_ = v_reuseFailAlloc_321_;
goto v_reusejp_319_;
}
v_reusejp_319_:
{
return v___x_320_;
}
}
}
}
else
{
lean_object* v___x_304_; 
if (v_isShared_297_ == 0)
{
lean_ctor_set(v___x_296_, 0, v_newNode_301_);
v___x_304_ = v___x_296_;
goto v_reusejp_303_;
}
else
{
lean_object* v_reuseFailAlloc_309_; 
v_reuseFailAlloc_309_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_309_, 0, v_newNode_301_);
v___x_304_ = v_reuseFailAlloc_309_;
goto v_reusejp_303_;
}
v_reusejp_303_:
{
lean_object* v___x_305_; lean_object* v___x_307_; 
v___x_305_ = lean_array_set(v_entries_299_, v_j_278_, v___x_304_);
lean_dec(v_j_278_);
if (v_isShared_293_ == 0)
{
lean_ctor_set(v___x_292_, 0, v___x_305_);
v___x_307_ = v___x_292_;
goto v_reusejp_306_;
}
else
{
lean_object* v_reuseFailAlloc_308_; 
v_reuseFailAlloc_308_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_308_, 0, v___x_305_);
v___x_307_ = v_reuseFailAlloc_308_;
goto v_reusejp_306_;
}
v_reusejp_306_:
{
return v___x_307_;
}
}
}
}
}
}
case 2:
{
lean_dec(v_j_278_);
lean_dec_ref(v_x_273_);
return v_x_271_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_327_; lean_object* v_vs_328_; lean_object* v___x_330_; uint8_t v_isShared_331_; uint8_t v_isSharedCheck_342_; 
v_ks_327_ = lean_ctor_get(v_x_271_, 0);
v_vs_328_ = lean_ctor_get(v_x_271_, 1);
v_isSharedCheck_342_ = !lean_is_exclusive(v_x_271_);
if (v_isSharedCheck_342_ == 0)
{
v___x_330_ = v_x_271_;
v_isShared_331_ = v_isSharedCheck_342_;
goto v_resetjp_329_;
}
else
{
lean_inc(v_vs_328_);
lean_inc(v_ks_327_);
lean_dec(v_x_271_);
v___x_330_ = lean_box(0);
v_isShared_331_ = v_isSharedCheck_342_;
goto v_resetjp_329_;
}
v_resetjp_329_:
{
lean_object* v___x_332_; 
v___x_332_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(v___x_270_, v_ks_327_, v_x_273_);
if (!lean_is_scalar(v___x_332_))
{
lean_object* v_val_336_; lean_object* v_keys_x27_337_; lean_object* v_vals_x27_338_; lean_object* v___x_340_; 
v_val_336_ = lean_ctor_get(v___x_332_, 0);
lean_inc_n(v_val_336_, 2);
lean_dec_ref_known(v___x_332_, 1);
v_keys_x27_337_ = l_Array_eraseIdx___redArg(v_ks_327_, v_val_336_);
v_vals_x27_338_ = l_Array_eraseIdx___redArg(v_vs_328_, v_val_336_);
if (v_isShared_331_ == 0)
{
lean_ctor_set(v___x_330_, 1, v_vals_x27_338_);
lean_ctor_set(v___x_330_, 0, v_keys_x27_337_);
v___x_340_ = v___x_330_;
goto v_reusejp_339_;
}
else
{
lean_object* v_reuseFailAlloc_341_; 
v_reuseFailAlloc_341_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_341_, 0, v_keys_x27_337_);
lean_ctor_set(v_reuseFailAlloc_341_, 1, v_vals_x27_338_);
v___x_340_ = v_reuseFailAlloc_341_;
goto v_reusejp_339_;
}
v_reusejp_339_:
{
return v___x_340_;
}
}
else
{
lean_object* v___x_334_; 
if (v_isShared_331_ == 0)
{
v___x_334_ = v___x_330_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_ks_327_);
lean_ctor_set(v_reuseFailAlloc_335_, 1, v_vs_328_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg___boxed(lean_object* v___x_343_, lean_object* v_x_344_, lean_object* v_x_345_, lean_object* v_x_346_){
_start:
{
size_t v_x_20425__boxed_347_; lean_object* v_res_348_; 
v_x_20425__boxed_347_ = lean_unbox_usize(v_x_345_);
lean_dec(v_x_345_);
v_res_348_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_343_, v_x_344_, v_x_20425__boxed_347_, v_x_346_);
lean_dec_ref(v___x_343_);
return v_res_348_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(lean_object* v___x_349_, lean_object* v_x_350_, lean_object* v_x_351_){
_start:
{
uint64_t v___x_352_; size_t v_h_353_; lean_object* v___x_354_; 
v___x_352_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_349_, v_x_351_);
v_h_353_ = lean_uint64_to_usize(v___x_352_);
v___x_354_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_349_, v_x_350_, v_h_353_, v_x_351_);
return v___x_354_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg___boxed(lean_object* v___x_355_, lean_object* v_x_356_, lean_object* v_x_357_){
_start:
{
lean_object* v_res_358_; 
v_res_358_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v___x_355_, v_x_356_, v_x_357_);
lean_dec_ref(v___x_355_);
return v_res_358_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v___x_371_; 
v___x_369_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_370_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_371_ = l_Lean_Name_append(v___x_370_, v___x_369_);
return v___x_371_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8(void){
_start:
{
lean_object* v___x_373_; lean_object* v___x_374_; 
v___x_373_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__7));
v___x_374_ = l_Lean_stringToMessageData(v___x_373_);
return v___x_374_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(lean_object* v_as_x27_375_, lean_object* v_b_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_, lean_object* v___y_383_, lean_object* v___y_384_, lean_object* v___y_385_, lean_object* v___y_386_){
_start:
{
if (!lean_is_scalar(v_as_x27_375_))
{
lean_object* v_head_389_; lean_object* v_tail_390_; lean_object* v___x_391_; lean_object* v___y_393_; uint8_t v___x_439_; 
v_head_389_ = lean_ctor_get(v_as_x27_375_, 0);
v_tail_390_ = lean_ctor_get(v_as_x27_375_, 1);
v___x_391_ = lean_box(0);
v___x_439_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(v_head_389_);
if (v___x_439_ == 0)
{
v_as_x27_375_ = v_tail_390_;
v_b_376_ = v___x_391_;
goto _start;
}
else
{
lean_object* v___y_442_; uint8_t v___y_443_; 
lean_inc(v_head_389_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_head_389_, v___y_377_, v___y_383_, v___y_384_, v___y_385_, v___y_386_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
uint8_t v___x_444_; 
v___x_444_ = lean_unbox(v___y_442_);
lean_dec(v___y_442_);
if (v___x_444_ == 0)
{
v_as_x27_375_ = v_tail_390_;
v_b_376_ = v___x_391_;
goto _start;
}
else
{
lean_object* v_toCold_447_; lean_object* v_options_448_; uint8_t v_hasTrace_449_; 
v_toCold_447_ = lean_ctor_get(v___y_385_, 0);
v_options_448_ = lean_ctor_get(v_toCold_447_, 2);
v_hasTrace_449_ = lean_ctor_get_uint8(v_options_448_, sizeof(void*)*1);
if (v_hasTrace_449_ == 0)
{
v___y_393_ = v___y_377_;
goto v___jp_392_;
}
else
{
lean_object* v_inheritedTraceOptions_450_; lean_object* v___x_451_; lean_object* v___x_452_; uint8_t v___x_453_; 
v_inheritedTraceOptions_450_ = lean_ctor_get(v_toCold_447_, 11);
v___x_451_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_452_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6);
v___x_453_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_450_, v_options_448_, v___x_452_);
if (v___x_453_ == 0)
{
v___y_393_ = v___y_377_;
goto v___jp_392_;
}
else
{
lean_object* v___y_454_; uint8_t v___y_455_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_, v___y_386_);
v___y_454_ = _res.v0;
v___y_455_ = _res.v1;
}
if (v___y_455_ == 0)
{
lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___y_459_; uint8_t v___y_460_; 
lean_dec(v___y_454_);
v___x_456_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8);
lean_inc(v_head_389_);
v___x_457_ = l_Lean_MessageData_ofExpr(v_head_389_);
v___x_458_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_458_, 0, v___x_456_);
lean_ctor_set(v___x_458_, 1, v___x_457_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_451_, v___x_458_, v___y_383_, v___y_384_, v___y_385_, v___y_386_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
lean_dec(v___y_459_);
v___y_393_ = v___y_377_;
goto v___jp_392_;
}
else
{
struct lean_results_1 _res = {v___y_459_, v___y_460_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_454_, v___y_455_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_461_; 
v_tag_461_ = 1;
struct lean_results_1 _res = {v___y_442_, v_tag_461_};
return _res;
}
}
v___jp_392_:
{
lean_object* v___x_394_; lean_object* v_toGoalState_395_; lean_object* v_mvarId_396_; lean_object* v___x_398_; uint8_t v_isShared_399_; uint8_t v_isSharedCheck_438_; 
v___x_394_ = lean_st_ref_take(v___y_393_);
v_toGoalState_395_ = lean_ctor_get(v___x_394_, 0);
v_mvarId_396_ = lean_ctor_get(v___x_394_, 1);
v_isSharedCheck_438_ = !lean_is_exclusive(v___x_394_);
if (v_isSharedCheck_438_ == 0)
{
v___x_398_ = v___x_394_;
v_isShared_399_ = v_isSharedCheck_438_;
goto v_resetjp_397_;
}
else
{
lean_inc(v_mvarId_396_);
lean_inc(v_toGoalState_395_);
lean_dec(v___x_394_);
v___x_398_ = lean_box(0);
v_isShared_399_ = v_isSharedCheck_438_;
goto v_resetjp_397_;
}
v_resetjp_397_:
{
lean_object* v_nextDeclIdx_400_; lean_object* v_enodeMap_401_; lean_object* v_exprs_402_; lean_object* v_parents_403_; lean_object* v_congrTable_404_; lean_object* v_appMap_405_; lean_object* v_indicesFound_406_; lean_object* v_toProcess_407_; lean_object* v_internalizing_408_; uint8_t v_inconsistent_409_; lean_object* v_nextIdx_410_; lean_object* v_newRawFacts_411_; lean_object* v_facts_412_; lean_object* v_extThms_413_; lean_object* v_numExtInstances_414_; lean_object* v_ematch_415_; lean_object* v_inj_416_; lean_object* v_split_417_; lean_object* v_clean_418_; lean_object* v_sstates_419_; lean_object* v_goalStack_420_; uint64_t v_introBase_421_; lean_object* v_numIntros_422_; lean_object* v_relevance_423_; lean_object* v___x_425_; uint8_t v_isShared_426_; uint8_t v_isSharedCheck_437_; 
v_nextDeclIdx_400_ = lean_ctor_get(v_toGoalState_395_, 0);
v_enodeMap_401_ = lean_ctor_get(v_toGoalState_395_, 1);
v_exprs_402_ = lean_ctor_get(v_toGoalState_395_, 2);
v_parents_403_ = lean_ctor_get(v_toGoalState_395_, 3);
v_congrTable_404_ = lean_ctor_get(v_toGoalState_395_, 4);
v_appMap_405_ = lean_ctor_get(v_toGoalState_395_, 5);
v_indicesFound_406_ = lean_ctor_get(v_toGoalState_395_, 6);
v_toProcess_407_ = lean_ctor_get(v_toGoalState_395_, 7);
v_internalizing_408_ = lean_ctor_get(v_toGoalState_395_, 8);
v_inconsistent_409_ = lean_ctor_get_uint8(v_toGoalState_395_, sizeof(void*)*22 + 8);
v_nextIdx_410_ = lean_ctor_get(v_toGoalState_395_, 9);
v_newRawFacts_411_ = lean_ctor_get(v_toGoalState_395_, 10);
v_facts_412_ = lean_ctor_get(v_toGoalState_395_, 11);
v_extThms_413_ = lean_ctor_get(v_toGoalState_395_, 12);
v_numExtInstances_414_ = lean_ctor_get(v_toGoalState_395_, 13);
v_ematch_415_ = lean_ctor_get(v_toGoalState_395_, 14);
v_inj_416_ = lean_ctor_get(v_toGoalState_395_, 15);
v_split_417_ = lean_ctor_get(v_toGoalState_395_, 16);
v_clean_418_ = lean_ctor_get(v_toGoalState_395_, 17);
v_sstates_419_ = lean_ctor_get(v_toGoalState_395_, 18);
v_goalStack_420_ = lean_ctor_get(v_toGoalState_395_, 19);
v_introBase_421_ = lean_ctor_get_uint64(v_toGoalState_395_, sizeof(void*)*22);
v_numIntros_422_ = lean_ctor_get(v_toGoalState_395_, 20);
v_relevance_423_ = lean_ctor_get(v_toGoalState_395_, 21);
v_isSharedCheck_437_ = !lean_is_exclusive(v_toGoalState_395_);
if (v_isSharedCheck_437_ == 0)
{
v___x_425_ = v_toGoalState_395_;
v_isShared_426_ = v_isSharedCheck_437_;
goto v_resetjp_424_;
}
else
{
lean_inc(v_relevance_423_);
lean_inc(v_numIntros_422_);
lean_inc(v_goalStack_420_);
lean_inc(v_sstates_419_);
lean_inc(v_clean_418_);
lean_inc(v_split_417_);
lean_inc(v_inj_416_);
lean_inc(v_ematch_415_);
lean_inc(v_numExtInstances_414_);
lean_inc(v_extThms_413_);
lean_inc(v_facts_412_);
lean_inc(v_newRawFacts_411_);
lean_inc(v_nextIdx_410_);
lean_inc(v_internalizing_408_);
lean_inc(v_toProcess_407_);
lean_inc(v_indicesFound_406_);
lean_inc(v_appMap_405_);
lean_inc(v_congrTable_404_);
lean_inc(v_parents_403_);
lean_inc(v_exprs_402_);
lean_inc(v_enodeMap_401_);
lean_inc(v_nextDeclIdx_400_);
lean_dec(v_toGoalState_395_);
v___x_425_ = lean_box(0);
v_isShared_426_ = v_isSharedCheck_437_;
goto v_resetjp_424_;
}
v_resetjp_424_:
{
lean_object* v___x_427_; lean_object* v___x_429_; 
lean_inc(v_head_389_);
v___x_427_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v_enodeMap_401_, v_congrTable_404_, v_head_389_);
if (v_isShared_426_ == 0)
{
lean_ctor_set(v___x_425_, 4, v___x_427_);
v___x_429_ = v___x_425_;
goto v_reusejp_428_;
}
else
{
lean_object* v_reuseFailAlloc_436_; 
v_reuseFailAlloc_436_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_436_, 0, v_nextDeclIdx_400_);
lean_ctor_set(v_reuseFailAlloc_436_, 1, v_enodeMap_401_);
lean_ctor_set(v_reuseFailAlloc_436_, 2, v_exprs_402_);
lean_ctor_set(v_reuseFailAlloc_436_, 3, v_parents_403_);
lean_ctor_set(v_reuseFailAlloc_436_, 4, v___x_427_);
lean_ctor_set(v_reuseFailAlloc_436_, 5, v_appMap_405_);
lean_ctor_set(v_reuseFailAlloc_436_, 6, v_indicesFound_406_);
lean_ctor_set(v_reuseFailAlloc_436_, 7, v_toProcess_407_);
lean_ctor_set(v_reuseFailAlloc_436_, 8, v_internalizing_408_);
lean_ctor_set(v_reuseFailAlloc_436_, 9, v_nextIdx_410_);
lean_ctor_set(v_reuseFailAlloc_436_, 10, v_newRawFacts_411_);
lean_ctor_set(v_reuseFailAlloc_436_, 11, v_facts_412_);
lean_ctor_set(v_reuseFailAlloc_436_, 12, v_extThms_413_);
lean_ctor_set(v_reuseFailAlloc_436_, 13, v_numExtInstances_414_);
lean_ctor_set(v_reuseFailAlloc_436_, 14, v_ematch_415_);
lean_ctor_set(v_reuseFailAlloc_436_, 15, v_inj_416_);
lean_ctor_set(v_reuseFailAlloc_436_, 16, v_split_417_);
lean_ctor_set(v_reuseFailAlloc_436_, 17, v_clean_418_);
lean_ctor_set(v_reuseFailAlloc_436_, 18, v_sstates_419_);
lean_ctor_set(v_reuseFailAlloc_436_, 19, v_goalStack_420_);
lean_ctor_set(v_reuseFailAlloc_436_, 20, v_numIntros_422_);
lean_ctor_set(v_reuseFailAlloc_436_, 21, v_relevance_423_);
lean_ctor_set_uint8(v_reuseFailAlloc_436_, sizeof(void*)*22 + 8, v_inconsistent_409_);
lean_ctor_set_uint64(v_reuseFailAlloc_436_, sizeof(void*)*22, v_introBase_421_);
v___x_429_ = v_reuseFailAlloc_436_;
goto v_reusejp_428_;
}
v_reusejp_428_:
{
lean_object* v___x_431_; 
if (v_isShared_399_ == 0)
{
lean_ctor_set(v___x_398_, 0, v___x_429_);
v___x_431_ = v___x_398_;
goto v_reusejp_430_;
}
else
{
lean_object* v_reuseFailAlloc_435_; 
v_reuseFailAlloc_435_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_435_, 0, v___x_429_);
lean_ctor_set(v_reuseFailAlloc_435_, 1, v_mvarId_396_);
v___x_431_ = v_reuseFailAlloc_435_;
goto v_reusejp_430_;
}
v_reusejp_430_:
{
lean_object* v___x_432_; 
v___x_432_ = lean_st_ref_put(v___y_393_, v___x_431_);
v_as_x27_375_ = v_tail_390_;
v_b_376_ = v___x_391_;
goto _start;
}
}
}
}
}
}
else
{
uint8_t v_tag_388_; 
v_tag_388_ = 0;
struct lean_results_1 _res = {v_b_376_, v_tag_388_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___boxed(lean_object* v_as_x27_462_, lean_object* v_b_463_, lean_object* v___y_464_, lean_object* v___y_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_){
_start:
{
lean_object* v_res_475_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v_as_x27_462_, v_b_463_, v___y_464_, v___y_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_);
v_res_475_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_475_, 0, _res.v0);
}
lean_dec(v___y_473_);
lean_dec_ref(v___y_472_);
lean_dec(v___y_471_);
lean_dec_ref(v___y_470_);
lean_dec(v___y_469_);
lean_dec_ref(v___y_468_);
lean_dec(v___y_467_);
lean_dec_ref(v___y_466_);
lean_dec(v___y_465_);
lean_dec(v___y_464_);
lean_dec(v_as_x27_462_);
return v_res_475_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(lean_object* v_root_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_, lean_object* v_a_482_, lean_object* v_a_483_, lean_object* v_a_484_, lean_object* v_a_485_, lean_object* v_a_486_){
_start:
{
lean_object* v___y_488_; uint8_t v___y_489_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getParents___redArg(v_root_476_, v_a_477_);
v___y_488_ = _res.v0;
v___y_489_ = _res.v1;
}
if (v___y_489_ == 0)
{
lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___y_492_; uint8_t v___y_493_; 
v___x_490_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_488_);
v___x_491_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v___x_490_, v___x_491_, v_a_477_, v_a_478_, v_a_479_, v_a_480_, v_a_481_, v_a_482_, v_a_483_, v_a_484_, v_a_485_, v_a_486_);
v___y_492_ = _res.v0;
v___y_493_ = _res.v1;
}
lean_dec(v___x_490_);
if (v___y_493_ == 0)
{
uint8_t v_tag_494_; 
lean_dec(v___y_492_);
v_tag_494_ = 0;
struct lean_results_1 _res = {v___y_488_, v_tag_494_};
return _res;
}
else
{
uint8_t v_tag_495_; 
lean_dec(v___y_488_);
v_tag_495_ = 1;
struct lean_results_1 _res = {v___y_492_, v_tag_495_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_488_, v___y_489_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents___boxed(lean_object* v_root_496_, lean_object* v_a_497_, lean_object* v_a_498_, lean_object* v_a_499_, lean_object* v_a_500_, lean_object* v_a_501_, lean_object* v_a_502_, lean_object* v_a_503_, lean_object* v_a_504_, lean_object* v_a_505_, lean_object* v_a_506_, lean_object* v_a_507_){
_start:
{
lean_object* v_res_508_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(v_root_496_, v_a_497_, v_a_498_, v_a_499_, v_a_500_, v_a_501_, v_a_502_, v_a_503_, v_a_504_, v_a_505_, v_a_506_);
v_res_508_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_508_, 0, _res.v0);
}
lean_dec(v_a_506_);
lean_dec_ref(v_a_505_);
lean_dec(v_a_504_);
lean_dec_ref(v_a_503_);
lean_dec(v_a_502_);
lean_dec_ref(v_a_501_);
lean_dec(v_a_500_);
lean_dec_ref(v_a_499_);
lean_dec(v_a_498_);
lean_dec(v_a_497_);
lean_dec_ref(v_root_496_);
return v_res_508_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0(lean_object* v___x_509_, lean_object* v_00_u03b2_510_, lean_object* v_x_511_, lean_object* v_x_512_){
_start:
{
lean_object* v___x_513_; 
v___x_513_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v___x_509_, v_x_511_, v_x_512_);
return v___x_513_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___boxed(lean_object* v___x_514_, lean_object* v_00_u03b2_515_, lean_object* v_x_516_, lean_object* v_x_517_){
_start:
{
lean_object* v_res_518_; 
v_res_518_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0(v___x_514_, v_00_u03b2_515_, v_x_516_, v_x_517_);
lean_dec_ref(v___x_514_);
return v_res_518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1(lean_object* v_cls_519_, lean_object* v_msg_520_, lean_object* v___y_521_, lean_object* v___y_522_, lean_object* v___y_523_, lean_object* v___y_524_, lean_object* v___y_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_519_, v_msg_520_, v___y_527_, v___y_528_, v___y_529_, v___y_530_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___boxed(lean_object* v_cls_534_, lean_object* v_msg_535_, lean_object* v___y_536_, lean_object* v___y_537_, lean_object* v___y_538_, lean_object* v___y_539_, lean_object* v___y_540_, lean_object* v___y_541_, lean_object* v___y_542_, lean_object* v___y_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_){
_start:
{
lean_object* v_res_547_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1(v_cls_534_, v_msg_535_, v___y_536_, v___y_537_, v___y_538_, v___y_539_, v___y_540_, v___y_541_, v___y_542_, v___y_543_, v___y_544_, v___y_545_);
v_res_547_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_547_, 0, _res.v0);
}
lean_dec(v___y_545_);
lean_dec_ref(v___y_544_);
lean_dec(v___y_543_);
lean_dec_ref(v___y_542_);
lean_dec(v___y_541_);
lean_dec_ref(v___y_540_);
lean_dec(v___y_539_);
lean_dec_ref(v___y_538_);
lean_dec(v___y_537_);
lean_dec(v___y_536_);
return v_res_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2(lean_object* v_as_548_, lean_object* v_as_x27_549_, lean_object* v_b_550_, lean_object* v_a_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v_as_x27_549_, v_b_550_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___boxed(lean_object* v_as_565_, lean_object* v_as_x27_566_, lean_object* v_b_567_, lean_object* v_a_568_, lean_object* v___y_569_, lean_object* v___y_570_, lean_object* v___y_571_, lean_object* v___y_572_, lean_object* v___y_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_){
_start:
{
lean_object* v_res_580_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2(v_as_565_, v_as_x27_566_, v_b_567_, v_a_568_, v___y_569_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_);
v_res_580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_580_, 0, _res.v0);
}
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v___y_575_);
lean_dec(v___y_574_);
lean_dec_ref(v___y_573_);
lean_dec(v___y_572_);
lean_dec_ref(v___y_571_);
lean_dec(v___y_570_);
lean_dec(v___y_569_);
lean_dec(v_as_x27_566_);
lean_dec(v_as_565_);
return v_res_580_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0(lean_object* v___x_581_, lean_object* v_00_u03b2_582_, lean_object* v_x_583_, size_t v_x_584_, lean_object* v_x_585_){
_start:
{
lean_object* v___x_586_; 
v___x_586_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_581_, v_x_583_, v_x_584_, v_x_585_);
return v___x_586_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___boxed(lean_object* v___x_587_, lean_object* v_00_u03b2_588_, lean_object* v_x_589_, lean_object* v_x_590_, lean_object* v_x_591_){
_start:
{
size_t v_x_20877__boxed_592_; lean_object* v_res_593_; 
v_x_20877__boxed_592_ = lean_unbox_usize(v_x_590_);
lean_dec(v_x_590_);
v_res_593_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0(v___x_587_, v_00_u03b2_588_, v_x_589_, v_x_20877__boxed_592_, v_x_591_);
lean_dec_ref(v___x_587_);
return v_res_593_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_595_; lean_object* v___x_596_; 
v___x_595_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0));
v___x_596_ = l_Lean_stringToMessageData(v___x_595_);
return v___x_596_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(lean_object* v_as_x27_597_, lean_object* v_b_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_, lean_object* v___y_603_, lean_object* v___y_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_){
_start:
{
if (!lean_is_scalar(v_as_x27_597_))
{
lean_object* v_head_611_; lean_object* v_tail_612_; lean_object* v___x_613_; lean_object* v___y_615_; lean_object* v___y_616_; lean_object* v___y_617_; lean_object* v___y_618_; lean_object* v___y_619_; lean_object* v___y_620_; lean_object* v___y_621_; lean_object* v___y_622_; lean_object* v___y_623_; lean_object* v___y_624_; uint8_t v___x_629_; 
v_head_611_ = lean_ctor_get(v_as_x27_597_, 0);
v_tail_612_ = lean_ctor_get(v_as_x27_597_, 1);
v___x_613_ = lean_box(0);
v___x_629_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(v_head_611_);
if (v___x_629_ == 0)
{
v_as_x27_597_ = v_tail_612_;
v_b_598_ = v___x_613_;
goto _start;
}
else
{
lean_object* v___y_632_; uint8_t v___y_633_; 
lean_inc(v_head_611_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isCongrRoot___redArg(v_head_611_, v___y_599_, v___y_605_, v___y_606_, v___y_607_, v___y_608_);
v___y_632_ = _res.v0;
v___y_633_ = _res.v1;
}
if (v___y_633_ == 0)
{
uint8_t v___x_634_; 
v___x_634_ = lean_unbox(v___y_632_);
lean_dec(v___y_632_);
if (v___x_634_ == 0)
{
v_as_x27_597_ = v_tail_612_;
v_b_598_ = v___x_613_;
goto _start;
}
else
{
lean_object* v_toCold_637_; lean_object* v_options_638_; uint8_t v_hasTrace_639_; 
v_toCold_637_ = lean_ctor_get(v___y_607_, 0);
v_options_638_ = lean_ctor_get(v_toCold_637_, 2);
v_hasTrace_639_ = lean_ctor_get_uint8(v_options_638_, sizeof(void*)*1);
if (v_hasTrace_639_ == 0)
{
v___y_615_ = v___y_599_;
v___y_616_ = v___y_600_;
v___y_617_ = v___y_601_;
v___y_618_ = v___y_602_;
v___y_619_ = v___y_603_;
v___y_620_ = v___y_604_;
v___y_621_ = v___y_605_;
v___y_622_ = v___y_606_;
v___y_623_ = v___y_607_;
v___y_624_ = v___y_608_;
goto v___jp_614_;
}
else
{
lean_object* v_inheritedTraceOptions_640_; lean_object* v___x_641_; lean_object* v___x_642_; uint8_t v___x_643_; 
v_inheritedTraceOptions_640_ = lean_ctor_get(v_toCold_637_, 11);
v___x_641_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_642_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6);
v___x_643_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_640_, v_options_638_, v___x_642_);
if (v___x_643_ == 0)
{
v___y_615_ = v___y_599_;
v___y_616_ = v___y_600_;
v___y_617_ = v___y_601_;
v___y_618_ = v___y_602_;
v___y_619_ = v___y_603_;
v___y_620_ = v___y_604_;
v___y_621_ = v___y_605_;
v___y_622_ = v___y_606_;
v___y_623_ = v___y_607_;
v___y_624_ = v___y_608_;
goto v___jp_614_;
}
else
{
lean_object* v___y_644_; uint8_t v___y_645_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_599_, v___y_600_, v___y_601_, v___y_602_, v___y_603_, v___y_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_);
v___y_644_ = _res.v0;
v___y_645_ = _res.v1;
}
if (v___y_645_ == 0)
{
lean_object* v___x_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v___y_649_; uint8_t v___y_650_; 
lean_dec(v___y_644_);
v___x_646_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1);
lean_inc(v_head_611_);
v___x_647_ = l_Lean_MessageData_ofExpr(v_head_611_);
v___x_648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_648_, 0, v___x_646_);
lean_ctor_set(v___x_648_, 1, v___x_647_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_641_, v___x_648_, v___y_605_, v___y_606_, v___y_607_, v___y_608_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
if (v___y_650_ == 0)
{
lean_dec(v___y_649_);
v___y_615_ = v___y_599_;
v___y_616_ = v___y_600_;
v___y_617_ = v___y_601_;
v___y_618_ = v___y_602_;
v___y_619_ = v___y_603_;
v___y_620_ = v___y_604_;
v___y_621_ = v___y_605_;
v___y_622_ = v___y_606_;
v___y_623_ = v___y_607_;
v___y_624_ = v___y_608_;
goto v___jp_614_;
}
else
{
struct lean_results_1 _res = {v___y_649_, v___y_650_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_644_, v___y_645_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_651_; 
v_tag_651_ = 1;
struct lean_results_1 _res = {v___y_632_, v_tag_651_};
return _res;
}
}
v___jp_614_:
{
lean_object* v___y_625_; uint8_t v___y_626_; 
lean_inc(v_head_611_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addCongrTable(v_head_611_, v___y_615_, v___y_616_, v___y_617_, v___y_618_, v___y_619_, v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_);
v___y_625_ = _res.v0;
v___y_626_ = _res.v1;
}
if (v___y_626_ == 0)
{
lean_dec(v___y_625_);
v_as_x27_597_ = v_tail_612_;
v_b_598_ = v___x_613_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_625_, v___y_626_};
return _res;
}
}
}
else
{
uint8_t v_tag_610_; 
v_tag_610_ = 0;
struct lean_results_1 _res = {v_b_598_, v_tag_610_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___boxed(lean_object* v_as_x27_652_, lean_object* v_b_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_, lean_object* v___y_659_, lean_object* v___y_660_, lean_object* v___y_661_, lean_object* v___y_662_, lean_object* v___y_663_, lean_object* v___y_664_){
_start:
{
lean_object* v_res_665_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v_as_x27_652_, v_b_653_, v___y_654_, v___y_655_, v___y_656_, v___y_657_, v___y_658_, v___y_659_, v___y_660_, v___y_661_, v___y_662_, v___y_663_);
v_res_665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_665_, 0, _res.v0);
}
lean_dec(v___y_663_);
lean_dec_ref(v___y_662_);
lean_dec(v___y_661_);
lean_dec_ref(v___y_660_);
lean_dec(v___y_659_);
lean_dec_ref(v___y_658_);
lean_dec(v___y_657_);
lean_dec_ref(v___y_656_);
lean_dec(v___y_655_);
lean_dec(v___y_654_);
lean_dec(v_as_x27_652_);
return v_res_665_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(lean_object* v_parents_666_, lean_object* v_a_667_, lean_object* v_a_668_, lean_object* v_a_669_, lean_object* v_a_670_, lean_object* v_a_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_){
_start:
{
lean_object* v___x_678_; lean_object* v___x_679_; lean_object* v___y_680_; uint8_t v___y_681_; 
v___x_678_ = l_Lean_Meta_Grind_ParentSet_elems(v_parents_666_);
v___x_679_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v___x_678_, v___x_679_, v_a_667_, v_a_668_, v_a_669_, v_a_670_, v_a_671_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_);
v___y_680_ = _res.v0;
v___y_681_ = _res.v1;
}
lean_dec(v___x_678_);
if (v___y_681_ == 0)
{
uint8_t v_tag_682_; 
lean_dec(v___y_680_);
v_tag_682_ = 0;
struct lean_results_1 _res = {v___x_679_, v_tag_682_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_680_, v___y_681_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents___boxed(lean_object* v_parents_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_){
_start:
{
lean_object* v_res_695_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(v_parents_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_, v_a_688_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_);
v_res_695_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_695_, 0, _res.v0);
}
lean_dec(v_a_693_);
lean_dec_ref(v_a_692_);
lean_dec(v_a_691_);
lean_dec_ref(v_a_690_);
lean_dec(v_a_689_);
lean_dec_ref(v_a_688_);
lean_dec(v_a_687_);
lean_dec_ref(v_a_686_);
lean_dec(v_a_685_);
lean_dec(v_a_684_);
lean_dec_ref(v_parents_683_);
return v_res_695_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0(lean_object* v_as_696_, lean_object* v_as_x27_697_, lean_object* v_b_698_, lean_object* v_a_699_, lean_object* v___y_700_, lean_object* v___y_701_, lean_object* v___y_702_, lean_object* v___y_703_, lean_object* v___y_704_, lean_object* v___y_705_, lean_object* v___y_706_, lean_object* v___y_707_, lean_object* v___y_708_, lean_object* v___y_709_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v_as_x27_697_, v_b_698_, v___y_700_, v___y_701_, v___y_702_, v___y_703_, v___y_704_, v___y_705_, v___y_706_, v___y_707_, v___y_708_, v___y_709_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___boxed(lean_object* v_as_713_, lean_object* v_as_x27_714_, lean_object* v_b_715_, lean_object* v_a_716_, lean_object* v___y_717_, lean_object* v___y_718_, lean_object* v___y_719_, lean_object* v___y_720_, lean_object* v___y_721_, lean_object* v___y_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_){
_start:
{
lean_object* v_res_728_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0(v_as_713_, v_as_x27_714_, v_b_715_, v_a_716_, v___y_717_, v___y_718_, v___y_719_, v___y_720_, v___y_721_, v___y_722_, v___y_723_, v___y_724_, v___y_725_, v___y_726_);
v_res_728_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_728_, 0, _res.v0);
}
lean_dec(v___y_726_);
lean_dec_ref(v___y_725_);
lean_dec(v___y_724_);
lean_dec_ref(v___y_723_);
lean_dec(v___y_722_);
lean_dec_ref(v___y_721_);
lean_dec(v___y_720_);
lean_dec_ref(v___y_719_);
lean_dec(v___y_718_);
lean_dec(v___y_717_);
lean_dec(v_as_x27_714_);
lean_dec(v_as_713_);
return v_res_728_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_729_, lean_object* v_k_730_, uint8_t v_miss_731_, size_t v_i_732_){
_start:
{
size_t v___x_733_; uint8_t v___x_734_; 
v___x_733_ = lean_array_size(v_keys_729_);
v___x_734_ = lean_usize_dec_lt(v_i_732_, v___x_733_);
if (v___x_734_ == 0)
{
return v_miss_731_;
}
else
{
lean_object* v_key_735_; uint8_t v___x_736_; 
v_key_735_ = lean_array_uget_borrowed(v_keys_729_, v_i_732_);
v___x_736_ = l_Lean_instBEqMVarId_beq(v_k_730_, v_key_735_);
if (v___x_736_ == 0)
{
size_t v___x_737_; size_t v___x_738_; 
v___x_737_ = ((size_t)1ULL);
v___x_738_ = lean_usize_add(v_i_732_, v___x_737_);
v_i_732_ = v___x_738_;
goto _start;
}
else
{
return v___x_736_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_740_, lean_object* v_k_741_, lean_object* v_miss_742_, lean_object* v_i_743_){
_start:
{
uint8_t v_miss_boxed_744_; size_t v_i_boxed_745_; uint8_t v_res_746_; lean_object* v_r_747_; 
v_miss_boxed_744_ = lean_unbox(v_miss_742_);
v_i_boxed_745_ = lean_unbox_usize(v_i_743_);
lean_dec(v_i_743_);
v_res_746_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_740_, v_k_741_, v_miss_boxed_744_, v_i_boxed_745_);
lean_dec(v_k_741_);
lean_dec_ref(v_keys_740_);
v_r_747_ = lean_box(v_res_746_);
return v_r_747_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(lean_object* v_x_748_, size_t v_x_749_, lean_object* v_x_750_){
_start:
{
if (lean_ptr_tag(v_x_748_) == 0)
{
lean_object* v_es_751_; lean_object* v___x_752_; size_t v___x_753_; size_t v___x_754_; lean_object* v_j_755_; lean_object* v___x_756_; 
v_es_751_ = lean_ctor_get(v_x_748_, 0);
v___x_752_ = lean_box(2);
v___x_753_ = ((size_t)31ULL);
v___x_754_ = lean_usize_land(v_x_749_, v___x_753_);
v_j_755_ = lean_usize_to_nat(v___x_754_);
v___x_756_ = lean_array_get_borrowed(v___x_752_, v_es_751_, v_j_755_);
lean_dec(v_j_755_);
switch(lean_obj_tag(v___x_756_))
{
case 0:
{
lean_object* v_key_757_; uint8_t v___x_758_; 
v_key_757_ = lean_ctor_get(v___x_756_, 0);
v___x_758_ = l_Lean_instBEqMVarId_beq(v_x_750_, v_key_757_);
return v___x_758_;
}
case 1:
{
lean_object* v_node_759_; size_t v___x_760_; size_t v___x_761_; 
v_node_759_ = lean_ctor_get(v___x_756_, 0);
v___x_760_ = ((size_t)5ULL);
v___x_761_ = lean_usize_shift_right(v_x_749_, v___x_760_);
v_x_748_ = v_node_759_;
v_x_749_ = v___x_761_;
goto _start;
}
case 2:
{
uint8_t v___x_763_; 
v___x_763_ = 0;
return v___x_763_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_764_; uint8_t v___x_765_; size_t v_i_766_; uint8_t v___x_767_; 
v_ks_764_ = lean_ctor_get(v_x_748_, 0);
v___x_765_ = 0;
v_i_766_ = ((size_t)0ULL);
v___x_767_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_ks_764_, v_x_750_, v___x_765_, v_i_766_);
return v___x_767_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_768_, lean_object* v_x_769_, lean_object* v_x_770_){
_start:
{
size_t v_x_8935__boxed_771_; uint8_t v_res_772_; lean_object* v_r_773_; 
v_x_8935__boxed_771_ = lean_unbox_usize(v_x_769_);
lean_dec(v_x_769_);
v_res_772_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_768_, v_x_8935__boxed_771_, v_x_770_);
lean_dec(v_x_770_);
lean_dec_ref(v_x_768_);
v_r_773_ = lean_box(v_res_772_);
return v_r_773_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(lean_object* v_x_774_, lean_object* v_x_775_){
_start:
{
uint64_t v___x_776_; size_t v___x_777_; uint8_t v___x_778_; 
v___x_776_ = l_Lean_instHashableMVarId_hash(v_x_775_);
v___x_777_ = lean_uint64_to_usize(v___x_776_);
v___x_778_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_774_, v___x_777_, v_x_775_);
return v___x_778_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg___boxed(lean_object* v_x_779_, lean_object* v_x_780_){
_start:
{
uint8_t v_res_781_; lean_object* v_r_782_; 
v_res_781_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_x_779_, v_x_780_);
lean_dec(v_x_780_);
lean_dec_ref(v_x_779_);
v_r_782_ = lean_box(v_res_781_);
return v_r_782_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(lean_object* v_mvarId_783_, lean_object* v___y_784_){
_start:
{
lean_object* v___x_786_; lean_object* v_mctx_787_; lean_object* v_eAssignment_788_; uint8_t v___x_789_; uint8_t v_tag_790_; lean_object* v___x_791_; 
v___x_786_ = lean_st_ref_get(v___y_784_);
v_mctx_787_ = lean_ctor_get(v___x_786_, 0);
lean_inc_ref(v_mctx_787_);
lean_dec(v___x_786_);
v_eAssignment_788_ = lean_ctor_get(v_mctx_787_, 8);
lean_inc_ref(v_eAssignment_788_);
lean_dec_ref(v_mctx_787_);
v___x_789_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_eAssignment_788_, v_mvarId_783_);
lean_dec_ref(v_eAssignment_788_);
v_tag_790_ = 0;
v___x_791_ = lean_box(v___x_789_);
struct lean_results_1 _res = {v___x_791_, v_tag_790_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg___boxed(lean_object* v_mvarId_792_, lean_object* v___y_793_, lean_object* v___y_794_){
_start:
{
lean_object* v_res_795_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_792_, v___y_793_);
v_res_795_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_795_, 0, _res.v0);
}
lean_dec(v___y_793_);
lean_dec(v_mvarId_792_);
return v_res_795_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4(void){
_start:
{
lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; 
v___x_804_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__3));
v___x_805_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__2));
v___x_806_ = l_Lean_mkConst(v___x_805_, v___x_804_);
return v___x_806_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8(void){
_start:
{
lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; 
v___x_812_ = lean_box(0);
v___x_813_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__7));
v___x_814_ = l_Lean_mkConst(v___x_813_, v___x_812_);
return v___x_814_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_){
_start:
{
lean_object* v___x_826_; lean_object* v_mvarId_827_; lean_object* v___y_828_; uint8_t v___y_829_; uint8_t v___x_830_; 
v___x_826_ = lean_st_ref_get(v_a_815_);
v_mvarId_827_ = lean_ctor_get(v___x_826_, 1);
lean_inc(v_mvarId_827_);
lean_dec(v___x_826_);
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_827_, v_a_822_);
v___y_828_ = _res.v0;
v___y_829_ = _res.v1;
}
lean_dec(v_mvarId_827_);
v___x_830_ = lean_unbox(v___y_828_);
lean_dec(v___y_828_);
if (v___x_830_ == 0)
{
lean_object* v___y_831_; uint8_t v___y_832_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_819_);
v___y_831_ = _res.v0;
v___y_832_ = _res.v1;
}
if (v___y_832_ == 0)
{
lean_object* v___y_833_; uint8_t v___y_834_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v___y_831_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v___y_833_ = _res.v0;
v___y_834_ = _res.v1;
}
if (v___y_834_ == 0)
{
lean_object* v___y_835_; uint8_t v___y_836_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_819_);
v___y_835_ = _res.v0;
v___y_836_ = _res.v1;
}
if (v___y_836_ == 0)
{
lean_object* v___y_837_; uint8_t v___y_838_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_819_);
v___y_837_ = _res.v0;
v___y_838_ = _res.v1;
}
if (v___y_838_ == 0)
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_839_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4);
v___x_840_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8);
v___x_841_ = l_Lean_mkApp4(v___x_839_, v___y_835_, v___y_837_, v___y_833_, v___x_840_);
return l_Lean_Meta_Grind_closeGoal(v___x_841_, v_a_815_, v_a_816_, v_a_817_, v_a_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
}
else
{
uint8_t v_tag_844_; 
lean_dec(v___y_835_);
lean_dec(v___y_833_);
v_tag_844_ = 1;
struct lean_results_1 _res = {v___y_837_, v_tag_844_};
return _res;
}
}
else
{
uint8_t v_tag_845_; 
lean_dec(v___y_833_);
v_tag_845_ = 1;
struct lean_results_1 _res = {v___y_835_, v_tag_845_};
return _res;
}
}
else
{
uint8_t v_tag_846_; 
v_tag_846_ = 1;
struct lean_results_1 _res = {v___y_833_, v_tag_846_};
return _res;
}
}
else
{
uint8_t v_tag_847_; 
v_tag_847_ = 1;
struct lean_results_1 _res = {v___y_831_, v_tag_847_};
return _res;
}
}
else
{
lean_object* v___x_848_; uint8_t v_tag_849_; 
v___x_848_ = lean_box(0);
v_tag_849_ = 0;
struct lean_results_1 _res = {v___x_848_, v_tag_849_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___boxed(lean_object* v_a_850_, lean_object* v_a_851_, lean_object* v_a_852_, lean_object* v_a_853_, lean_object* v_a_854_, lean_object* v_a_855_, lean_object* v_a_856_, lean_object* v_a_857_, lean_object* v_a_858_, lean_object* v_a_859_, lean_object* v_a_860_){
_start:
{
lean_object* v_res_861_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(v_a_850_, v_a_851_, v_a_852_, v_a_853_, v_a_854_, v_a_855_, v_a_856_, v_a_857_, v_a_858_, v_a_859_);
v_res_861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_861_, 0, _res.v0);
}
lean_dec(v_a_859_);
lean_dec_ref(v_a_858_);
lean_dec(v_a_857_);
lean_dec_ref(v_a_856_);
lean_dec(v_a_855_);
lean_dec_ref(v_a_854_);
lean_dec(v_a_853_);
lean_dec_ref(v_a_852_);
lean_dec(v_a_851_);
lean_dec(v_a_850_);
return v_res_861_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0(lean_object* v_mvarId_862_, lean_object* v___y_863_, lean_object* v___y_864_, lean_object* v___y_865_, lean_object* v___y_866_, lean_object* v___y_867_, lean_object* v___y_868_, lean_object* v___y_869_, lean_object* v___y_870_, lean_object* v___y_871_, lean_object* v___y_872_){
_start:
{
return l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_862_, v___y_870_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___boxed(lean_object* v_mvarId_876_, lean_object* v___y_877_, lean_object* v___y_878_, lean_object* v___y_879_, lean_object* v___y_880_, lean_object* v___y_881_, lean_object* v___y_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_){
_start:
{
lean_object* v_res_888_; 
{
struct lean_results_1 _res = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0(v_mvarId_876_, v___y_877_, v___y_878_, v___y_879_, v___y_880_, v___y_881_, v___y_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_);
v_res_888_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_888_, 0, _res.v0);
}
lean_dec(v___y_886_);
lean_dec_ref(v___y_885_);
lean_dec(v___y_884_);
lean_dec_ref(v___y_883_);
lean_dec(v___y_882_);
lean_dec_ref(v___y_881_);
lean_dec(v___y_880_);
lean_dec_ref(v___y_879_);
lean_dec(v___y_878_);
lean_dec(v___y_877_);
lean_dec(v_mvarId_876_);
return v_res_888_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0(lean_object* v_00_u03b2_889_, lean_object* v_x_890_, lean_object* v_x_891_){
_start:
{
uint8_t v___x_892_; 
v___x_892_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_x_890_, v_x_891_);
return v___x_892_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___boxed(lean_object* v_00_u03b2_893_, lean_object* v_x_894_, lean_object* v_x_895_){
_start:
{
uint8_t v_res_896_; lean_object* v_r_897_; 
v_res_896_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0(v_00_u03b2_893_, v_x_894_, v_x_895_);
lean_dec(v_x_895_);
lean_dec_ref(v_x_894_);
v_r_897_ = lean_box(v_res_896_);
return v_r_897_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_898_, lean_object* v_x_899_, size_t v_x_900_, lean_object* v_x_901_){
_start:
{
uint8_t v___x_902_; 
v___x_902_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_899_, v_x_900_, v_x_901_);
return v___x_902_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_903_, lean_object* v_x_904_, lean_object* v_x_905_, lean_object* v_x_906_){
_start:
{
size_t v_x_9173__boxed_907_; uint8_t v_res_908_; lean_object* v_r_909_; 
v_x_9173__boxed_907_ = lean_unbox_usize(v_x_905_);
lean_dec(v_x_905_);
v_res_908_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1(v_00_u03b2_903_, v_x_904_, v_x_9173__boxed_907_, v_x_906_);
lean_dec(v_x_906_);
lean_dec_ref(v_x_904_);
v_r_909_ = lean_box(v_res_908_);
return v_r_909_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_910_, lean_object* v_keys_911_, lean_object* v_vals_912_, lean_object* v_heq_913_, lean_object* v_k_914_, uint8_t v_miss_915_, size_t v_i_916_){
_start:
{
uint8_t v___x_917_; 
v___x_917_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_911_, v_k_914_, v_miss_915_, v_i_916_);
return v___x_917_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_918_, lean_object* v_keys_919_, lean_object* v_vals_920_, lean_object* v_heq_921_, lean_object* v_k_922_, lean_object* v_miss_923_, lean_object* v_i_924_){
_start:
{
uint8_t v_miss_boxed_925_; size_t v_i_boxed_926_; uint8_t v_res_927_; lean_object* v_r_928_; 
v_miss_boxed_925_ = lean_unbox(v_miss_923_);
v_i_boxed_926_ = lean_unbox_usize(v_i_924_);
lean_dec(v_i_924_);
v_res_927_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_918_, v_keys_919_, v_vals_920_, v_heq_921_, v_k_922_, v_miss_boxed_925_, v_i_boxed_926_);
lean_dec(v_k_922_);
lean_dec_ref(v_vals_920_);
lean_dec_ref(v_keys_919_);
v_r_928_ = lean_box(v_res_927_);
return v_r_928_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2(void){
_start:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; 
v___x_932_ = lean_box(0);
v___x_933_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__1));
v___x_934_ = l_Lean_mkConst(v___x_933_, v___x_932_);
return v___x_934_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(lean_object* v_lhs_935_, lean_object* v_rhs_936_, lean_object* v_a_937_, lean_object* v_a_938_, lean_object* v_a_939_, lean_object* v_a_940_, lean_object* v_a_941_, lean_object* v_a_942_, lean_object* v_a_943_, lean_object* v_a_944_, lean_object* v_a_945_, lean_object* v_a_946_){
_start:
{
lean_object* v___y_948_; uint8_t v___y_949_; 
lean_inc_ref(v_rhs_936_);
lean_inc_ref(v_lhs_935_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_lhs_935_, v_rhs_936_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v___y_948_ = _res.v0;
v___y_949_ = _res.v1;
}
if (v___y_949_ == 0)
{
lean_object* v___x_950_; 
v___x_950_ = lean_grind_mk_eq_proof(v_lhs_935_, v_rhs_936_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
if (lean_ptr_tag(v___x_950_) == 0)
{
lean_object* v_a_951_; lean_object* v___y_952_; uint8_t v___y_953_; 
v_a_951_ = lean_ctor_get(v___x_950_, 0);
lean_inc(v_a_951_);
lean_dec_ref_known(v___x_950_, 1);
lean_inc(v___y_948_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecide(v___y_948_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
v___y_952_ = _res.v0;
v___y_953_ = _res.v1;
}
if (v___y_953_ == 0)
{
lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___y_958_; uint8_t v___y_959_; 
v___x_954_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2);
v___x_955_ = l_Lean_Expr_appArg_x21(v___y_952_);
lean_dec(v___y_952_);
v___x_956_ = l_Lean_eagerReflBoolFalse;
lean_inc(v___y_948_);
v___x_957_ = l_Lean_mkApp3(v___x_954_, v___y_948_, v___x_955_, v___x_956_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_941_);
v___y_958_ = _res.v0;
v___y_959_ = _res.v1;
}
if (v___y_959_ == 0)
{
lean_object* v___x_960_; lean_object* v___x_961_; 
v___x_960_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4);
v___x_961_ = l_Lean_mkApp4(v___x_960_, v___y_948_, v___y_958_, v___x_957_, v_a_951_);
return l_Lean_Meta_Grind_closeGoal(v___x_961_, v_a_937_, v_a_938_, v_a_939_, v_a_940_, v_a_941_, v_a_942_, v_a_943_, v_a_944_, v_a_945_, v_a_946_);
}
else
{
uint8_t v_tag_964_; 
lean_dec_ref(v___x_957_);
lean_dec(v_a_951_);
lean_dec(v___y_948_);
v_tag_964_ = 1;
struct lean_results_1 _res = {v___y_958_, v_tag_964_};
return _res;
}
}
else
{
uint8_t v_tag_965_; 
lean_dec(v_a_951_);
lean_dec(v___y_948_);
v_tag_965_ = 1;
struct lean_results_1 _res = {v___y_952_, v_tag_965_};
return _res;
}
}
else
{
lean_object* v_a_966_; uint8_t v_tag_967_; 
lean_dec(v___y_948_);
v_a_966_ = lean_ctor_get(v___x_950_, 0);
lean_inc(v_a_966_);
lean_dec_ref_known(v___x_950_, 1);
v_tag_967_ = 1;
struct lean_results_1 _res = {v_a_966_, v_tag_967_};
return _res;
}
}
else
{
uint8_t v_tag_968_; 
lean_dec_ref(v_rhs_936_);
lean_dec_ref(v_lhs_935_);
v_tag_968_ = 1;
struct lean_results_1 _res = {v___y_948_, v_tag_968_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___boxed(lean_object* v_lhs_969_, lean_object* v_rhs_970_, lean_object* v_a_971_, lean_object* v_a_972_, lean_object* v_a_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_){
_start:
{
lean_object* v_res_982_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(v_lhs_969_, v_rhs_970_, v_a_971_, v_a_972_, v_a_973_, v_a_974_, v_a_975_, v_a_976_, v_a_977_, v_a_978_, v_a_979_, v_a_980_);
v_res_982_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_982_, 0, _res.v0);
}
lean_dec(v_a_980_);
lean_dec_ref(v_a_979_);
lean_dec(v_a_978_);
lean_dec_ref(v_a_977_);
lean_dec(v_a_976_);
lean_dec_ref(v_a_975_);
lean_dec(v_a_974_);
lean_dec_ref(v_a_973_);
lean_dec(v_a_972_);
lean_dec(v_a_971_);
return v_res_982_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(lean_object* v___x_983_, lean_object* v_as_x27_984_, lean_object* v_b_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_){
_start:
{
if (!lean_is_scalar(v_as_x27_984_))
{
lean_object* v_head_998_; lean_object* v_tail_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; lean_object* v___y_1002_; uint8_t v___y_1003_; 
v_head_998_ = lean_ctor_get(v_as_x27_984_, 0);
v_tail_999_ = lean_ctor_get(v_as_x27_984_, 1);
v___x_1000_ = lean_box(0);
v___x_1001_ = lean_st_ref_get(v___y_986_);
lean_inc(v_head_998_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_1001_, v_head_998_, v___y_992_, v___y_993_, v___y_994_, v___y_995_);
v___y_1002_ = _res.v0;
v___y_1003_ = _res.v1;
}
lean_dec(v___x_1001_);
if (v___y_1003_ == 0)
{
lean_object* v_self_1004_; lean_object* v_next_1005_; lean_object* v_root_1006_; lean_object* v_congr_1007_; lean_object* v_target_x3f_1008_; lean_object* v_proof_x3f_1009_; uint8_t v_flipped_1010_; lean_object* v_size_1011_; uint8_t v_interpreted_1012_; uint8_t v_ctor_1013_; uint8_t v_hasLambdas_1014_; uint8_t v_heqProofs_1015_; lean_object* v_idx_1016_; lean_object* v_generation_1017_; lean_object* v_mt_1018_; lean_object* v_sTerms_1019_; uint8_t v_funCC_1020_; lean_object* v_ematchDiagSource_1021_; lean_object* v___x_1023_; uint8_t v_isShared_1024_; uint8_t v_isSharedCheck_1037_; 
v_self_1004_ = lean_ctor_get(v___y_1002_, 0);
v_next_1005_ = lean_ctor_get(v___y_1002_, 1);
v_root_1006_ = lean_ctor_get(v___y_1002_, 2);
v_congr_1007_ = lean_ctor_get(v___y_1002_, 3);
v_target_x3f_1008_ = lean_ctor_get(v___y_1002_, 4);
v_proof_x3f_1009_ = lean_ctor_get(v___y_1002_, 5);
v_flipped_1010_ = lean_ctor_get_uint8(v___y_1002_, sizeof(void*)*12);
v_size_1011_ = lean_ctor_get(v___y_1002_, 6);
v_interpreted_1012_ = lean_ctor_get_uint8(v___y_1002_, sizeof(void*)*12 + 1);
v_ctor_1013_ = lean_ctor_get_uint8(v___y_1002_, sizeof(void*)*12 + 2);
v_hasLambdas_1014_ = lean_ctor_get_uint8(v___y_1002_, sizeof(void*)*12 + 3);
v_heqProofs_1015_ = lean_ctor_get_uint8(v___y_1002_, sizeof(void*)*12 + 4);
v_idx_1016_ = lean_ctor_get(v___y_1002_, 7);
v_generation_1017_ = lean_ctor_get(v___y_1002_, 8);
v_mt_1018_ = lean_ctor_get(v___y_1002_, 9);
v_sTerms_1019_ = lean_ctor_get(v___y_1002_, 10);
v_funCC_1020_ = lean_ctor_get_uint8(v___y_1002_, sizeof(void*)*12 + 5);
v_ematchDiagSource_1021_ = lean_ctor_get(v___y_1002_, 11);
v_isSharedCheck_1037_ = !lean_is_exclusive(v___y_1002_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_1023_ = v___y_1002_;
v_isShared_1024_ = v_isSharedCheck_1037_;
goto v_resetjp_1022_;
}
else
{
lean_inc(v_ematchDiagSource_1021_);
lean_inc(v_sTerms_1019_);
lean_inc(v_mt_1018_);
lean_inc(v_generation_1017_);
lean_inc(v_idx_1016_);
lean_inc(v_size_1011_);
lean_inc(v_proof_x3f_1009_);
lean_inc(v_target_x3f_1008_);
lean_inc(v_congr_1007_);
lean_inc(v_root_1006_);
lean_inc(v_next_1005_);
lean_inc(v_self_1004_);
lean_dec(v___y_1002_);
v___x_1023_ = lean_box(0);
v_isShared_1024_ = v_isSharedCheck_1037_;
goto v_resetjp_1022_;
}
v_resetjp_1022_:
{
uint8_t v___x_1025_; 
v___x_1025_ = lean_nat_dec_lt(v_mt_1018_, v___x_983_);
lean_dec(v_mt_1018_);
if (v___x_1025_ == 0)
{
lean_del_object(v___x_1023_);
lean_dec(v_ematchDiagSource_1021_);
lean_dec(v_sTerms_1019_);
lean_dec(v_generation_1017_);
lean_dec(v_idx_1016_);
lean_dec(v_size_1011_);
lean_dec(v_proof_x3f_1009_);
lean_dec(v_target_x3f_1008_);
lean_dec_ref(v_congr_1007_);
lean_dec_ref(v_root_1006_);
lean_dec_ref(v_next_1005_);
lean_dec_ref(v_self_1004_);
v_as_x27_984_ = v_tail_999_;
v_b_985_ = v___x_1000_;
goto _start;
}
else
{
lean_object* v___x_1029_; 
lean_inc(v___x_983_);
if (v_isShared_1024_ == 0)
{
lean_ctor_set(v___x_1023_, 9, v___x_983_);
v___x_1029_ = v___x_1023_;
goto v_reusejp_1028_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_self_1004_);
lean_ctor_set(v_reuseFailAlloc_1036_, 1, v_next_1005_);
lean_ctor_set(v_reuseFailAlloc_1036_, 2, v_root_1006_);
lean_ctor_set(v_reuseFailAlloc_1036_, 3, v_congr_1007_);
lean_ctor_set(v_reuseFailAlloc_1036_, 4, v_target_x3f_1008_);
lean_ctor_set(v_reuseFailAlloc_1036_, 5, v_proof_x3f_1009_);
lean_ctor_set(v_reuseFailAlloc_1036_, 6, v_size_1011_);
lean_ctor_set(v_reuseFailAlloc_1036_, 7, v_idx_1016_);
lean_ctor_set(v_reuseFailAlloc_1036_, 8, v_generation_1017_);
lean_ctor_set(v_reuseFailAlloc_1036_, 9, v___x_983_);
lean_ctor_set(v_reuseFailAlloc_1036_, 10, v_sTerms_1019_);
lean_ctor_set(v_reuseFailAlloc_1036_, 11, v_ematchDiagSource_1021_);
lean_ctor_set_uint8(v_reuseFailAlloc_1036_, sizeof(void*)*12, v_flipped_1010_);
lean_ctor_set_uint8(v_reuseFailAlloc_1036_, sizeof(void*)*12 + 1, v_interpreted_1012_);
lean_ctor_set_uint8(v_reuseFailAlloc_1036_, sizeof(void*)*12 + 2, v_ctor_1013_);
lean_ctor_set_uint8(v_reuseFailAlloc_1036_, sizeof(void*)*12 + 3, v_hasLambdas_1014_);
lean_ctor_set_uint8(v_reuseFailAlloc_1036_, sizeof(void*)*12 + 4, v_heqProofs_1015_);
lean_ctor_set_uint8(v_reuseFailAlloc_1036_, sizeof(void*)*12 + 5, v_funCC_1020_);
v___x_1029_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1028_;
}
v_reusejp_1028_:
{
lean_object* v___y_1030_; uint8_t v___y_1031_; 
lean_inc(v_head_998_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_setENode___redArg(v_head_998_, v___x_1029_, v___y_986_);
v___y_1030_ = _res.v0;
v___y_1031_ = _res.v1;
}
if (v___y_1031_ == 0)
{
lean_object* v___y_1032_; uint8_t v___y_1033_; 
lean_dec(v___y_1030_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v_head_998_, v___y_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_, v___y_991_, v___y_992_, v___y_993_, v___y_994_, v___y_995_);
v___y_1032_ = _res.v0;
v___y_1033_ = _res.v1;
}
if (v___y_1033_ == 0)
{
lean_dec(v___y_1032_);
v_as_x27_984_ = v_tail_999_;
v_b_985_ = v___x_1000_;
goto _start;
}
else
{
lean_dec(v___x_983_);
struct lean_results_1 _res = {v___y_1032_, v___y_1033_};
return _res;
}
}
else
{
lean_dec(v___x_983_);
struct lean_results_1 _res = {v___y_1030_, v___y_1031_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1038_; 
lean_dec(v___x_983_);
v_tag_1038_ = 1;
struct lean_results_1 _res = {v___y_1002_, v_tag_1038_};
return _res;
}
}
else
{
uint8_t v_tag_997_; 
lean_dec(v___x_983_);
v_tag_997_ = 0;
struct lean_results_1 _res = {v_b_985_, v_tag_997_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(lean_object* v_root_1039_, lean_object* v_a_1040_, lean_object* v_a_1041_, lean_object* v_a_1042_, lean_object* v_a_1043_, lean_object* v_a_1044_, lean_object* v_a_1045_, lean_object* v_a_1046_, lean_object* v_a_1047_, lean_object* v_a_1048_, lean_object* v_a_1049_){
_start:
{
lean_object* v___x_1051_; lean_object* v_toGoalState_1052_; lean_object* v_ematch_1053_; lean_object* v_gmt_1054_; lean_object* v___y_1055_; uint8_t v___y_1056_; 
v___x_1051_ = lean_st_ref_get(v_a_1040_);
v_toGoalState_1052_ = lean_ctor_get(v___x_1051_, 0);
lean_inc_ref(v_toGoalState_1052_);
lean_dec(v___x_1051_);
v_ematch_1053_ = lean_ctor_get(v_toGoalState_1052_, 14);
lean_inc_ref(v_ematch_1053_);
lean_dec_ref(v_toGoalState_1052_);
v_gmt_1054_ = lean_ctor_get(v_ematch_1053_, 1);
lean_inc(v_gmt_1054_);
lean_dec_ref(v_ematch_1053_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getParents___redArg(v_root_1039_, v_a_1040_);
v___y_1055_ = _res.v0;
v___y_1056_ = _res.v1;
}
if (v___y_1056_ == 0)
{
lean_object* v___x_1057_; lean_object* v___x_1058_; lean_object* v___y_1059_; uint8_t v___y_1060_; 
v___x_1057_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_1055_);
lean_dec(v___y_1055_);
v___x_1058_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v_gmt_1054_, v___x_1057_, v___x_1058_, v_a_1040_, v_a_1041_, v_a_1042_, v_a_1043_, v_a_1044_, v_a_1045_, v_a_1046_, v_a_1047_, v_a_1048_, v_a_1049_);
v___y_1059_ = _res.v0;
v___y_1060_ = _res.v1;
}
lean_dec(v___x_1057_);
if (v___y_1060_ == 0)
{
uint8_t v_tag_1061_; 
lean_dec(v___y_1059_);
v_tag_1061_ = 0;
struct lean_results_1 _res = {v___x_1058_, v_tag_1061_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1059_, v___y_1060_};
return _res;
}
}
else
{
uint8_t v_tag_1062_; 
lean_dec(v_gmt_1054_);
v_tag_1062_ = 1;
struct lean_results_1 _res = {v___y_1055_, v_tag_1062_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT___boxed(lean_object* v_root_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_, lean_object* v_a_1067_, lean_object* v_a_1068_, lean_object* v_a_1069_, lean_object* v_a_1070_, lean_object* v_a_1071_, lean_object* v_a_1072_, lean_object* v_a_1073_, lean_object* v_a_1074_){
_start:
{
lean_object* v_res_1075_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v_root_1063_, v_a_1064_, v_a_1065_, v_a_1066_, v_a_1067_, v_a_1068_, v_a_1069_, v_a_1070_, v_a_1071_, v_a_1072_, v_a_1073_);
v_res_1075_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1075_, 0, _res.v0);
}
lean_dec(v_a_1073_);
lean_dec_ref(v_a_1072_);
lean_dec(v_a_1071_);
lean_dec_ref(v_a_1070_);
lean_dec(v_a_1069_);
lean_dec_ref(v_a_1068_);
lean_dec(v_a_1067_);
lean_dec_ref(v_a_1066_);
lean_dec(v_a_1065_);
lean_dec(v_a_1064_);
lean_dec_ref(v_root_1063_);
return v_res_1075_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg___boxed(lean_object* v___x_1076_, lean_object* v_as_x27_1077_, lean_object* v_b_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_, lean_object* v___y_1082_, lean_object* v___y_1083_, lean_object* v___y_1084_, lean_object* v___y_1085_, lean_object* v___y_1086_, lean_object* v___y_1087_, lean_object* v___y_1088_, lean_object* v___y_1089_){
_start:
{
lean_object* v_res_1090_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v___x_1076_, v_as_x27_1077_, v_b_1078_, v___y_1079_, v___y_1080_, v___y_1081_, v___y_1082_, v___y_1083_, v___y_1084_, v___y_1085_, v___y_1086_, v___y_1087_, v___y_1088_);
v_res_1090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1090_, 0, _res.v0);
}
lean_dec(v___y_1088_);
lean_dec_ref(v___y_1087_);
lean_dec(v___y_1086_);
lean_dec_ref(v___y_1085_);
lean_dec(v___y_1084_);
lean_dec_ref(v___y_1083_);
lean_dec(v___y_1082_);
lean_dec_ref(v___y_1081_);
lean_dec(v___y_1080_);
lean_dec(v___y_1079_);
lean_dec(v_as_x27_1077_);
return v_res_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0(lean_object* v___x_1091_, lean_object* v_as_1092_, lean_object* v_as_x27_1093_, lean_object* v_b_1094_, lean_object* v_a_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_, lean_object* v___y_1102_, lean_object* v___y_1103_, lean_object* v___y_1104_, lean_object* v___y_1105_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v___x_1091_, v_as_x27_1093_, v_b_1094_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_, v___y_1102_, v___y_1103_, v___y_1104_, v___y_1105_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___boxed(lean_object* v___x_1109_, lean_object* v_as_1110_, lean_object* v_as_x27_1111_, lean_object* v_b_1112_, lean_object* v_a_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_){
_start:
{
lean_object* v_res_1125_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0(v___x_1109_, v_as_1110_, v_as_x27_1111_, v_b_1112_, v_a_1113_, v___y_1114_, v___y_1115_, v___y_1116_, v___y_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_, v___y_1122_, v___y_1123_);
v_res_1125_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1125_, 0, _res.v0);
}
lean_dec(v___y_1123_);
lean_dec_ref(v___y_1122_);
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
lean_dec(v___y_1117_);
lean_dec_ref(v___y_1116_);
lean_dec(v___y_1115_);
lean_dec(v___y_1114_);
lean_dec(v_as_x27_1111_);
lean_dec(v_as_1110_);
return v_res_1125_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(lean_object* v_a_1126_, lean_object* v_a_1127_){
_start:
{
if (!lean_is_scalar(v_a_1126_))
{
lean_object* v_head_1129_; lean_object* v_tail_1130_; lean_object* v___x_1132_; uint8_t v_isShared_1133_; uint8_t v_isSharedCheck_1139_; 
v_head_1129_ = lean_ctor_get(v_a_1126_, 0);
v_tail_1130_ = lean_ctor_get(v_a_1126_, 1);
v_isSharedCheck_1139_ = !lean_is_exclusive(v_a_1126_);
if (v_isSharedCheck_1139_ == 0)
{
v___x_1132_ = v_a_1126_;
v_isShared_1133_ = v_isSharedCheck_1139_;
goto v_resetjp_1131_;
}
else
{
lean_inc(v_tail_1130_);
lean_inc(v_head_1129_);
lean_dec(v_a_1126_);
v___x_1132_ = lean_box(0);
v_isShared_1133_ = v_isSharedCheck_1139_;
goto v_resetjp_1131_;
}
v_resetjp_1131_:
{
lean_object* v___x_1134_; lean_object* v___x_1136_; 
v___x_1134_ = l_Lean_MessageData_ofExpr(v_head_1129_);
if (v_isShared_1133_ == 0)
{
lean_ctor_set(v___x_1132_, 1, v_a_1127_);
lean_ctor_set(v___x_1132_, 0, v___x_1134_);
v___x_1136_ = v___x_1132_;
goto v_reusejp_1135_;
}
else
{
lean_object* v_reuseFailAlloc_1138_; 
v_reuseFailAlloc_1138_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1138_, 0, v___x_1134_);
lean_ctor_set(v_reuseFailAlloc_1138_, 1, v_a_1127_);
v___x_1136_ = v_reuseFailAlloc_1138_;
goto v_reusejp_1135_;
}
v_reusejp_1135_:
{
v_a_1126_ = v_tail_1130_;
v_a_1127_ = v___x_1136_;
goto _start;
}
}
}
else
{
lean_object* v___x_1128_; 
v___x_1128_ = l_List_reverse___redArg(v_a_1127_);
return v___x_1128_;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(lean_object* v_snd_1140_, lean_object* v_a_1141_, lean_object* v_fst_1142_, lean_object* v_a_1143_, lean_object* v_lams_1144_, lean_object* v_____r_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_, lean_object* v___y_1152_, lean_object* v___y_1153_, lean_object* v___y_1154_, lean_object* v___y_1155_){
_start:
{
lean_object* v___y_1181_; uint8_t v___y_1182_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_snd_1140_, v_a_1143_, v___y_1146_);
v___y_1181_ = _res.v0;
v___y_1182_ = _res.v1;
}
if (v___y_1182_ == 0)
{
uint8_t v___x_1183_; 
v___x_1183_ = lean_unbox(v___y_1181_);
lean_dec(v___y_1181_);
if (v___x_1183_ == 0)
{
goto v___jp_1157_;
}
else
{
lean_object* v___x_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
lean_inc(v_fst_1142_);
v___x_1184_ = l_Array_reverse___redArg(v_fst_1142_);
lean_inc(v_snd_1140_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBetaEqs(v_lams_1144_, v_snd_1140_, v___x_1184_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
lean_dec(v___y_1185_);
goto v___jp_1157_;
}
else
{
uint8_t v_tag_1187_; 
lean_dec(v_fst_1142_);
lean_dec(v_snd_1140_);
v_tag_1187_ = 1;
struct lean_results_1 _res = {v___y_1185_, v_tag_1187_};
return _res;
}
}
}
else
{
uint8_t v_tag_1188_; 
lean_dec(v_fst_1142_);
lean_dec(v_snd_1140_);
v_tag_1188_ = 1;
struct lean_results_1 _res = {v___y_1181_, v_tag_1188_};
return _res;
}
v___jp_1157_:
{
if (lean_obj_tag(v_snd_1140_) == 5)
{
lean_object* v_fn_1158_; lean_object* v_arg_1159_; lean_object* v___y_1160_; uint8_t v___y_1161_; 
v_fn_1158_ = lean_ctor_get(v_snd_1140_, 0);
lean_inc_ref(v_fn_1158_);
v_arg_1159_ = lean_ctor_get(v_snd_1140_, 1);
lean_inc_ref(v_arg_1159_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_a_1141_, v___y_1146_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
if (v___y_1161_ == 0)
{
lean_object* v___x_1162_; lean_object* v___x_1163_; 
v___x_1162_ = lean_box(0);
v___x_1163_ = lean_grind_internalize(v_snd_1140_, v___y_1160_, v___x_1162_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_, v___y_1151_, v___y_1152_, v___y_1153_, v___y_1154_, v___y_1155_);
if (lean_ptr_tag(v___x_1163_) == 0)
{
lean_object* v___x_1165_; uint8_t v_isShared_1166_; uint8_t v_isSharedCheck_1173_; 
v_isSharedCheck_1173_ = !lean_is_exclusive(v___x_1163_);
if (v_isSharedCheck_1173_ == 0)
{
lean_object* v_unused_1174_; 
v_unused_1174_ = lean_ctor_get(v___x_1163_, 0);
lean_dec(v_unused_1174_);
v___x_1165_ = v___x_1163_;
v_isShared_1166_ = v_isSharedCheck_1173_;
goto v_resetjp_1164_;
}
else
{
lean_dec(v___x_1163_);
v___x_1165_ = lean_box(0);
v_isShared_1166_ = v_isSharedCheck_1173_;
goto v_resetjp_1164_;
}
v_resetjp_1164_:
{
lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1170_; 
v___x_1167_ = lean_array_push(v_fst_1142_, v_arg_1159_);
v___x_1168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1168_, 0, v___x_1167_);
lean_ctor_set(v___x_1168_, 1, v_fn_1158_);
if (v_isShared_1166_ == 0)
{
lean_ctor_set_tag(v___x_1165_, 1);
lean_ctor_set(v___x_1165_, 0, v___x_1168_);
v___x_1170_ = v___x_1165_;
goto v_reusejp_1169_;
}
else
{
lean_object* v_reuseFailAlloc_1172_; 
v_reuseFailAlloc_1172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1172_, 0, v___x_1168_);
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
}
else
{
lean_object* v_a_1175_; uint8_t v_tag_1176_; 
lean_dec_ref(v_arg_1159_);
lean_dec_ref(v_fn_1158_);
lean_dec(v_fst_1142_);
v_a_1175_ = lean_ctor_get(v___x_1163_, 0);
lean_inc(v_a_1175_);
lean_dec_ref_known(v___x_1163_, 1);
v_tag_1176_ = 1;
struct lean_results_1 _res = {v_a_1175_, v_tag_1176_};
return _res;
}
}
else
{
uint8_t v_tag_1177_; 
lean_dec_ref(v_arg_1159_);
lean_dec_ref_known(v_snd_1140_, 2);
lean_dec_ref(v_fn_1158_);
lean_dec(v_fst_1142_);
v_tag_1177_ = 1;
struct lean_results_1 _res = {v___y_1160_, v_tag_1177_};
return _res;
}
}
else
{
lean_object* v___x_1178_; lean_object* v___x_1179_; uint8_t v_tag_1180_; 
v___x_1178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1178_, 0, v_fst_1142_);
lean_ctor_set(v___x_1178_, 1, v_snd_1140_);
v___x_1179_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1179_, 0, v___x_1178_);
v_tag_1180_ = 0;
struct lean_results_1 _res = {v___x_1179_, v_tag_1180_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_snd_1189_ = _args[0];
lean_object* v_a_1190_ = _args[1];
lean_object* v_fst_1191_ = _args[2];
lean_object* v_a_1192_ = _args[3];
lean_object* v_lams_1193_ = _args[4];
lean_object* v_____r_1194_ = _args[5];
lean_object* v___y_1195_ = _args[6];
lean_object* v___y_1196_ = _args[7];
lean_object* v___y_1197_ = _args[8];
lean_object* v___y_1198_ = _args[9];
lean_object* v___y_1199_ = _args[10];
lean_object* v___y_1200_ = _args[11];
lean_object* v___y_1201_ = _args[12];
lean_object* v___y_1202_ = _args[13];
lean_object* v___y_1203_ = _args[14];
lean_object* v___y_1204_ = _args[15];
lean_object* v___y_1205_ = _args[16];
_start:
{
lean_object* v_res_1206_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1189_, v_a_1190_, v_fst_1191_, v_a_1192_, v_lams_1193_, v_____r_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
v_res_1206_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1206_, 0, _res.v0);
}
lean_dec(v___y_1204_);
lean_dec_ref(v___y_1203_);
lean_dec(v___y_1202_);
lean_dec_ref(v___y_1201_);
lean_dec(v___y_1200_);
lean_dec_ref(v___y_1199_);
lean_dec(v___y_1198_);
lean_dec_ref(v___y_1197_);
lean_dec(v___y_1196_);
lean_dec(v___y_1195_);
lean_dec_ref(v_lams_1193_);
lean_dec_ref(v_a_1192_);
lean_dec_ref(v_a_1190_);
return v_res_1206_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1212_; lean_object* v___x_1213_; lean_object* v___x_1214_; 
v___x_1212_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1213_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_1214_ = l_Lean_Name_append(v___x_1213_, v___x_1212_);
return v___x_1214_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1216_; lean_object* v___x_1217_; 
v___x_1216_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__3));
v___x_1217_ = l_Lean_stringToMessageData(v___x_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(lean_object* v_a_1218_, lean_object* v_a_1219_, lean_object* v_lams_1220_, lean_object* v_a_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_){
_start:
{
lean_object* v___y_1234_; lean_object* v_toCold_1243_; lean_object* v_options_1244_; lean_object* v_fst_1245_; lean_object* v_snd_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1270_; 
v_toCold_1243_ = lean_ctor_get(v___y_1230_, 0);
v_options_1244_ = lean_ctor_get(v_toCold_1243_, 2);
v_fst_1245_ = lean_ctor_get(v_a_1221_, 0);
v_snd_1246_ = lean_ctor_get(v_a_1221_, 1);
v_isSharedCheck_1270_ = !lean_is_exclusive(v_a_1221_);
if (v_isSharedCheck_1270_ == 0)
{
v___x_1248_ = v_a_1221_;
v_isShared_1249_ = v_isSharedCheck_1270_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_snd_1246_);
lean_inc(v_fst_1245_);
lean_dec(v_a_1221_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1270_;
goto v_resetjp_1247_;
}
v___jp_1233_:
{
if (lean_ptr_tag(v___y_1234_) == 0)
{
lean_object* v_a_1235_; 
v_a_1235_ = lean_ctor_get(v___y_1234_, 0);
lean_inc(v_a_1235_);
lean_dec_ref_known(v___y_1234_, 1);
if (lean_obj_tag(v_a_1235_) == 0)
{
lean_object* v_a_1236_; uint8_t v_tag_1237_; 
v_a_1236_ = lean_ctor_get(v_a_1235_, 0);
lean_inc(v_a_1236_);
lean_dec_ref_known(v_a_1235_, 1);
v_tag_1237_ = 0;
struct lean_results_1 _res = {v_a_1236_, v_tag_1237_};
return _res;
}
else
{
lean_object* v_a_1238_; 
v_a_1238_ = lean_ctor_get(v_a_1235_, 0);
lean_inc(v_a_1238_);
lean_dec_ref_known(v_a_1235_, 1);
v_a_1221_ = v_a_1238_;
goto _start;
}
}
else
{
lean_object* v_a_1241_; uint8_t v_tag_1242_; 
v_a_1241_ = lean_ctor_get(v___y_1234_, 0);
lean_inc(v_a_1241_);
lean_dec_ref_known(v___y_1234_, 1);
v_tag_1242_ = 1;
struct lean_results_1 _res = {v_a_1241_, v_tag_1242_};
return _res;
}
}
v_resetjp_1247_:
{
lean_object* v_inheritedTraceOptions_1250_; uint8_t v_hasTrace_1251_; 
v_inheritedTraceOptions_1250_ = lean_ctor_get(v_toCold_1243_, 11);
v_hasTrace_1251_ = lean_ctor_get_uint8(v_options_1244_, sizeof(void*)*1);
if (v_hasTrace_1251_ == 0)
{
lean_del_object(v___x_1248_);
goto v___jp_1252_;
}
else
{
lean_object* v___x_1255_; lean_object* v___x_1256_; uint8_t v___x_1257_; 
v___x_1255_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1256_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1257_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1250_, v_options_1244_, v___x_1256_);
if (v___x_1257_ == 0)
{
lean_del_object(v___x_1248_);
goto v___jp_1252_;
}
else
{
lean_object* v___y_1258_; uint8_t v___y_1259_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v___y_1258_ = _res.v0;
v___y_1259_ = _res.v1;
}
if (v___y_1259_ == 0)
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1263_; 
lean_dec(v___y_1258_);
v___x_1260_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4);
lean_inc(v_snd_1246_);
v___x_1261_ = l_Lean_MessageData_ofExpr(v_snd_1246_);
if (v_isShared_1249_ == 0)
{
lean_ctor_set_tag(v___x_1248_, 8);
lean_ctor_set(v___x_1248_, 1, v___x_1261_);
lean_ctor_set(v___x_1248_, 0, v___x_1260_);
v___x_1263_ = v___x_1248_;
goto v_reusejp_1262_;
}
else
{
lean_object* v_reuseFailAlloc_1268_; 
v_reuseFailAlloc_1268_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1268_, 0, v___x_1260_);
lean_ctor_set(v_reuseFailAlloc_1268_, 1, v___x_1261_);
v___x_1263_ = v_reuseFailAlloc_1268_;
goto v_reusejp_1262_;
}
v_reusejp_1262_:
{
lean_object* v___y_1264_; uint8_t v___y_1265_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1255_, v___x_1263_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v___y_1264_ = _res.v0;
v___y_1265_ = _res.v1;
}
if (v___y_1265_ == 0)
{
lean_object* v___x_1266_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1246_, v_a_1218_, v_fst_1245_, v_a_1219_, v_lams_1220_, v___y_1264_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v___x_1266_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1266_, 0, _res.v0);
}
v___y_1234_ = v___x_1266_;
goto v___jp_1233_;
}
else
{
uint8_t v_tag_1267_; 
lean_dec(v_snd_1246_);
lean_dec(v_fst_1245_);
v_tag_1267_ = 1;
struct lean_results_1 _res = {v___y_1264_, v_tag_1267_};
return _res;
}
}
}
else
{
uint8_t v_tag_1269_; 
lean_del_object(v___x_1248_);
lean_dec(v_snd_1246_);
lean_dec(v_fst_1245_);
v_tag_1269_ = 1;
struct lean_results_1 _res = {v___y_1258_, v_tag_1269_};
return _res;
}
}
}
v___jp_1252_:
{
lean_object* v___x_1253_; lean_object* v___x_1254_; 
v___x_1253_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1246_, v_a_1218_, v_fst_1245_, v_a_1219_, v_lams_1220_, v___x_1253_, v___y_1222_, v___y_1223_, v___y_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_);
v___x_1254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1254_, 0, _res.v0);
}
v___y_1234_ = v___x_1254_;
goto v___jp_1233_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___boxed(lean_object* v_a_1271_, lean_object* v_a_1272_, lean_object* v_lams_1273_, lean_object* v_a_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_){
_start:
{
lean_object* v_res_1286_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_a_1271_, v_a_1272_, v_lams_1273_, v_a_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_);
v_res_1286_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1286_, 0, _res.v0);
}
lean_dec(v___y_1284_);
lean_dec_ref(v___y_1283_);
lean_dec(v___y_1282_);
lean_dec_ref(v___y_1281_);
lean_dec(v___y_1280_);
lean_dec_ref(v___y_1279_);
lean_dec(v___y_1278_);
lean_dec_ref(v___y_1277_);
lean_dec(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v_lams_1273_);
lean_dec_ref(v_a_1272_);
lean_dec_ref(v_a_1271_);
return v_res_1286_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
v___x_1290_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1));
v___x_1291_ = l_Lean_stringToMessageData(v___x_1290_);
return v___x_1291_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(lean_object* v_a_1292_, lean_object* v_lams_1293_, lean_object* v_as_x27_1294_, lean_object* v_b_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_, lean_object* v___y_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_, lean_object* v___y_1305_){
_start:
{
if (!lean_is_scalar(v_as_x27_1294_))
{
lean_object* v_toCold_1308_; lean_object* v_options_1309_; lean_object* v_head_1310_; lean_object* v_tail_1311_; lean_object* v_inheritedTraceOptions_1312_; uint8_t v_hasTrace_1313_; lean_object* v___x_1314_; lean_object* v___x_1315_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; lean_object* v___y_1322_; lean_object* v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; 
v_toCold_1308_ = lean_ctor_get(v___y_1304_, 0);
v_options_1309_ = lean_ctor_get(v_toCold_1308_, 2);
v_head_1310_ = lean_ctor_get(v_as_x27_1294_, 0);
v_tail_1311_ = lean_ctor_get(v_as_x27_1294_, 1);
v_inheritedTraceOptions_1312_ = lean_ctor_get(v_toCold_1308_, 11);
v_hasTrace_1313_ = lean_ctor_get_uint8(v_options_1309_, sizeof(void*)*1);
v___x_1314_ = lean_box(0);
v___x_1315_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
if (v_hasTrace_1313_ == 0)
{
v___y_1317_ = v___y_1296_;
v___y_1318_ = v___y_1297_;
v___y_1319_ = v___y_1298_;
v___y_1320_ = v___y_1299_;
v___y_1321_ = v___y_1300_;
v___y_1322_ = v___y_1301_;
v___y_1323_ = v___y_1302_;
v___y_1324_ = v___y_1303_;
v___y_1325_ = v___y_1304_;
v___y_1326_ = v___y_1305_;
goto v___jp_1316_;
}
else
{
lean_object* v___x_1333_; lean_object* v___x_1334_; uint8_t v___x_1335_; 
v___x_1333_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1334_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1335_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1312_, v_options_1309_, v___x_1334_);
if (v___x_1335_ == 0)
{
v___y_1317_ = v___y_1296_;
v___y_1318_ = v___y_1297_;
v___y_1319_ = v___y_1298_;
v___y_1320_ = v___y_1299_;
v___y_1321_ = v___y_1300_;
v___y_1322_ = v___y_1301_;
v___y_1323_ = v___y_1302_;
v___y_1324_ = v___y_1303_;
v___y_1325_ = v___y_1304_;
v___y_1326_ = v___y_1305_;
goto v___jp_1316_;
}
else
{
lean_object* v___y_1336_; uint8_t v___y_1337_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_, v___y_1300_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v___y_1336_ = _res.v0;
v___y_1337_ = _res.v1;
}
if (v___y_1337_ == 0)
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v___y_1341_; uint8_t v___y_1342_; 
lean_dec(v___y_1336_);
v___x_1338_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2);
lean_inc(v_head_1310_);
v___x_1339_ = l_Lean_MessageData_ofExpr(v_head_1310_);
v___x_1340_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1340_, 0, v___x_1338_);
lean_ctor_set(v___x_1340_, 1, v___x_1339_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1333_, v___x_1340_, v___y_1302_, v___y_1303_, v___y_1304_, v___y_1305_);
v___y_1341_ = _res.v0;
v___y_1342_ = _res.v1;
}
if (v___y_1342_ == 0)
{
lean_dec(v___y_1341_);
v___y_1317_ = v___y_1296_;
v___y_1318_ = v___y_1297_;
v___y_1319_ = v___y_1298_;
v___y_1320_ = v___y_1299_;
v___y_1321_ = v___y_1300_;
v___y_1322_ = v___y_1301_;
v___y_1323_ = v___y_1302_;
v___y_1324_ = v___y_1303_;
v___y_1325_ = v___y_1304_;
v___y_1326_ = v___y_1305_;
goto v___jp_1316_;
}
else
{
struct lean_results_1 _res = {v___y_1341_, v___y_1342_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1336_, v___y_1337_};
return _res;
}
}
}
v___jp_1316_:
{
lean_object* v___x_1327_; lean_object* v___y_1328_; uint8_t v___y_1329_; 
lean_inc(v_head_1310_);
v___x_1327_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1315_);
lean_ctor_set(v___x_1327_, 1, v_head_1310_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_head_1310_, v_a_1292_, v_lams_1293_, v___x_1327_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_);
v___y_1328_ = _res.v0;
v___y_1329_ = _res.v1;
}
if (v___y_1329_ == 0)
{
lean_dec(v___y_1328_);
v_as_x27_1294_ = v_tail_1311_;
v_b_1295_ = v___x_1314_;
goto _start;
}
else
{
uint8_t v_tag_1332_; 
v_tag_1332_ = 1;
struct lean_results_1 _res = {v___y_1328_, v_tag_1332_};
return _res;
}
}
}
else
{
uint8_t v_tag_1307_; 
v_tag_1307_ = 0;
struct lean_results_1 _res = {v_b_1295_, v_tag_1307_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___boxed(lean_object* v_a_1343_, lean_object* v_lams_1344_, lean_object* v_as_x27_1345_, lean_object* v_b_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v_res_1358_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1343_, v_lams_1344_, v_as_x27_1345_, v_b_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
v_res_1358_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1358_, 0, _res.v0);
}
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1352_);
lean_dec_ref(v___y_1351_);
lean_dec(v___y_1350_);
lean_dec_ref(v___y_1349_);
lean_dec(v___y_1348_);
lean_dec(v___y_1347_);
lean_dec(v_as_x27_1345_);
lean_dec_ref(v_lams_1344_);
lean_dec_ref(v_a_1343_);
return v_res_1358_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(lean_object* v_a_1359_, lean_object* v_lams_1360_, lean_object* v_as_1361_, lean_object* v_as_x27_1362_, lean_object* v_b_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_, lean_object* v___y_1367_, lean_object* v___y_1368_, lean_object* v___y_1369_, lean_object* v___y_1370_, lean_object* v___y_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_){
_start:
{
if (!lean_is_scalar(v_as_x27_1362_))
{
lean_object* v_toCold_1376_; lean_object* v_options_1377_; lean_object* v_head_1378_; lean_object* v_tail_1379_; lean_object* v_inheritedTraceOptions_1380_; uint8_t v_hasTrace_1381_; lean_object* v___x_1382_; lean_object* v___x_1383_; lean_object* v___y_1385_; lean_object* v___y_1386_; lean_object* v___y_1387_; lean_object* v___y_1388_; lean_object* v___y_1389_; lean_object* v___y_1390_; lean_object* v___y_1391_; lean_object* v___y_1392_; lean_object* v___y_1393_; lean_object* v___y_1394_; 
v_toCold_1376_ = lean_ctor_get(v___y_1372_, 0);
v_options_1377_ = lean_ctor_get(v_toCold_1376_, 2);
v_head_1378_ = lean_ctor_get(v_as_x27_1362_, 0);
v_tail_1379_ = lean_ctor_get(v_as_x27_1362_, 1);
v_inheritedTraceOptions_1380_ = lean_ctor_get(v_toCold_1376_, 11);
v_hasTrace_1381_ = lean_ctor_get_uint8(v_options_1377_, sizeof(void*)*1);
v___x_1382_ = lean_box(0);
v___x_1383_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
if (v_hasTrace_1381_ == 0)
{
v___y_1385_ = v___y_1364_;
v___y_1386_ = v___y_1365_;
v___y_1387_ = v___y_1366_;
v___y_1388_ = v___y_1367_;
v___y_1389_ = v___y_1368_;
v___y_1390_ = v___y_1369_;
v___y_1391_ = v___y_1370_;
v___y_1392_ = v___y_1371_;
v___y_1393_ = v___y_1372_;
v___y_1394_ = v___y_1373_;
goto v___jp_1384_;
}
else
{
lean_object* v___x_1401_; lean_object* v___x_1402_; uint8_t v___x_1403_; 
v___x_1401_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1402_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1403_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1380_, v_options_1377_, v___x_1402_);
if (v___x_1403_ == 0)
{
v___y_1385_ = v___y_1364_;
v___y_1386_ = v___y_1365_;
v___y_1387_ = v___y_1366_;
v___y_1388_ = v___y_1367_;
v___y_1389_ = v___y_1368_;
v___y_1390_ = v___y_1369_;
v___y_1391_ = v___y_1370_;
v___y_1392_ = v___y_1371_;
v___y_1393_ = v___y_1372_;
v___y_1394_ = v___y_1373_;
goto v___jp_1384_;
}
else
{
lean_object* v___y_1404_; uint8_t v___y_1405_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v___y_1404_ = _res.v0;
v___y_1405_ = _res.v1;
}
if (v___y_1405_ == 0)
{
lean_object* v___x_1406_; lean_object* v___x_1407_; lean_object* v___x_1408_; lean_object* v___y_1409_; uint8_t v___y_1410_; 
lean_dec(v___y_1404_);
v___x_1406_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2);
lean_inc(v_head_1378_);
v___x_1407_ = l_Lean_MessageData_ofExpr(v_head_1378_);
v___x_1408_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1408_, 0, v___x_1406_);
lean_ctor_set(v___x_1408_, 1, v___x_1407_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1401_, v___x_1408_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
v___y_1409_ = _res.v0;
v___y_1410_ = _res.v1;
}
if (v___y_1410_ == 0)
{
lean_dec(v___y_1409_);
v___y_1385_ = v___y_1364_;
v___y_1386_ = v___y_1365_;
v___y_1387_ = v___y_1366_;
v___y_1388_ = v___y_1367_;
v___y_1389_ = v___y_1368_;
v___y_1390_ = v___y_1369_;
v___y_1391_ = v___y_1370_;
v___y_1392_ = v___y_1371_;
v___y_1393_ = v___y_1372_;
v___y_1394_ = v___y_1373_;
goto v___jp_1384_;
}
else
{
struct lean_results_1 _res = {v___y_1409_, v___y_1410_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1404_, v___y_1405_};
return _res;
}
}
}
v___jp_1384_:
{
lean_object* v___x_1395_; lean_object* v___y_1396_; uint8_t v___y_1397_; 
lean_inc(v_head_1378_);
v___x_1395_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1395_, 0, v___x_1383_);
lean_ctor_set(v___x_1395_, 1, v_head_1378_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_head_1378_, v_a_1359_, v_lams_1360_, v___x_1395_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_);
v___y_1396_ = _res.v0;
v___y_1397_ = _res.v1;
}
if (v___y_1397_ == 0)
{
lean_dec(v___y_1396_);
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1359_, v_lams_1360_, v_tail_1379_, v___x_1382_, v___y_1364_, v___y_1365_, v___y_1366_, v___y_1367_, v___y_1368_, v___y_1369_, v___y_1370_, v___y_1371_, v___y_1372_, v___y_1373_);
}
else
{
uint8_t v_tag_1400_; 
v_tag_1400_ = 1;
struct lean_results_1 _res = {v___y_1396_, v_tag_1400_};
return _res;
}
}
}
else
{
uint8_t v_tag_1375_; 
v_tag_1375_ = 0;
struct lean_results_1 _res = {v_b_1363_, v_tag_1375_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg___boxed(lean_object* v_a_1411_, lean_object* v_lams_1412_, lean_object* v_as_1413_, lean_object* v_as_x27_1414_, lean_object* v_b_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_){
_start:
{
lean_object* v_res_1427_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1411_, v_lams_1412_, v_as_1413_, v_as_x27_1414_, v_b_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_);
v_res_1427_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1427_, 0, _res.v0);
}
lean_dec(v___y_1425_);
lean_dec_ref(v___y_1424_);
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
lean_dec(v___y_1417_);
lean_dec(v___y_1416_);
lean_dec(v_as_x27_1414_);
lean_dec(v_as_1413_);
lean_dec_ref(v_lams_1412_);
lean_dec_ref(v_a_1411_);
return v_res_1427_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1429_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0));
v___x_1430_ = l_Lean_stringToMessageData(v___x_1429_);
return v___x_1430_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1432_; lean_object* v___x_1433_; 
v___x_1432_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2));
v___x_1433_ = l_Lean_stringToMessageData(v___x_1432_);
return v___x_1433_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(lean_object* v_a_1434_, lean_object* v_lams_1435_, lean_object* v_as_1436_, size_t v_sz_1437_, size_t v_i_1438_, lean_object* v_b_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_){
_start:
{
uint8_t v___x_1451_; 
v___x_1451_ = lean_usize_dec_lt(v_i_1438_, v_sz_1437_);
if (v___x_1451_ == 0)
{
uint8_t v_tag_1452_; 
v_tag_1452_ = 0;
struct lean_results_1 _res = {v_b_1439_, v_tag_1452_};
return _res;
}
else
{
lean_object* v_toCold_1453_; lean_object* v_options_1454_; lean_object* v_inheritedTraceOptions_1455_; uint8_t v_hasTrace_1456_; lean_object* v___x_1457_; lean_object* v_a_1458_; lean_object* v___y_1460_; lean_object* v___y_1461_; lean_object* v___y_1462_; lean_object* v___y_1463_; lean_object* v___y_1464_; lean_object* v___y_1465_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; 
v_toCold_1453_ = lean_ctor_get(v___y_1448_, 0);
v_options_1454_ = lean_ctor_get(v_toCold_1453_, 2);
v_inheritedTraceOptions_1455_ = lean_ctor_get(v_toCold_1453_, 11);
v_hasTrace_1456_ = lean_ctor_get_uint8(v_options_1454_, sizeof(void*)*1);
v___x_1457_ = lean_box(0);
v_a_1458_ = lean_array_uget_borrowed(v_as_1436_, v_i_1438_);
if (v_hasTrace_1456_ == 0)
{
v___y_1460_ = v___y_1440_;
v___y_1461_ = v___y_1441_;
v___y_1462_ = v___y_1442_;
v___y_1463_ = v___y_1443_;
v___y_1464_ = v___y_1444_;
v___y_1465_ = v___y_1445_;
v___y_1466_ = v___y_1446_;
v___y_1467_ = v___y_1447_;
v___y_1468_ = v___y_1448_;
v___y_1469_ = v___y_1449_;
goto v___jp_1459_;
}
else
{
lean_object* v___x_1480_; lean_object* v___x_1481_; uint8_t v___x_1482_; 
v___x_1480_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1481_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1482_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1455_, v_options_1454_, v___x_1481_);
if (v___x_1482_ == 0)
{
v___y_1460_ = v___y_1440_;
v___y_1461_ = v___y_1441_;
v___y_1462_ = v___y_1442_;
v___y_1463_ = v___y_1443_;
v___y_1464_ = v___y_1444_;
v___y_1465_ = v___y_1445_;
v___y_1466_ = v___y_1446_;
v___y_1467_ = v___y_1447_;
v___y_1468_ = v___y_1448_;
v___y_1469_ = v___y_1449_;
goto v___jp_1459_;
}
else
{
lean_object* v___y_1483_; uint8_t v___y_1484_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1483_ = _res.v0;
v___y_1484_ = _res.v1;
}
if (v___y_1484_ == 0)
{
lean_object* v___y_1485_; uint8_t v___y_1486_; 
lean_dec(v___y_1483_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getParents___redArg(v_a_1458_, v___y_1440_);
v___y_1485_ = _res.v0;
v___y_1486_ = _res.v1;
}
if (v___y_1486_ == 0)
{
lean_object* v___x_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; lean_object* v___x_1496_; lean_object* v___y_1497_; uint8_t v___y_1498_; 
v___x_1487_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1);
lean_inc(v_a_1458_);
v___x_1488_ = l_Lean_MessageData_ofExpr(v_a_1458_);
v___x_1489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1487_);
lean_ctor_set(v___x_1489_, 1, v___x_1488_);
v___x_1490_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3);
v___x_1491_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1489_);
lean_ctor_set(v___x_1491_, 1, v___x_1490_);
v___x_1492_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_1485_);
lean_dec(v___y_1485_);
v___x_1493_ = lean_box(0);
v___x_1494_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1492_, v___x_1493_);
v___x_1495_ = l_Lean_MessageData_ofList(v___x_1494_);
v___x_1496_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1496_, 0, v___x_1491_);
lean_ctor_set(v___x_1496_, 1, v___x_1495_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1480_, v___x_1496_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_);
v___y_1497_ = _res.v0;
v___y_1498_ = _res.v1;
}
if (v___y_1498_ == 0)
{
lean_dec(v___y_1497_);
v___y_1460_ = v___y_1440_;
v___y_1461_ = v___y_1441_;
v___y_1462_ = v___y_1442_;
v___y_1463_ = v___y_1443_;
v___y_1464_ = v___y_1444_;
v___y_1465_ = v___y_1445_;
v___y_1466_ = v___y_1446_;
v___y_1467_ = v___y_1447_;
v___y_1468_ = v___y_1448_;
v___y_1469_ = v___y_1449_;
goto v___jp_1459_;
}
else
{
struct lean_results_1 _res = {v___y_1497_, v___y_1498_};
return _res;
}
}
else
{
uint8_t v_tag_1499_; 
v_tag_1499_ = 1;
struct lean_results_1 _res = {v___y_1485_, v_tag_1499_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1483_, v___y_1484_};
return _res;
}
}
}
v___jp_1459_:
{
lean_object* v___y_1470_; uint8_t v___y_1471_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getParents___redArg(v_a_1458_, v___y_1460_);
v___y_1470_ = _res.v0;
v___y_1471_ = _res.v1;
}
if (v___y_1471_ == 0)
{
lean_object* v___x_1472_; lean_object* v___y_1473_; uint8_t v___y_1474_; 
v___x_1472_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_1470_);
lean_dec(v___y_1470_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1434_, v_lams_1435_, v___x_1472_, v___x_1472_, v___x_1457_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
v___y_1473_ = _res.v0;
v___y_1474_ = _res.v1;
}
lean_dec(v___x_1472_);
if (v___y_1474_ == 0)
{
size_t v___x_1475_; size_t v___x_1476_; 
lean_dec(v___y_1473_);
v___x_1475_ = ((size_t)1ULL);
v___x_1476_ = lean_usize_add(v_i_1438_, v___x_1475_);
v_i_1438_ = v___x_1476_;
v_b_1439_ = v___x_1457_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_1473_, v___y_1474_};
return _res;
}
}
else
{
uint8_t v_tag_1479_; 
v_tag_1479_ = 1;
struct lean_results_1 _res = {v___y_1470_, v_tag_1479_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___boxed(lean_object** _args){
lean_object* v_a_1500_ = _args[0];
lean_object* v_lams_1501_ = _args[1];
lean_object* v_as_1502_ = _args[2];
lean_object* v_sz_1503_ = _args[3];
lean_object* v_i_1504_ = _args[4];
lean_object* v_b_1505_ = _args[5];
lean_object* v___y_1506_ = _args[6];
lean_object* v___y_1507_ = _args[7];
lean_object* v___y_1508_ = _args[8];
lean_object* v___y_1509_ = _args[9];
lean_object* v___y_1510_ = _args[10];
lean_object* v___y_1511_ = _args[11];
lean_object* v___y_1512_ = _args[12];
lean_object* v___y_1513_ = _args[13];
lean_object* v___y_1514_ = _args[14];
lean_object* v___y_1515_ = _args[15];
lean_object* v___y_1516_ = _args[16];
_start:
{
size_t v_sz_boxed_1517_; size_t v_i_boxed_1518_; lean_object* v_res_1519_; 
v_sz_boxed_1517_ = lean_unbox_usize(v_sz_1503_);
lean_dec(v_sz_1503_);
v_i_boxed_1518_ = lean_unbox_usize(v_i_1504_);
lean_dec(v_i_1504_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(v_a_1500_, v_lams_1501_, v_as_1502_, v_sz_boxed_1517_, v_i_boxed_1518_, v_b_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_);
v_res_1519_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1519_, 0, _res.v0);
}
lean_dec(v___y_1515_);
lean_dec_ref(v___y_1514_);
lean_dec(v___y_1513_);
lean_dec_ref(v___y_1512_);
lean_dec(v___y_1511_);
lean_dec_ref(v___y_1510_);
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec(v___y_1506_);
lean_dec_ref(v_as_1502_);
lean_dec_ref(v_lams_1501_);
lean_dec_ref(v_a_1500_);
return v_res_1519_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(lean_object* v_a_1520_, lean_object* v_lams_1521_, lean_object* v_as_1522_, size_t v_sz_1523_, size_t v_i_1524_, lean_object* v_b_1525_, lean_object* v___y_1526_, lean_object* v___y_1527_, lean_object* v___y_1528_, lean_object* v___y_1529_, lean_object* v___y_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_){
_start:
{
uint8_t v___x_1537_; 
v___x_1537_ = lean_usize_dec_lt(v_i_1524_, v_sz_1523_);
if (v___x_1537_ == 0)
{
uint8_t v_tag_1538_; 
v_tag_1538_ = 0;
struct lean_results_1 _res = {v_b_1525_, v_tag_1538_};
return _res;
}
else
{
lean_object* v_toCold_1539_; lean_object* v_options_1540_; lean_object* v_inheritedTraceOptions_1541_; uint8_t v_hasTrace_1542_; lean_object* v___x_1543_; lean_object* v_a_1544_; lean_object* v___y_1546_; lean_object* v___y_1547_; lean_object* v___y_1548_; lean_object* v___y_1549_; lean_object* v___y_1550_; lean_object* v___y_1551_; lean_object* v___y_1552_; lean_object* v___y_1553_; lean_object* v___y_1554_; lean_object* v___y_1555_; 
v_toCold_1539_ = lean_ctor_get(v___y_1534_, 0);
v_options_1540_ = lean_ctor_get(v_toCold_1539_, 2);
v_inheritedTraceOptions_1541_ = lean_ctor_get(v_toCold_1539_, 11);
v_hasTrace_1542_ = lean_ctor_get_uint8(v_options_1540_, sizeof(void*)*1);
v___x_1543_ = lean_box(0);
v_a_1544_ = lean_array_uget_borrowed(v_as_1522_, v_i_1524_);
if (v_hasTrace_1542_ == 0)
{
v___y_1546_ = v___y_1526_;
v___y_1547_ = v___y_1527_;
v___y_1548_ = v___y_1528_;
v___y_1549_ = v___y_1529_;
v___y_1550_ = v___y_1530_;
v___y_1551_ = v___y_1531_;
v___y_1552_ = v___y_1532_;
v___y_1553_ = v___y_1533_;
v___y_1554_ = v___y_1534_;
v___y_1555_ = v___y_1535_;
goto v___jp_1545_;
}
else
{
lean_object* v___x_1566_; lean_object* v___x_1567_; uint8_t v___x_1568_; 
v___x_1566_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1567_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1568_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1541_, v_options_1540_, v___x_1567_);
if (v___x_1568_ == 0)
{
v___y_1546_ = v___y_1526_;
v___y_1547_ = v___y_1527_;
v___y_1548_ = v___y_1528_;
v___y_1549_ = v___y_1529_;
v___y_1550_ = v___y_1530_;
v___y_1551_ = v___y_1531_;
v___y_1552_ = v___y_1532_;
v___y_1553_ = v___y_1533_;
v___y_1554_ = v___y_1534_;
v___y_1555_ = v___y_1535_;
goto v___jp_1545_;
}
else
{
lean_object* v___y_1569_; uint8_t v___y_1570_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
v___y_1569_ = _res.v0;
v___y_1570_ = _res.v1;
}
if (v___y_1570_ == 0)
{
lean_object* v___y_1571_; uint8_t v___y_1572_; 
lean_dec(v___y_1569_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getParents___redArg(v_a_1544_, v___y_1526_);
v___y_1571_ = _res.v0;
v___y_1572_ = _res.v1;
}
if (v___y_1572_ == 0)
{
lean_object* v___x_1573_; lean_object* v___x_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; lean_object* v___x_1578_; lean_object* v___x_1579_; lean_object* v___x_1580_; lean_object* v___x_1581_; lean_object* v___x_1582_; lean_object* v___y_1583_; uint8_t v___y_1584_; 
v___x_1573_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1);
lean_inc(v_a_1544_);
v___x_1574_ = l_Lean_MessageData_ofExpr(v_a_1544_);
v___x_1575_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1575_, 0, v___x_1573_);
lean_ctor_set(v___x_1575_, 1, v___x_1574_);
v___x_1576_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3);
v___x_1577_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1577_, 0, v___x_1575_);
lean_ctor_set(v___x_1577_, 1, v___x_1576_);
v___x_1578_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_1571_);
lean_dec(v___y_1571_);
v___x_1579_ = lean_box(0);
v___x_1580_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1578_, v___x_1579_);
v___x_1581_ = l_Lean_MessageData_ofList(v___x_1580_);
v___x_1582_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1582_, 0, v___x_1577_);
lean_ctor_set(v___x_1582_, 1, v___x_1581_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1566_, v___x_1582_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
v___y_1583_ = _res.v0;
v___y_1584_ = _res.v1;
}
if (v___y_1584_ == 0)
{
lean_dec(v___y_1583_);
v___y_1546_ = v___y_1526_;
v___y_1547_ = v___y_1527_;
v___y_1548_ = v___y_1528_;
v___y_1549_ = v___y_1529_;
v___y_1550_ = v___y_1530_;
v___y_1551_ = v___y_1531_;
v___y_1552_ = v___y_1532_;
v___y_1553_ = v___y_1533_;
v___y_1554_ = v___y_1534_;
v___y_1555_ = v___y_1535_;
goto v___jp_1545_;
}
else
{
struct lean_results_1 _res = {v___y_1583_, v___y_1584_};
return _res;
}
}
else
{
uint8_t v_tag_1585_; 
v_tag_1585_ = 1;
struct lean_results_1 _res = {v___y_1571_, v_tag_1585_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_1569_, v___y_1570_};
return _res;
}
}
}
v___jp_1545_:
{
lean_object* v___y_1556_; uint8_t v___y_1557_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getParents___redArg(v_a_1544_, v___y_1546_);
v___y_1556_ = _res.v0;
v___y_1557_ = _res.v1;
}
if (v___y_1557_ == 0)
{
lean_object* v___x_1558_; lean_object* v___y_1559_; uint8_t v___y_1560_; 
v___x_1558_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_1556_);
lean_dec(v___y_1556_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1520_, v_lams_1521_, v___x_1558_, v___x_1558_, v___x_1543_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_, v___y_1554_, v___y_1555_);
v___y_1559_ = _res.v0;
v___y_1560_ = _res.v1;
}
lean_dec(v___x_1558_);
if (v___y_1560_ == 0)
{
size_t v___x_1561_; size_t v___x_1562_; 
lean_dec(v___y_1559_);
v___x_1561_ = ((size_t)1ULL);
v___x_1562_ = lean_usize_add(v_i_1524_, v___x_1561_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(v_a_1520_, v_lams_1521_, v_as_1522_, v_sz_1523_, v___x_1562_, v___x_1543_, v___y_1526_, v___y_1527_, v___y_1528_, v___y_1529_, v___y_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_);
}
else
{
struct lean_results_1 _res = {v___y_1559_, v___y_1560_};
return _res;
}
}
else
{
uint8_t v_tag_1565_; 
v_tag_1565_ = 1;
struct lean_results_1 _res = {v___y_1556_, v_tag_1565_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3___boxed(lean_object** _args){
lean_object* v_a_1586_ = _args[0];
lean_object* v_lams_1587_ = _args[1];
lean_object* v_as_1588_ = _args[2];
lean_object* v_sz_1589_ = _args[3];
lean_object* v_i_1590_ = _args[4];
lean_object* v_b_1591_ = _args[5];
lean_object* v___y_1592_ = _args[6];
lean_object* v___y_1593_ = _args[7];
lean_object* v___y_1594_ = _args[8];
lean_object* v___y_1595_ = _args[9];
lean_object* v___y_1596_ = _args[10];
lean_object* v___y_1597_ = _args[11];
lean_object* v___y_1598_ = _args[12];
lean_object* v___y_1599_ = _args[13];
lean_object* v___y_1600_ = _args[14];
lean_object* v___y_1601_ = _args[15];
lean_object* v___y_1602_ = _args[16];
_start:
{
size_t v_sz_boxed_1603_; size_t v_i_boxed_1604_; lean_object* v_res_1605_; 
v_sz_boxed_1603_ = lean_unbox_usize(v_sz_1589_);
lean_dec(v_sz_1589_);
v_i_boxed_1604_ = lean_unbox_usize(v_i_1590_);
lean_dec(v_i_1590_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(v_a_1586_, v_lams_1587_, v_as_1588_, v_sz_boxed_1603_, v_i_boxed_1604_, v_b_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_);
v_res_1605_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1605_, 0, _res.v0);
}
lean_dec(v___y_1601_);
lean_dec_ref(v___y_1600_);
lean_dec(v___y_1599_);
lean_dec_ref(v___y_1598_);
lean_dec(v___y_1597_);
lean_dec_ref(v___y_1596_);
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1594_);
lean_dec(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec_ref(v_as_1588_);
lean_dec_ref(v_lams_1587_);
lean_dec_ref(v_a_1586_);
return v_res_1605_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBeta___closed__1(void){
_start:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1607_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBeta___closed__0));
v___x_1608_ = l_Lean_stringToMessageData(v___x_1607_);
return v___x_1608_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBeta___closed__3(void){
_start:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1610_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBeta___closed__2));
v___x_1611_ = l_Lean_stringToMessageData(v___x_1610_);
return v___x_1611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateBeta(lean_object* v_lams_1612_, lean_object* v_fns_1613_, lean_object* v_a_1614_, lean_object* v_a_1615_, lean_object* v_a_1616_, lean_object* v_a_1617_, lean_object* v_a_1618_, lean_object* v_a_1619_, lean_object* v_a_1620_, lean_object* v_a_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_){
_start:
{
lean_object* v___x_1625_; lean_object* v___x_1626_; uint8_t v___x_1627_; 
v___x_1625_ = lean_array_get_size(v_lams_1612_);
v___x_1626_ = lean_unsigned_to_nat(0u);
v___x_1627_ = lean_nat_dec_eq(v___x_1625_, v___x_1626_);
if (v___x_1627_ == 0)
{
lean_object* v___x_1628_; lean_object* v___x_1629_; lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___y_1633_; uint8_t v___y_1634_; 
v___x_1628_ = l_Lean_instInhabitedExpr;
v___x_1629_ = lean_unsigned_to_nat(1u);
v___x_1630_ = lean_nat_sub(v___x_1625_, v___x_1629_);
v___x_1631_ = lean_array_get_borrowed(v___x_1628_, v_lams_1612_, v___x_1630_);
lean_dec(v___x_1630_);
v___x_1632_ = lean_st_ref_get(v_a_1614_);
lean_inc(v___x_1631_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_1632_, v___x_1631_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_);
v___y_1633_ = _res.v0;
v___y_1634_ = _res.v1;
}
lean_dec(v___x_1632_);
if (v___y_1634_ == 0)
{
lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v___y_1640_; lean_object* v___y_1641_; lean_object* v___y_1642_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v_toCold_1652_; lean_object* v_options_1653_; uint8_t v_hasTrace_1654_; 
v_toCold_1652_ = lean_ctor_get(v_a_1622_, 0);
v_options_1653_ = lean_ctor_get(v_toCold_1652_, 2);
v_hasTrace_1654_ = lean_ctor_get_uint8(v_options_1653_, sizeof(void*)*1);
if (v_hasTrace_1654_ == 0)
{
v___y_1636_ = v_a_1614_;
v___y_1637_ = v_a_1615_;
v___y_1638_ = v_a_1616_;
v___y_1639_ = v_a_1617_;
v___y_1640_ = v_a_1618_;
v___y_1641_ = v_a_1619_;
v___y_1642_ = v_a_1620_;
v___y_1643_ = v_a_1621_;
v___y_1644_ = v_a_1622_;
v___y_1645_ = v_a_1623_;
goto v___jp_1635_;
}
else
{
lean_object* v_inheritedTraceOptions_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; uint8_t v___x_1658_; 
v_inheritedTraceOptions_1655_ = lean_ctor_get(v_toCold_1652_, 11);
v___x_1656_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1657_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1658_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1655_, v_options_1653_, v___x_1657_);
if (v___x_1658_ == 0)
{
v___y_1636_ = v_a_1614_;
v___y_1637_ = v_a_1615_;
v___y_1638_ = v_a_1616_;
v___y_1639_ = v_a_1617_;
v___y_1640_ = v_a_1618_;
v___y_1641_ = v_a_1619_;
v___y_1642_ = v_a_1620_;
v___y_1643_ = v_a_1621_;
v___y_1644_ = v_a_1622_;
v___y_1645_ = v_a_1623_;
goto v___jp_1635_;
}
else
{
lean_object* v___y_1659_; uint8_t v___y_1660_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_1614_, v_a_1615_, v_a_1616_, v_a_1617_, v_a_1618_, v_a_1619_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_);
v___y_1659_ = _res.v0;
v___y_1660_ = _res.v1;
}
if (v___y_1660_ == 0)
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; lean_object* v___x_1671_; lean_object* v___x_1672_; lean_object* v___y_1673_; uint8_t v___y_1674_; 
lean_dec(v___y_1659_);
v___x_1661_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBeta___closed__1, &l_Lean_Meta_Grind_propagateBeta___closed__1_once, _init_l_Lean_Meta_Grind_propagateBeta___closed__1);
lean_inc_ref(v_fns_1613_);
v___x_1662_ = lean_array_to_list(v_fns_1613_);
v___x_1663_ = lean_box(0);
v___x_1664_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1662_, v___x_1663_);
v___x_1665_ = l_Lean_MessageData_ofList(v___x_1664_);
v___x_1666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1661_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
v___x_1667_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBeta___closed__3, &l_Lean_Meta_Grind_propagateBeta___closed__3_once, _init_l_Lean_Meta_Grind_propagateBeta___closed__3);
v___x_1668_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1666_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
lean_inc_ref(v_lams_1612_);
v___x_1669_ = lean_array_to_list(v_lams_1612_);
v___x_1670_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1669_, v___x_1663_);
v___x_1671_ = l_Lean_MessageData_ofList(v___x_1670_);
v___x_1672_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1672_, 0, v___x_1668_);
lean_ctor_set(v___x_1672_, 1, v___x_1671_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1656_, v___x_1672_, v_a_1620_, v_a_1621_, v_a_1622_, v_a_1623_);
v___y_1673_ = _res.v0;
v___y_1674_ = _res.v1;
}
if (v___y_1674_ == 0)
{
lean_dec(v___y_1673_);
v___y_1636_ = v_a_1614_;
v___y_1637_ = v_a_1615_;
v___y_1638_ = v_a_1616_;
v___y_1639_ = v_a_1617_;
v___y_1640_ = v_a_1618_;
v___y_1641_ = v_a_1619_;
v___y_1642_ = v_a_1620_;
v___y_1643_ = v_a_1621_;
v___y_1644_ = v_a_1622_;
v___y_1645_ = v_a_1623_;
goto v___jp_1635_;
}
else
{
lean_dec(v___y_1633_);
lean_dec_ref(v_fns_1613_);
lean_dec_ref(v_lams_1612_);
struct lean_results_1 _res = {v___y_1673_, v___y_1674_};
return _res;
}
}
else
{
lean_dec(v___y_1633_);
lean_dec_ref(v_fns_1613_);
lean_dec_ref(v_lams_1612_);
struct lean_results_1 _res = {v___y_1659_, v___y_1660_};
return _res;
}
}
}
v___jp_1635_:
{
lean_object* v___x_1646_; size_t v_sz_1647_; size_t v___x_1648_; lean_object* v___y_1649_; uint8_t v___y_1650_; 
v___x_1646_ = lean_box(0);
v_sz_1647_ = lean_array_size(v_fns_1613_);
v___x_1648_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(v___y_1633_, v_lams_1612_, v_fns_1613_, v_sz_1647_, v___x_1648_, v___x_1646_, v___y_1636_, v___y_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_);
v___y_1649_ = _res.v0;
v___y_1650_ = _res.v1;
}
lean_dec_ref(v_fns_1613_);
lean_dec_ref(v_lams_1612_);
lean_dec(v___y_1633_);
if (v___y_1650_ == 0)
{
uint8_t v_tag_1651_; 
lean_dec(v___y_1649_);
v_tag_1651_ = 0;
struct lean_results_1 _res = {v___x_1646_, v_tag_1651_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1649_, v___y_1650_};
return _res;
}
}
}
else
{
uint8_t v_tag_1675_; 
lean_dec_ref(v_fns_1613_);
lean_dec_ref(v_lams_1612_);
v_tag_1675_ = 1;
struct lean_results_1 _res = {v___y_1633_, v_tag_1675_};
return _res;
}
}
else
{
lean_object* v___x_1676_; uint8_t v_tag_1677_; 
lean_dec_ref(v_fns_1613_);
lean_dec_ref(v_lams_1612_);
v___x_1676_ = lean_box(0);
v_tag_1677_ = 0;
struct lean_results_1 _res = {v___x_1676_, v_tag_1677_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBeta___boxed(lean_object* v_lams_1678_, lean_object* v_fns_1679_, lean_object* v_a_1680_, lean_object* v_a_1681_, lean_object* v_a_1682_, lean_object* v_a_1683_, lean_object* v_a_1684_, lean_object* v_a_1685_, lean_object* v_a_1686_, lean_object* v_a_1687_, lean_object* v_a_1688_, lean_object* v_a_1689_, lean_object* v_a_1690_){
_start:
{
lean_object* v_res_1691_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBeta(v_lams_1678_, v_fns_1679_, v_a_1680_, v_a_1681_, v_a_1682_, v_a_1683_, v_a_1684_, v_a_1685_, v_a_1686_, v_a_1687_, v_a_1688_, v_a_1689_);
v_res_1691_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1691_, 0, _res.v0);
}
lean_dec(v_a_1689_);
lean_dec_ref(v_a_1688_);
lean_dec(v_a_1687_);
lean_dec_ref(v_a_1686_);
lean_dec(v_a_1685_);
lean_dec_ref(v_a_1684_);
lean_dec(v_a_1683_);
lean_dec_ref(v_a_1682_);
lean_dec(v_a_1681_);
lean_dec(v_a_1680_);
return v_res_1691_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0(lean_object* v_a_1692_, lean_object* v_a_1693_, lean_object* v_lams_1694_, lean_object* v_inst_1695_, lean_object* v_a_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_a_1692_, v_a_1693_, v_lams_1694_, v_a_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_, v___y_1705_, v___y_1706_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___boxed(lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_lams_1712_, lean_object* v_inst_1713_, lean_object* v_a_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_){
_start:
{
lean_object* v_res_1726_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0(v_a_1710_, v_a_1711_, v_lams_1712_, v_inst_1713_, v_a_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_);
v_res_1726_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1726_, 0, _res.v0);
}
lean_dec(v___y_1724_);
lean_dec_ref(v___y_1723_);
lean_dec(v___y_1722_);
lean_dec_ref(v___y_1721_);
lean_dec(v___y_1720_);
lean_dec_ref(v___y_1719_);
lean_dec(v___y_1718_);
lean_dec_ref(v___y_1717_);
lean_dec(v___y_1716_);
lean_dec(v___y_1715_);
lean_dec_ref(v_lams_1712_);
lean_dec_ref(v_a_1711_);
lean_dec_ref(v_a_1710_);
return v_res_1726_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1(lean_object* v_a_1727_, lean_object* v_lams_1728_, lean_object* v_as_1729_, lean_object* v_as_x27_1730_, lean_object* v_b_1731_, lean_object* v_a_1732_, lean_object* v___y_1733_, lean_object* v___y_1734_, lean_object* v___y_1735_, lean_object* v___y_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1727_, v_lams_1728_, v_as_1729_, v_as_x27_1730_, v_b_1731_, v___y_1733_, v___y_1734_, v___y_1735_, v___y_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___boxed(lean_object** _args){
lean_object* v_a_1746_ = _args[0];
lean_object* v_lams_1747_ = _args[1];
lean_object* v_as_1748_ = _args[2];
lean_object* v_as_x27_1749_ = _args[3];
lean_object* v_b_1750_ = _args[4];
lean_object* v_a_1751_ = _args[5];
lean_object* v___y_1752_ = _args[6];
lean_object* v___y_1753_ = _args[7];
lean_object* v___y_1754_ = _args[8];
lean_object* v___y_1755_ = _args[9];
lean_object* v___y_1756_ = _args[10];
lean_object* v___y_1757_ = _args[11];
lean_object* v___y_1758_ = _args[12];
lean_object* v___y_1759_ = _args[13];
lean_object* v___y_1760_ = _args[14];
lean_object* v___y_1761_ = _args[15];
lean_object* v___y_1762_ = _args[16];
_start:
{
lean_object* v_res_1763_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1(v_a_1746_, v_lams_1747_, v_as_1748_, v_as_x27_1749_, v_b_1750_, v_a_1751_, v___y_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_);
v_res_1763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1763_, 0, _res.v0);
}
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
lean_dec(v___y_1757_);
lean_dec_ref(v___y_1756_);
lean_dec(v___y_1755_);
lean_dec_ref(v___y_1754_);
lean_dec(v___y_1753_);
lean_dec(v___y_1752_);
lean_dec(v_as_x27_1749_);
lean_dec(v_as_1748_);
lean_dec_ref(v_lams_1747_);
lean_dec_ref(v_a_1746_);
return v_res_1763_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1(lean_object* v_a_1764_, lean_object* v_lams_1765_, lean_object* v_as_1766_, lean_object* v_as_x27_1767_, lean_object* v_b_1768_, lean_object* v_a_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_, lean_object* v___y_1777_, lean_object* v___y_1778_, lean_object* v___y_1779_){
_start:
{
return l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1764_, v_lams_1765_, v_as_x27_1767_, v_b_1768_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_, v___y_1778_, v___y_1779_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___boxed(lean_object** _args){
lean_object* v_a_1783_ = _args[0];
lean_object* v_lams_1784_ = _args[1];
lean_object* v_as_1785_ = _args[2];
lean_object* v_as_x27_1786_ = _args[3];
lean_object* v_b_1787_ = _args[4];
lean_object* v_a_1788_ = _args[5];
lean_object* v___y_1789_ = _args[6];
lean_object* v___y_1790_ = _args[7];
lean_object* v___y_1791_ = _args[8];
lean_object* v___y_1792_ = _args[9];
lean_object* v___y_1793_ = _args[10];
lean_object* v___y_1794_ = _args[11];
lean_object* v___y_1795_ = _args[12];
lean_object* v___y_1796_ = _args[13];
lean_object* v___y_1797_ = _args[14];
lean_object* v___y_1798_ = _args[15];
lean_object* v___y_1799_ = _args[16];
_start:
{
lean_object* v_res_1800_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1(v_a_1783_, v_lams_1784_, v_as_1785_, v_as_x27_1786_, v_b_1787_, v_a_1788_, v___y_1789_, v___y_1790_, v___y_1791_, v___y_1792_, v___y_1793_, v___y_1794_, v___y_1795_, v___y_1796_, v___y_1797_, v___y_1798_);
v_res_1800_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1800_, 0, _res.v0);
}
lean_dec(v___y_1798_);
lean_dec_ref(v___y_1797_);
lean_dec(v___y_1796_);
lean_dec_ref(v___y_1795_);
lean_dec(v___y_1794_);
lean_dec_ref(v___y_1793_);
lean_dec(v___y_1792_);
lean_dec_ref(v___y_1791_);
lean_dec(v___y_1790_);
lean_dec(v___y_1789_);
lean_dec(v_as_x27_1786_);
lean_dec(v_as_1785_);
lean_dec_ref(v_lams_1784_);
lean_dec_ref(v_a_1783_);
return v_res_1800_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(lean_object* v_d_1804_, lean_object* v_as_1805_, size_t v_sz_1806_, size_t v_i_1807_, lean_object* v_b_1808_){
_start:
{
lean_object* v_a_1810_; uint8_t v___x_1814_; 
v___x_1814_ = lean_usize_dec_lt(v_i_1807_, v_sz_1806_);
if (v___x_1814_ == 0)
{
lean_inc_ref(v_b_1808_);
return v_b_1808_;
}
else
{
lean_object* v___x_1815_; lean_object* v___x_1816_; lean_object* v_a_1817_; 
v___x_1815_ = lean_box(0);
v___x_1816_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0));
v_a_1817_ = lean_array_uget_borrowed(v_as_1805_, v_i_1807_);
if (lean_obj_tag(v_a_1817_) == 6)
{
lean_object* v_binderType_1818_; size_t v___x_1819_; size_t v___x_1820_; uint8_t v___x_1821_; 
v_binderType_1818_ = lean_ctor_get(v_a_1817_, 1);
v___x_1819_ = lean_ptr_addr(v_d_1804_);
v___x_1820_ = lean_ptr_addr(v_binderType_1818_);
v___x_1821_ = lean_usize_dec_eq(v___x_1819_, v___x_1820_);
if (v___x_1821_ == 0)
{
v_a_1810_ = v___x_1816_;
goto v___jp_1809_;
}
else
{
lean_object* v___x_1822_; lean_object* v___x_1823_; lean_object* v___x_1824_; 
lean_inc_ref(v_a_1817_);
v___x_1822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1822_, 0, v_a_1817_);
v___x_1823_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1823_, 0, v___x_1822_);
v___x_1824_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1824_, 0, v___x_1823_);
lean_ctor_set(v___x_1824_, 1, v___x_1815_);
return v___x_1824_;
}
}
else
{
v_a_1810_ = v___x_1816_;
goto v___jp_1809_;
}
}
v___jp_1809_:
{
size_t v___x_1811_; size_t v___x_1812_; 
v___x_1811_ = ((size_t)1ULL);
v___x_1812_ = lean_usize_add(v_i_1807_, v___x_1811_);
v_i_1807_ = v___x_1812_;
v_b_1808_ = v_a_1810_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___boxed(lean_object* v_d_1825_, lean_object* v_as_1826_, lean_object* v_sz_1827_, lean_object* v_i_1828_, lean_object* v_b_1829_){
_start:
{
size_t v_sz_boxed_1830_; size_t v_i_boxed_1831_; lean_object* v_res_1832_; 
v_sz_boxed_1830_ = lean_unbox_usize(v_sz_1827_);
lean_dec(v_sz_1827_);
v_i_boxed_1831_ = lean_unbox_usize(v_i_1828_);
lean_dec(v_i_1828_);
v_res_1832_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(v_d_1825_, v_as_1826_, v_sz_boxed_1830_, v_i_boxed_1831_, v_b_1829_);
lean_dec_ref(v_b_1829_);
lean_dec_ref(v_as_1826_);
lean_dec_ref(v_d_1825_);
return v_res_1832_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(lean_object* v_lams_1833_, lean_object* v_d_1834_){
_start:
{
lean_object* v___x_1835_; lean_object* v___x_1836_; size_t v_sz_1837_; size_t v___x_1838_; lean_object* v___x_1839_; lean_object* v_fst_1840_; 
v___x_1835_ = lean_box(0);
v___x_1836_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0));
v_sz_1837_ = lean_array_size(v_lams_1833_);
v___x_1838_ = ((size_t)0ULL);
v___x_1839_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(v_d_1834_, v_lams_1833_, v_sz_1837_, v___x_1838_, v___x_1836_);
v_fst_1840_ = lean_ctor_get(v___x_1839_, 0);
lean_inc(v_fst_1840_);
lean_dec_ref(v___x_1839_);
if (!lean_is_scalar(v_fst_1840_))
{
lean_object* v_val_1841_; 
v_val_1841_ = lean_ctor_get(v_fst_1840_, 0);
lean_inc(v_val_1841_);
lean_dec_ref_known(v_fst_1840_, 1);
return v_val_1841_;
}
else
{
return v___x_1835_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f___boxed(lean_object* v_lams_1842_, lean_object* v_d_1843_){
_start:
{
lean_object* v_res_1844_; 
v_res_1844_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(v_lams_1842_, v_d_1843_);
lean_dec_ref(v_d_1843_);
lean_dec_ref(v_lams_1842_);
return v_res_1844_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(lean_object* v_lams_u2082_1855_, lean_object* v_as_1856_, size_t v_sz_1857_, size_t v_i_1858_, lean_object* v_b_1859_, lean_object* v___y_1860_, lean_object* v___y_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_, lean_object* v___y_1869_){
_start:
{
lean_object* v_a_1872_; uint8_t v___x_1877_; 
v___x_1877_ = lean_usize_dec_lt(v_i_1858_, v_sz_1857_);
if (v___x_1877_ == 0)
{
uint8_t v_tag_1878_; 
v_tag_1878_ = 0;
struct lean_results_1 _res = {v_b_1859_, v_tag_1878_};
return _res;
}
else
{
lean_object* v___x_1879_; lean_object* v_a_1880_; 
v___x_1879_ = lean_box(0);
v_a_1880_ = lean_array_uget_borrowed(v_as_1856_, v_i_1858_);
if (lean_obj_tag(v_a_1880_) == 6)
{
lean_object* v_binderType_1881_; lean_object* v_body_1882_; lean_object* v___y_1883_; uint8_t v___y_1884_; 
v_binderType_1881_ = lean_ctor_get(v_a_1880_, 1);
v_body_1882_ = lean_ctor_get(v_a_1880_, 2);
lean_inc_ref(v_binderType_1881_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_binderType_1881_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
v___y_1883_ = _res.v0;
v___y_1884_ = _res.v1;
}
if (v___y_1884_ == 0)
{
lean_object* v___x_1885_; lean_object* v___x_1886_; lean_object* v___x_1887_; lean_object* v___x_1888_; lean_object* v___x_1889_; lean_object* v___x_1890_; lean_object* v___y_1891_; uint8_t v___y_1892_; 
v___x_1885_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__1));
v___x_1886_ = lean_box(0);
v___x_1887_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1887_, 0, v___y_1883_);
lean_ctor_set(v___x_1887_, 1, v___x_1886_);
lean_inc_ref(v___x_1887_);
v___x_1888_ = l_Lean_mkConst(v___x_1885_, v___x_1887_);
lean_inc_ref(v_binderType_1881_);
v___x_1889_ = l_Lean_Expr_app___override(v___x_1888_, v_binderType_1881_);
v___x_1890_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance_x3f(v___x_1889_, v___x_1890_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
v___y_1891_ = _res.v0;
v___y_1892_ = _res.v1;
}
if (v___y_1892_ == 0)
{
if (lean_obj_tag(v___y_1891_) == 1)
{
lean_object* v_val_1893_; lean_object* v___y_1895_; lean_object* v___y_1896_; lean_object* v___y_1897_; lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1900_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v___y_1903_; lean_object* v___y_1904_; uint8_t v___x_1930_; 
v_val_1893_ = lean_ctor_get(v___y_1891_, 0);
lean_inc(v_val_1893_);
lean_dec_ref_known(v___y_1891_, 1);
v___x_1930_ = l_Lean_Expr_hasLooseBVars(v_body_1882_);
if (v___x_1930_ == 0)
{
v___y_1895_ = v___y_1860_;
v___y_1896_ = v___y_1861_;
v___y_1897_ = v___y_1862_;
v___y_1898_ = v___y_1863_;
v___y_1899_ = v___y_1864_;
v___y_1900_ = v___y_1865_;
v___y_1901_ = v___y_1866_;
v___y_1902_ = v___y_1867_;
v___y_1903_ = v___y_1868_;
v___y_1904_ = v___y_1869_;
goto v___jp_1894_;
}
else
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; lean_object* v___y_1934_; uint8_t v___y_1935_; 
v___x_1931_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__5));
lean_inc_ref(v___x_1887_);
v___x_1932_ = l_Lean_mkConst(v___x_1931_, v___x_1887_);
lean_inc_ref(v_binderType_1881_);
v___x_1933_ = l_Lean_Expr_app___override(v___x_1932_, v_binderType_1881_);
{
struct lean_results_1 _res = l_Lean_Meta_synthInstance_x3f(v___x_1933_, v___x_1890_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
v___y_1934_ = _res.v0;
v___y_1935_ = _res.v1;
}
if (v___y_1935_ == 0)
{
if (!lean_is_scalar(v___y_1934_))
{
lean_dec_ref_known(v___y_1934_, 1);
v___y_1895_ = v___y_1860_;
v___y_1896_ = v___y_1861_;
v___y_1897_ = v___y_1862_;
v___y_1898_ = v___y_1863_;
v___y_1899_ = v___y_1864_;
v___y_1900_ = v___y_1865_;
v___y_1901_ = v___y_1866_;
v___y_1902_ = v___y_1867_;
v___y_1903_ = v___y_1868_;
v___y_1904_ = v___y_1869_;
goto v___jp_1894_;
}
else
{
lean_dec(v_val_1893_);
lean_dec_ref_known(v___x_1887_, 2);
v_a_1872_ = v___x_1879_;
goto v___jp_1871_;
}
}
else
{
uint8_t v_tag_1936_; 
lean_dec(v_val_1893_);
lean_dec_ref_known(v___x_1887_, 2);
v_tag_1936_ = 1;
struct lean_results_1 _res = {v___y_1934_, v_tag_1936_};
return _res;
}
}
v___jp_1894_:
{
lean_object* v___x_1905_; 
v___x_1905_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(v_lams_u2082_1855_, v_binderType_1881_);
if (lean_obj_tag(v___x_1905_) == 1)
{
lean_object* v_val_1906_; 
v_val_1906_ = lean_ctor_get(v___x_1905_, 0);
lean_inc(v_val_1906_);
lean_dec_ref_known(v___x_1905_, 1);
if (lean_obj_tag(v_val_1906_) == 6)
{
lean_object* v_body_1907_; lean_object* v___x_1908_; lean_object* v___x_1909_; lean_object* v___x_1910_; lean_object* v___y_1911_; uint8_t v___y_1912_; 
v_body_1907_ = lean_ctor_get(v_val_1906_, 2);
v___x_1908_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__3));
v___x_1909_ = l_Lean_mkConst(v___x_1908_, v___x_1887_);
lean_inc_ref(v_binderType_1881_);
v___x_1910_ = l_Lean_mkAppB(v___x_1909_, v_binderType_1881_, v_val_1893_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessLight___redArg(v___x_1910_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
v___y_1911_ = _res.v0;
v___y_1912_ = _res.v1;
}
if (v___y_1912_ == 0)
{
lean_object* v___x_1913_; lean_object* v___x_1914_; lean_object* v___x_1915_; 
v___x_1913_ = lean_expr_instantiate1(v_body_1882_, v___y_1911_);
v___x_1914_ = lean_expr_instantiate1(v_body_1907_, v___y_1911_);
lean_inc_ref(v_a_1880_);
v___x_1915_ = lean_grind_mk_eq_proof(v_a_1880_, v_val_1906_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
if (lean_ptr_tag(v___x_1915_) == 0)
{
lean_object* v_a_1916_; lean_object* v___y_1917_; uint8_t v___y_1918_; 
v_a_1916_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_a_1916_);
lean_dec_ref_known(v___x_1915_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkCongrFun(v_a_1916_, v___y_1911_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
v___y_1917_ = _res.v0;
v___y_1918_ = _res.v1;
}
if (v___y_1918_ == 0)
{
lean_object* v___y_1919_; uint8_t v___y_1920_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___x_1913_, v___x_1914_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
v___y_1919_ = _res.v0;
v___y_1920_ = _res.v1;
}
if (v___y_1920_ == 0)
{
lean_object* v___x_1921_; lean_object* v___x_1922_; lean_object* v___y_1923_; uint8_t v___y_1924_; 
v___x_1921_ = l_Lean_Meta_mkExpectedPropHint(v___y_1917_, v___y_1919_);
v___x_1922_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_pushNewFact(v___x_1921_, v___x_1922_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_);
v___y_1923_ = _res.v0;
v___y_1924_ = _res.v1;
}
if (v___y_1924_ == 0)
{
lean_dec(v___y_1923_);
v_a_1872_ = v___x_1879_;
goto v___jp_1871_;
}
else
{
struct lean_results_1 _res = {v___y_1923_, v___y_1924_};
return _res;
}
}
else
{
uint8_t v_tag_1925_; 
lean_dec(v___y_1917_);
v_tag_1925_ = 1;
struct lean_results_1 _res = {v___y_1919_, v_tag_1925_};
return _res;
}
}
else
{
uint8_t v_tag_1926_; 
lean_dec_ref(v___x_1914_);
lean_dec_ref(v___x_1913_);
v_tag_1926_ = 1;
struct lean_results_1 _res = {v___y_1917_, v_tag_1926_};
return _res;
}
}
else
{
lean_object* v_a_1927_; uint8_t v_tag_1928_; 
lean_dec_ref(v___x_1914_);
lean_dec_ref(v___x_1913_);
lean_dec(v___y_1911_);
v_a_1927_ = lean_ctor_get(v___x_1915_, 0);
lean_inc(v_a_1927_);
lean_dec_ref_known(v___x_1915_, 1);
v_tag_1928_ = 1;
struct lean_results_1 _res = {v_a_1927_, v_tag_1928_};
return _res;
}
}
else
{
uint8_t v_tag_1929_; 
lean_dec_ref_known(v_val_1906_, 3);
v_tag_1929_ = 1;
struct lean_results_1 _res = {v___y_1911_, v_tag_1929_};
return _res;
}
}
else
{
lean_dec(v_val_1906_);
lean_dec(v_val_1893_);
lean_dec_ref_known(v___x_1887_, 2);
v_a_1872_ = v___x_1879_;
goto v___jp_1871_;
}
}
else
{
lean_dec(v___x_1905_);
lean_dec(v_val_1893_);
lean_dec_ref_known(v___x_1887_, 2);
v_a_1872_ = v___x_1879_;
goto v___jp_1871_;
}
}
}
else
{
lean_dec(v___y_1891_);
lean_dec_ref_known(v___x_1887_, 2);
v_a_1872_ = v___x_1879_;
goto v___jp_1871_;
}
}
else
{
uint8_t v_tag_1937_; 
lean_dec_ref_known(v___x_1887_, 2);
v_tag_1937_ = 1;
struct lean_results_1 _res = {v___y_1891_, v_tag_1937_};
return _res;
}
}
else
{
uint8_t v_tag_1938_; 
v_tag_1938_ = 1;
struct lean_results_1 _res = {v___y_1883_, v_tag_1938_};
return _res;
}
}
else
{
v_a_1872_ = v___x_1879_;
goto v___jp_1871_;
}
}
v___jp_1871_:
{
size_t v___x_1873_; size_t v___x_1874_; 
v___x_1873_ = ((size_t)1ULL);
v___x_1874_ = lean_usize_add(v_i_1858_, v___x_1873_);
v_i_1858_ = v___x_1874_;
v_b_1859_ = v_a_1872_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___boxed(lean_object* v_lams_u2082_1939_, lean_object* v_as_1940_, lean_object* v_sz_1941_, lean_object* v_i_1942_, lean_object* v_b_1943_, lean_object* v___y_1944_, lean_object* v___y_1945_, lean_object* v___y_1946_, lean_object* v___y_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_){
_start:
{
size_t v_sz_boxed_1955_; size_t v_i_boxed_1956_; lean_object* v_res_1957_; 
v_sz_boxed_1955_ = lean_unbox_usize(v_sz_1941_);
lean_dec(v_sz_1941_);
v_i_boxed_1956_ = lean_unbox_usize(v_i_1942_);
lean_dec(v_i_1942_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(v_lams_u2082_1939_, v_as_1940_, v_sz_boxed_1955_, v_i_boxed_1956_, v_b_1943_, v___y_1944_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_);
v_res_1957_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1957_, 0, _res.v0);
}
lean_dec(v___y_1953_);
lean_dec_ref(v___y_1952_);
lean_dec(v___y_1951_);
lean_dec_ref(v___y_1950_);
lean_dec(v___y_1949_);
lean_dec_ref(v___y_1948_);
lean_dec(v___y_1947_);
lean_dec_ref(v___y_1946_);
lean_dec(v___y_1945_);
lean_dec(v___y_1944_);
lean_dec_ref(v_as_1940_);
lean_dec_ref(v_lams_u2082_1939_);
return v_res_1957_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(lean_object* v_lams_u2081_1958_, lean_object* v_lams_u2082_1959_, lean_object* v_a_1960_, lean_object* v_a_1961_, lean_object* v_a_1962_, lean_object* v_a_1963_, lean_object* v_a_1964_, lean_object* v_a_1965_, lean_object* v_a_1966_, lean_object* v_a_1967_, lean_object* v_a_1968_, lean_object* v_a_1969_){
_start:
{
lean_object* v___x_1974_; lean_object* v___x_1975_; uint8_t v___x_1976_; 
v___x_1974_ = lean_array_get_size(v_lams_u2081_1958_);
v___x_1975_ = lean_unsigned_to_nat(0u);
v___x_1976_ = lean_nat_dec_eq(v___x_1974_, v___x_1975_);
if (v___x_1976_ == 0)
{
lean_object* v___x_1977_; uint8_t v___x_1978_; 
v___x_1977_ = lean_array_get_size(v_lams_u2082_1959_);
v___x_1978_ = lean_nat_dec_eq(v___x_1977_, v___x_1975_);
if (v___x_1978_ == 0)
{
lean_object* v___x_1979_; size_t v_sz_1980_; size_t v___x_1981_; lean_object* v___y_1982_; uint8_t v___y_1983_; 
v___x_1979_ = lean_box(0);
v_sz_1980_ = lean_array_size(v_lams_u2081_1958_);
v___x_1981_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(v_lams_u2082_1959_, v_lams_u2081_1958_, v_sz_1980_, v___x_1981_, v___x_1979_, v_a_1960_, v_a_1961_, v_a_1962_, v_a_1963_, v_a_1964_, v_a_1965_, v_a_1966_, v_a_1967_, v_a_1968_, v_a_1969_);
v___y_1982_ = _res.v0;
v___y_1983_ = _res.v1;
}
if (v___y_1983_ == 0)
{
uint8_t v_tag_1984_; 
lean_dec(v___y_1982_);
v_tag_1984_ = 0;
struct lean_results_1 _res = {v___x_1979_, v_tag_1984_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_1982_, v___y_1983_};
return _res;
}
}
else
{
goto v___jp_1971_;
}
}
else
{
goto v___jp_1971_;
}
v___jp_1971_:
{
lean_object* v___x_1972_; uint8_t v_tag_1973_; 
v___x_1972_ = lean_box(0);
v_tag_1973_ = 0;
struct lean_results_1 _res = {v___x_1972_, v_tag_1973_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns___boxed(lean_object* v_lams_u2081_1985_, lean_object* v_lams_u2082_1986_, lean_object* v_a_1987_, lean_object* v_a_1988_, lean_object* v_a_1989_, lean_object* v_a_1990_, lean_object* v_a_1991_, lean_object* v_a_1992_, lean_object* v_a_1993_, lean_object* v_a_1994_, lean_object* v_a_1995_, lean_object* v_a_1996_, lean_object* v_a_1997_){
_start:
{
lean_object* v_res_1998_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(v_lams_u2081_1985_, v_lams_u2082_1986_, v_a_1987_, v_a_1988_, v_a_1989_, v_a_1990_, v_a_1991_, v_a_1992_, v_a_1993_, v_a_1994_, v_a_1995_, v_a_1996_);
v_res_1998_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1998_, 0, _res.v0);
}
lean_dec(v_a_1996_);
lean_dec_ref(v_a_1995_);
lean_dec(v_a_1994_);
lean_dec_ref(v_a_1993_);
lean_dec(v_a_1992_);
lean_dec_ref(v_a_1991_);
lean_dec(v_a_1990_);
lean_dec_ref(v_a_1989_);
lean_dec(v_a_1988_);
lean_dec(v_a_1987_);
lean_dec_ref(v_lams_u2082_1986_);
lean_dec_ref(v_lams_u2081_1985_);
return v_res_1998_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg(lean_object* v_x_1999_){
_start:
{
uint8_t v___x_2000_; 
v___x_2000_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_1999_);
return v___x_2000_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg___boxed(lean_object* v_x_2001_){
_start:
{
uint8_t v_res_2002_; lean_object* v_r_2003_; 
v_res_2002_ = l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg(v_x_2001_);
lean_dec_ref(v_x_2001_);
v_r_2003_ = lean_box(v_res_2002_);
return v_r_2003_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0(lean_object* v_00_u03b2_2004_, lean_object* v_x_2005_){
_start:
{
uint8_t v___x_2006_; 
v___x_2006_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2005_);
return v___x_2006_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___boxed(lean_object* v_00_u03b2_2007_, lean_object* v_x_2008_){
_start:
{
uint8_t v_res_2009_; lean_object* v_r_2010_; 
v_res_2009_ = l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0(v_00_u03b2_2007_, v_x_2008_);
lean_dec_ref(v_x_2008_);
v_r_2010_ = lean_box(v_res_2009_);
return v_r_2010_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(lean_object* v_xs_2011_, lean_object* v_v_2012_, lean_object* v_i_2013_){
_start:
{
lean_object* v___x_2014_; uint8_t v___x_2015_; 
v___x_2014_ = lean_array_get_size(v_xs_2011_);
v___x_2015_ = lean_nat_dec_lt(v_i_2013_, v___x_2014_);
if (v___x_2015_ == 0)
{
lean_object* v___x_2016_; 
lean_dec(v_i_2013_);
v___x_2016_ = lean_box(0);
return v___x_2016_;
}
else
{
lean_object* v___x_2017_; size_t v___x_2018_; size_t v___x_2019_; uint8_t v___x_2020_; 
v___x_2017_ = lean_array_fget_borrowed(v_xs_2011_, v_i_2013_);
v___x_2018_ = lean_ptr_addr(v___x_2017_);
v___x_2019_ = lean_ptr_addr(v_v_2012_);
v___x_2020_ = lean_usize_dec_eq(v___x_2018_, v___x_2019_);
if (v___x_2020_ == 0)
{
lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2021_ = lean_unsigned_to_nat(1u);
v___x_2022_ = lean_nat_add(v_i_2013_, v___x_2021_);
lean_dec(v_i_2013_);
v_i_2013_ = v___x_2022_;
goto _start;
}
else
{
lean_object* v___x_2024_; 
v___x_2024_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2024_, 0, v_i_2013_);
return v___x_2024_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8___boxed(lean_object* v_xs_2025_, lean_object* v_v_2026_, lean_object* v_i_2027_){
_start:
{
lean_object* v_res_2028_; 
v_res_2028_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(v_xs_2025_, v_v_2026_, v_i_2027_);
lean_dec_ref(v_v_2026_);
lean_dec_ref(v_xs_2025_);
return v_res_2028_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(lean_object* v_xs_2029_, lean_object* v_v_2030_){
_start:
{
lean_object* v___x_2031_; lean_object* v___x_2032_; 
v___x_2031_ = lean_unsigned_to_nat(0u);
v___x_2032_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(v_xs_2029_, v_v_2030_, v___x_2031_);
return v___x_2032_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5___boxed(lean_object* v_xs_2033_, lean_object* v_v_2034_){
_start:
{
lean_object* v_res_2035_; 
v_res_2035_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(v_xs_2033_, v_v_2034_);
lean_dec_ref(v_v_2034_);
lean_dec_ref(v_xs_2033_);
return v_res_2035_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(lean_object* v_x_2036_, size_t v_x_2037_, lean_object* v_x_2038_){
_start:
{
if (lean_ptr_tag(v_x_2036_) == 0)
{
lean_object* v_es_2039_; lean_object* v___x_2040_; size_t v___x_2041_; size_t v___x_2042_; lean_object* v_j_2043_; lean_object* v_entry_2044_; 
v_es_2039_ = lean_ctor_get(v_x_2036_, 0);
v___x_2040_ = lean_box(2);
v___x_2041_ = ((size_t)31ULL);
v___x_2042_ = lean_usize_land(v_x_2037_, v___x_2041_);
v_j_2043_ = lean_usize_to_nat(v___x_2042_);
v_entry_2044_ = lean_array_get(v___x_2040_, v_es_2039_, v_j_2043_);
switch(lean_obj_tag(v_entry_2044_))
{
case 0:
{
lean_object* v_key_2045_; size_t v___x_2046_; size_t v___x_2047_; uint8_t v___x_2048_; 
v_key_2045_ = lean_ctor_get(v_entry_2044_, 0);
lean_inc(v_key_2045_);
lean_dec_ref_known(v_entry_2044_, 2);
v___x_2046_ = lean_ptr_addr(v_x_2038_);
v___x_2047_ = lean_ptr_addr(v_key_2045_);
lean_dec(v_key_2045_);
v___x_2048_ = lean_usize_dec_eq(v___x_2046_, v___x_2047_);
if (v___x_2048_ == 0)
{
lean_dec(v_j_2043_);
return v_x_2036_;
}
else
{
lean_object* v___x_2050_; uint8_t v_isShared_2051_; uint8_t v_isSharedCheck_2056_; 
lean_inc_ref(v_es_2039_);
v_isSharedCheck_2056_ = !lean_is_exclusive(v_x_2036_);
if (v_isSharedCheck_2056_ == 0)
{
lean_object* v_unused_2057_; 
v_unused_2057_ = lean_ctor_get(v_x_2036_, 0);
lean_dec(v_unused_2057_);
v___x_2050_ = v_x_2036_;
v_isShared_2051_ = v_isSharedCheck_2056_;
goto v_resetjp_2049_;
}
else
{
lean_dec(v_x_2036_);
v___x_2050_ = lean_box(0);
v_isShared_2051_ = v_isSharedCheck_2056_;
goto v_resetjp_2049_;
}
v_resetjp_2049_:
{
lean_object* v___x_2052_; lean_object* v___x_2054_; 
v___x_2052_ = lean_array_set(v_es_2039_, v_j_2043_, v___x_2040_);
lean_dec(v_j_2043_);
if (v_isShared_2051_ == 0)
{
lean_ctor_set(v___x_2050_, 0, v___x_2052_);
v___x_2054_ = v___x_2050_;
goto v_reusejp_2053_;
}
else
{
lean_object* v_reuseFailAlloc_2055_; 
v_reuseFailAlloc_2055_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2055_, 0, v___x_2052_);
v___x_2054_ = v_reuseFailAlloc_2055_;
goto v_reusejp_2053_;
}
v_reusejp_2053_:
{
return v___x_2054_;
}
}
}
}
case 1:
{
lean_object* v___x_2059_; uint8_t v_isShared_2060_; uint8_t v_isSharedCheck_2092_; 
lean_inc_ref(v_es_2039_);
v_isSharedCheck_2092_ = !lean_is_exclusive(v_x_2036_);
if (v_isSharedCheck_2092_ == 0)
{
lean_object* v_unused_2093_; 
v_unused_2093_ = lean_ctor_get(v_x_2036_, 0);
lean_dec(v_unused_2093_);
v___x_2059_ = v_x_2036_;
v_isShared_2060_ = v_isSharedCheck_2092_;
goto v_resetjp_2058_;
}
else
{
lean_dec(v_x_2036_);
v___x_2059_ = lean_box(0);
v_isShared_2060_ = v_isSharedCheck_2092_;
goto v_resetjp_2058_;
}
v_resetjp_2058_:
{
lean_object* v_node_2061_; lean_object* v___x_2063_; uint8_t v_isShared_2064_; uint8_t v_isSharedCheck_2091_; 
v_node_2061_ = lean_ctor_get(v_entry_2044_, 0);
v_isSharedCheck_2091_ = !lean_is_exclusive(v_entry_2044_);
if (v_isSharedCheck_2091_ == 0)
{
v___x_2063_ = v_entry_2044_;
v_isShared_2064_ = v_isSharedCheck_2091_;
goto v_resetjp_2062_;
}
else
{
lean_inc(v_node_2061_);
lean_dec(v_entry_2044_);
v___x_2063_ = lean_box(0);
v_isShared_2064_ = v_isSharedCheck_2091_;
goto v_resetjp_2062_;
}
v_resetjp_2062_:
{
size_t v___x_2065_; lean_object* v_entries_2066_; size_t v___x_2067_; lean_object* v_newNode_2068_; lean_object* v___x_2069_; 
v___x_2065_ = ((size_t)5ULL);
v_entries_2066_ = lean_array_set(v_es_2039_, v_j_2043_, v___x_2040_);
v___x_2067_ = lean_usize_shift_right(v_x_2037_, v___x_2065_);
v_newNode_2068_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_node_2061_, v___x_2067_, v_x_2038_);
lean_inc_ref(v_newNode_2068_);
v___x_2069_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_2068_);
if (!lean_is_scalar(v___x_2069_))
{
lean_object* v_val_2077_; lean_object* v_fst_2078_; lean_object* v_snd_2079_; lean_object* v___x_2081_; uint8_t v_isShared_2082_; uint8_t v_isSharedCheck_2090_; 
lean_dec_ref(v_newNode_2068_);
lean_del_object(v___x_2063_);
v_val_2077_ = lean_ctor_get(v___x_2069_, 0);
lean_inc(v_val_2077_);
lean_dec_ref_known(v___x_2069_, 1);
v_fst_2078_ = lean_ctor_get(v_val_2077_, 0);
v_snd_2079_ = lean_ctor_get(v_val_2077_, 1);
v_isSharedCheck_2090_ = !lean_is_exclusive(v_val_2077_);
if (v_isSharedCheck_2090_ == 0)
{
v___x_2081_ = v_val_2077_;
v_isShared_2082_ = v_isSharedCheck_2090_;
goto v_resetjp_2080_;
}
else
{
lean_inc(v_snd_2079_);
lean_inc(v_fst_2078_);
lean_dec(v_val_2077_);
v___x_2081_ = lean_box(0);
v_isShared_2082_ = v_isSharedCheck_2090_;
goto v_resetjp_2080_;
}
v_resetjp_2080_:
{
lean_object* v___x_2084_; 
if (v_isShared_2082_ == 0)
{
v___x_2084_ = v___x_2081_;
goto v_reusejp_2083_;
}
else
{
lean_object* v_reuseFailAlloc_2089_; 
v_reuseFailAlloc_2089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2089_, 0, v_fst_2078_);
lean_ctor_set(v_reuseFailAlloc_2089_, 1, v_snd_2079_);
v___x_2084_ = v_reuseFailAlloc_2089_;
goto v_reusejp_2083_;
}
v_reusejp_2083_:
{
lean_object* v___x_2085_; lean_object* v___x_2087_; 
v___x_2085_ = lean_array_set(v_entries_2066_, v_j_2043_, v___x_2084_);
lean_dec(v_j_2043_);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 0, v___x_2085_);
v___x_2087_ = v___x_2059_;
goto v_reusejp_2086_;
}
else
{
lean_object* v_reuseFailAlloc_2088_; 
v_reuseFailAlloc_2088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2088_, 0, v___x_2085_);
v___x_2087_ = v_reuseFailAlloc_2088_;
goto v_reusejp_2086_;
}
v_reusejp_2086_:
{
return v___x_2087_;
}
}
}
}
else
{
lean_object* v___x_2071_; 
if (v_isShared_2064_ == 0)
{
lean_ctor_set(v___x_2063_, 0, v_newNode_2068_);
v___x_2071_ = v___x_2063_;
goto v_reusejp_2070_;
}
else
{
lean_object* v_reuseFailAlloc_2076_; 
v_reuseFailAlloc_2076_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2076_, 0, v_newNode_2068_);
v___x_2071_ = v_reuseFailAlloc_2076_;
goto v_reusejp_2070_;
}
v_reusejp_2070_:
{
lean_object* v___x_2072_; lean_object* v___x_2074_; 
v___x_2072_ = lean_array_set(v_entries_2066_, v_j_2043_, v___x_2071_);
lean_dec(v_j_2043_);
if (v_isShared_2060_ == 0)
{
lean_ctor_set(v___x_2059_, 0, v___x_2072_);
v___x_2074_ = v___x_2059_;
goto v_reusejp_2073_;
}
else
{
lean_object* v_reuseFailAlloc_2075_; 
v_reuseFailAlloc_2075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2075_, 0, v___x_2072_);
v___x_2074_ = v_reuseFailAlloc_2075_;
goto v_reusejp_2073_;
}
v_reusejp_2073_:
{
return v___x_2074_;
}
}
}
}
}
}
case 2:
{
lean_dec(v_j_2043_);
return v_x_2036_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2094_; lean_object* v_vs_2095_; lean_object* v___x_2097_; uint8_t v_isShared_2098_; uint8_t v_isSharedCheck_2109_; 
v_ks_2094_ = lean_ctor_get(v_x_2036_, 0);
v_vs_2095_ = lean_ctor_get(v_x_2036_, 1);
v_isSharedCheck_2109_ = !lean_is_exclusive(v_x_2036_);
if (v_isSharedCheck_2109_ == 0)
{
v___x_2097_ = v_x_2036_;
v_isShared_2098_ = v_isSharedCheck_2109_;
goto v_resetjp_2096_;
}
else
{
lean_inc(v_vs_2095_);
lean_inc(v_ks_2094_);
lean_dec(v_x_2036_);
v___x_2097_ = lean_box(0);
v_isShared_2098_ = v_isSharedCheck_2109_;
goto v_resetjp_2096_;
}
v_resetjp_2096_:
{
lean_object* v___x_2099_; 
v___x_2099_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(v_ks_2094_, v_x_2038_);
if (!lean_is_scalar(v___x_2099_))
{
lean_object* v_val_2103_; lean_object* v_keys_x27_2104_; lean_object* v_vals_x27_2105_; lean_object* v___x_2107_; 
v_val_2103_ = lean_ctor_get(v___x_2099_, 0);
lean_inc_n(v_val_2103_, 2);
lean_dec_ref_known(v___x_2099_, 1);
v_keys_x27_2104_ = l_Array_eraseIdx___redArg(v_ks_2094_, v_val_2103_);
v_vals_x27_2105_ = l_Array_eraseIdx___redArg(v_vs_2095_, v_val_2103_);
if (v_isShared_2098_ == 0)
{
lean_ctor_set(v___x_2097_, 1, v_vals_x27_2105_);
lean_ctor_set(v___x_2097_, 0, v_keys_x27_2104_);
v___x_2107_ = v___x_2097_;
goto v_reusejp_2106_;
}
else
{
lean_object* v_reuseFailAlloc_2108_; 
v_reuseFailAlloc_2108_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2108_, 0, v_keys_x27_2104_);
lean_ctor_set(v_reuseFailAlloc_2108_, 1, v_vals_x27_2105_);
v___x_2107_ = v_reuseFailAlloc_2108_;
goto v_reusejp_2106_;
}
v_reusejp_2106_:
{
return v___x_2107_;
}
}
else
{
lean_object* v___x_2101_; 
if (v_isShared_2098_ == 0)
{
v___x_2101_ = v___x_2097_;
goto v_reusejp_2100_;
}
else
{
lean_object* v_reuseFailAlloc_2102_; 
v_reuseFailAlloc_2102_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2102_, 0, v_ks_2094_);
lean_ctor_set(v_reuseFailAlloc_2102_, 1, v_vs_2095_);
v___x_2101_ = v_reuseFailAlloc_2102_;
goto v_reusejp_2100_;
}
v_reusejp_2100_:
{
return v___x_2101_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg___boxed(lean_object* v_x_2110_, lean_object* v_x_2111_, lean_object* v_x_2112_){
_start:
{
size_t v_x_17943__boxed_2113_; lean_object* v_res_2114_; 
v_x_17943__boxed_2113_ = lean_unbox_usize(v_x_2111_);
lean_dec(v_x_2111_);
v_res_2114_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2110_, v_x_17943__boxed_2113_, v_x_2112_);
lean_dec_ref(v_x_2112_);
return v_res_2114_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(lean_object* v_x_2115_, lean_object* v_x_2116_){
_start:
{
size_t v___x_2117_; size_t v___x_2118_; size_t v___x_2119_; uint64_t v___x_2120_; size_t v_h_2121_; lean_object* v___x_2122_; 
v___x_2117_ = lean_ptr_addr(v_x_2116_);
v___x_2118_ = ((size_t)3ULL);
v___x_2119_ = lean_usize_shift_right(v___x_2117_, v___x_2118_);
v___x_2120_ = lean_usize_to_uint64(v___x_2119_);
v_h_2121_ = lean_uint64_to_usize(v___x_2120_);
v___x_2122_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2115_, v_h_2121_, v_x_2116_);
return v___x_2122_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg___boxed(lean_object* v_x_2123_, lean_object* v_x_2124_){
_start:
{
lean_object* v_res_2125_; 
v_res_2125_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_x_2123_, v_x_2124_);
lean_dec_ref(v_x_2124_);
return v_res_2125_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(lean_object* v_as_2126_, lean_object* v___y_2127_, lean_object* v___y_2128_, lean_object* v___y_2129_, lean_object* v___y_2130_, lean_object* v___y_2131_, lean_object* v___y_2132_, lean_object* v___y_2133_, lean_object* v___y_2134_, lean_object* v___y_2135_, lean_object* v___y_2136_){
_start:
{
if (!lean_is_scalar(v_as_2126_))
{
lean_object* v_head_2140_; lean_object* v_tail_2141_; lean_object* v___y_2142_; uint8_t v___y_2143_; 
v_head_2140_ = lean_ctor_get(v_as_2126_, 0);
lean_inc(v_head_2140_);
v_tail_2141_ = lean_ctor_get(v_as_2126_, 1);
lean_inc(v_tail_2141_);
lean_dec_ref_known(v_as_2126_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_DelayedTheoremInstance_check(v_head_2140_, v___y_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_);
v___y_2142_ = _res.v0;
v___y_2143_ = _res.v1;
}
if (v___y_2143_ == 0)
{
lean_dec(v___y_2142_);
v_as_2126_ = v_tail_2141_;
goto _start;
}
else
{
lean_dec(v_tail_2141_);
struct lean_results_1 _res = {v___y_2142_, v___y_2143_};
return _res;
}
}
else
{
lean_object* v___x_2138_; uint8_t v_tag_2139_; 
v___x_2138_ = lean_box(0);
v_tag_2139_ = 0;
struct lean_results_1 _res = {v___x_2138_, v_tag_2139_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3___boxed(lean_object* v_as_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_, lean_object* v___y_2156_, lean_object* v___y_2157_){
_start:
{
lean_object* v_res_2158_; 
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(v_as_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_, v___y_2156_);
v_res_2158_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2158_, 0, _res.v0);
}
lean_dec(v___y_2156_);
lean_dec_ref(v___y_2155_);
lean_dec(v___y_2154_);
lean_dec_ref(v___y_2153_);
lean_dec(v___y_2152_);
lean_dec_ref(v___y_2151_);
lean_dec(v___y_2150_);
lean_dec_ref(v___y_2149_);
lean_dec(v___y_2148_);
lean_dec(v___y_2147_);
return v_res_2158_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_2159_, lean_object* v_vals_2160_, lean_object* v_k_2161_, lean_object* v_miss_2162_, size_t v_i_2163_){
_start:
{
size_t v___x_2164_; uint8_t v___x_2165_; 
v___x_2164_ = lean_array_size(v_keys_2159_);
v___x_2165_ = lean_usize_dec_lt(v_i_2163_, v___x_2164_);
if (v___x_2165_ == 0)
{
lean_inc(v_miss_2162_);
return v_miss_2162_;
}
else
{
lean_object* v_key_2166_; size_t v___x_2167_; size_t v___x_2168_; uint8_t v___x_2169_; 
v_key_2166_ = lean_array_uget_borrowed(v_keys_2159_, v_i_2163_);
v___x_2167_ = lean_ptr_addr(v_k_2161_);
v___x_2168_ = lean_ptr_addr(v_key_2166_);
v___x_2169_ = lean_usize_dec_eq(v___x_2167_, v___x_2168_);
if (v___x_2169_ == 0)
{
size_t v___x_2170_; size_t v___x_2171_; 
v___x_2170_ = ((size_t)1ULL);
v___x_2171_ = lean_usize_add(v_i_2163_, v___x_2170_);
v_i_2163_ = v___x_2171_;
goto _start;
}
else
{
lean_object* v___x_2173_; lean_object* v___x_2174_; 
v___x_2173_ = lean_array_uget_borrowed(v_vals_2160_, v_i_2163_);
lean_inc(v___x_2173_);
v___x_2174_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2174_, 0, v___x_2173_);
return v___x_2174_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_2175_, lean_object* v_vals_2176_, lean_object* v_k_2177_, lean_object* v_miss_2178_, lean_object* v_i_2179_){
_start:
{
size_t v_i_boxed_2180_; lean_object* v_res_2181_; 
v_i_boxed_2180_ = lean_unbox_usize(v_i_2179_);
lean_dec(v_i_2179_);
v_res_2181_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_keys_2175_, v_vals_2176_, v_k_2177_, v_miss_2178_, v_i_boxed_2180_);
lean_dec(v_miss_2178_);
lean_dec_ref(v_k_2177_);
lean_dec_ref(v_vals_2176_);
lean_dec_ref(v_keys_2175_);
return v_res_2181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(lean_object* v_x_2182_, size_t v_x_2183_, lean_object* v_x_2184_){
_start:
{
if (lean_ptr_tag(v_x_2182_) == 0)
{
lean_object* v_es_2185_; lean_object* v___x_2186_; size_t v___x_2187_; size_t v___x_2188_; lean_object* v_j_2189_; lean_object* v___x_2190_; 
v_es_2185_ = lean_ctor_get(v_x_2182_, 0);
v___x_2186_ = lean_box(2);
v___x_2187_ = ((size_t)31ULL);
v___x_2188_ = lean_usize_land(v_x_2183_, v___x_2187_);
v_j_2189_ = lean_usize_to_nat(v___x_2188_);
v___x_2190_ = lean_array_get_borrowed(v___x_2186_, v_es_2185_, v_j_2189_);
lean_dec(v_j_2189_);
switch(lean_obj_tag(v___x_2190_))
{
case 0:
{
lean_object* v_key_2191_; lean_object* v_val_2192_; size_t v___x_2193_; size_t v___x_2194_; uint8_t v___x_2195_; 
v_key_2191_ = lean_ctor_get(v___x_2190_, 0);
v_val_2192_ = lean_ctor_get(v___x_2190_, 1);
v___x_2193_ = lean_ptr_addr(v_x_2184_);
v___x_2194_ = lean_ptr_addr(v_key_2191_);
v___x_2195_ = lean_usize_dec_eq(v___x_2193_, v___x_2194_);
if (v___x_2195_ == 0)
{
lean_object* v___x_2196_; 
v___x_2196_ = lean_box(0);
return v___x_2196_;
}
else
{
lean_object* v___x_2197_; 
lean_inc(v_val_2192_);
v___x_2197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2197_, 0, v_val_2192_);
return v___x_2197_;
}
}
case 1:
{
lean_object* v_node_2198_; size_t v___x_2199_; size_t v___x_2200_; 
v_node_2198_ = lean_ctor_get(v___x_2190_, 0);
v___x_2199_ = ((size_t)5ULL);
v___x_2200_ = lean_usize_shift_right(v_x_2183_, v___x_2199_);
v_x_2182_ = v_node_2198_;
v_x_2183_ = v___x_2200_;
goto _start;
}
case 2:
{
lean_object* v___x_2202_; 
v___x_2202_ = lean_box(0);
return v___x_2202_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2203_; lean_object* v_vs_2204_; lean_object* v___x_2205_; size_t v_i_2206_; lean_object* v___x_2207_; 
v_ks_2203_ = lean_ctor_get(v_x_2182_, 0);
v_vs_2204_ = lean_ctor_get(v_x_2182_, 1);
v___x_2205_ = lean_box(0);
v_i_2206_ = ((size_t)0ULL);
v___x_2207_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_ks_2203_, v_vs_2204_, v_x_2184_, v___x_2205_, v_i_2206_);
return v___x_2207_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg___boxed(lean_object* v_x_2208_, lean_object* v_x_2209_, lean_object* v_x_2210_){
_start:
{
size_t v_x_18173__boxed_2211_; lean_object* v_res_2212_; 
v_x_18173__boxed_2211_ = lean_unbox_usize(v_x_2209_);
lean_dec(v_x_2209_);
v_res_2212_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2208_, v_x_18173__boxed_2211_, v_x_2210_);
lean_dec_ref(v_x_2210_);
lean_dec_ref(v_x_2208_);
return v_res_2212_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(lean_object* v_x_2213_, lean_object* v_x_2214_){
_start:
{
size_t v___x_2215_; size_t v___x_2216_; size_t v___x_2217_; uint64_t v___x_2218_; size_t v___x_2219_; lean_object* v___x_2220_; 
v___x_2215_ = lean_ptr_addr(v_x_2214_);
v___x_2216_ = ((size_t)3ULL);
v___x_2217_ = lean_usize_shift_right(v___x_2215_, v___x_2216_);
v___x_2218_ = lean_usize_to_uint64(v___x_2217_);
v___x_2219_ = lean_uint64_to_usize(v___x_2218_);
v___x_2220_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2213_, v___x_2219_, v_x_2214_);
return v___x_2220_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg___boxed(lean_object* v_x_2221_, lean_object* v_x_2222_){
_start:
{
lean_object* v_res_2223_; 
v_res_2223_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_x_2221_, v_x_2222_);
lean_dec_ref(v_x_2222_);
lean_dec_ref(v_x_2221_);
return v_res_2223_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(lean_object* v_as_x27_2224_, lean_object* v_b_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_, lean_object* v___y_2233_, lean_object* v___y_2234_, lean_object* v___y_2235_){
_start:
{
if (!lean_is_scalar(v_as_x27_2224_))
{
lean_object* v_head_2238_; lean_object* v_tail_2239_; lean_object* v___x_2240_; lean_object* v___x_2241_; lean_object* v_toGoalState_2242_; lean_object* v_ematch_2243_; lean_object* v_delayedThmInsts_2244_; lean_object* v___x_2245_; 
v_head_2238_ = lean_ctor_get(v_as_x27_2224_, 0);
v_tail_2239_ = lean_ctor_get(v_as_x27_2224_, 1);
v___x_2240_ = lean_box(0);
v___x_2241_ = lean_st_ref_get(v___y_2226_);
v_toGoalState_2242_ = lean_ctor_get(v___x_2241_, 0);
lean_inc_ref(v_toGoalState_2242_);
lean_dec(v___x_2241_);
v_ematch_2243_ = lean_ctor_get(v_toGoalState_2242_, 14);
lean_inc_ref(v_ematch_2243_);
lean_dec_ref(v_toGoalState_2242_);
v_delayedThmInsts_2244_ = lean_ctor_get(v_ematch_2243_, 10);
lean_inc_ref(v_delayedThmInsts_2244_);
lean_dec_ref(v_ematch_2243_);
v___x_2245_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_delayedThmInsts_2244_, v_head_2238_);
lean_dec_ref(v_delayedThmInsts_2244_);
if (lean_obj_tag(v___x_2245_) == 1)
{
lean_object* v_val_2246_; lean_object* v___x_2247_; lean_object* v_toGoalState_2248_; lean_object* v_ematch_2249_; lean_object* v_mvarId_2250_; lean_object* v___x_2252_; uint8_t v_isShared_2253_; uint8_t v_isSharedCheck_2312_; 
v_val_2246_ = lean_ctor_get(v___x_2245_, 0);
lean_inc(v_val_2246_);
lean_dec_ref_known(v___x_2245_, 1);
v___x_2247_ = lean_st_ref_take(v___y_2226_);
v_toGoalState_2248_ = lean_ctor_get(v___x_2247_, 0);
lean_inc_ref(v_toGoalState_2248_);
v_ematch_2249_ = lean_ctor_get(v_toGoalState_2248_, 14);
lean_inc_ref(v_ematch_2249_);
v_mvarId_2250_ = lean_ctor_get(v___x_2247_, 1);
v_isSharedCheck_2312_ = !lean_is_exclusive(v___x_2247_);
if (v_isSharedCheck_2312_ == 0)
{
lean_object* v_unused_2313_; 
v_unused_2313_ = lean_ctor_get(v___x_2247_, 0);
lean_dec(v_unused_2313_);
v___x_2252_ = v___x_2247_;
v_isShared_2253_ = v_isSharedCheck_2312_;
goto v_resetjp_2251_;
}
else
{
lean_inc(v_mvarId_2250_);
lean_dec(v___x_2247_);
v___x_2252_ = lean_box(0);
v_isShared_2253_ = v_isSharedCheck_2312_;
goto v_resetjp_2251_;
}
v_resetjp_2251_:
{
lean_object* v_nextDeclIdx_2254_; lean_object* v_enodeMap_2255_; lean_object* v_exprs_2256_; lean_object* v_parents_2257_; lean_object* v_congrTable_2258_; lean_object* v_appMap_2259_; lean_object* v_indicesFound_2260_; lean_object* v_toProcess_2261_; lean_object* v_internalizing_2262_; uint8_t v_inconsistent_2263_; lean_object* v_nextIdx_2264_; lean_object* v_newRawFacts_2265_; lean_object* v_facts_2266_; lean_object* v_extThms_2267_; lean_object* v_numExtInstances_2268_; lean_object* v_inj_2269_; lean_object* v_split_2270_; lean_object* v_clean_2271_; lean_object* v_sstates_2272_; lean_object* v_goalStack_2273_; uint64_t v_introBase_2274_; lean_object* v_numIntros_2275_; lean_object* v_relevance_2276_; lean_object* v___x_2278_; uint8_t v_isShared_2279_; uint8_t v_isSharedCheck_2310_; 
v_nextDeclIdx_2254_ = lean_ctor_get(v_toGoalState_2248_, 0);
v_enodeMap_2255_ = lean_ctor_get(v_toGoalState_2248_, 1);
v_exprs_2256_ = lean_ctor_get(v_toGoalState_2248_, 2);
v_parents_2257_ = lean_ctor_get(v_toGoalState_2248_, 3);
v_congrTable_2258_ = lean_ctor_get(v_toGoalState_2248_, 4);
v_appMap_2259_ = lean_ctor_get(v_toGoalState_2248_, 5);
v_indicesFound_2260_ = lean_ctor_get(v_toGoalState_2248_, 6);
v_toProcess_2261_ = lean_ctor_get(v_toGoalState_2248_, 7);
v_internalizing_2262_ = lean_ctor_get(v_toGoalState_2248_, 8);
v_inconsistent_2263_ = lean_ctor_get_uint8(v_toGoalState_2248_, sizeof(void*)*22 + 8);
v_nextIdx_2264_ = lean_ctor_get(v_toGoalState_2248_, 9);
v_newRawFacts_2265_ = lean_ctor_get(v_toGoalState_2248_, 10);
v_facts_2266_ = lean_ctor_get(v_toGoalState_2248_, 11);
v_extThms_2267_ = lean_ctor_get(v_toGoalState_2248_, 12);
v_numExtInstances_2268_ = lean_ctor_get(v_toGoalState_2248_, 13);
v_inj_2269_ = lean_ctor_get(v_toGoalState_2248_, 15);
v_split_2270_ = lean_ctor_get(v_toGoalState_2248_, 16);
v_clean_2271_ = lean_ctor_get(v_toGoalState_2248_, 17);
v_sstates_2272_ = lean_ctor_get(v_toGoalState_2248_, 18);
v_goalStack_2273_ = lean_ctor_get(v_toGoalState_2248_, 19);
v_introBase_2274_ = lean_ctor_get_uint64(v_toGoalState_2248_, sizeof(void*)*22);
v_numIntros_2275_ = lean_ctor_get(v_toGoalState_2248_, 20);
v_relevance_2276_ = lean_ctor_get(v_toGoalState_2248_, 21);
v_isSharedCheck_2310_ = !lean_is_exclusive(v_toGoalState_2248_);
if (v_isSharedCheck_2310_ == 0)
{
lean_object* v_unused_2311_; 
v_unused_2311_ = lean_ctor_get(v_toGoalState_2248_, 14);
lean_dec(v_unused_2311_);
v___x_2278_ = v_toGoalState_2248_;
v_isShared_2279_ = v_isSharedCheck_2310_;
goto v_resetjp_2277_;
}
else
{
lean_inc(v_relevance_2276_);
lean_inc(v_numIntros_2275_);
lean_inc(v_goalStack_2273_);
lean_inc(v_sstates_2272_);
lean_inc(v_clean_2271_);
lean_inc(v_split_2270_);
lean_inc(v_inj_2269_);
lean_inc(v_numExtInstances_2268_);
lean_inc(v_extThms_2267_);
lean_inc(v_facts_2266_);
lean_inc(v_newRawFacts_2265_);
lean_inc(v_nextIdx_2264_);
lean_inc(v_internalizing_2262_);
lean_inc(v_toProcess_2261_);
lean_inc(v_indicesFound_2260_);
lean_inc(v_appMap_2259_);
lean_inc(v_congrTable_2258_);
lean_inc(v_parents_2257_);
lean_inc(v_exprs_2256_);
lean_inc(v_enodeMap_2255_);
lean_inc(v_nextDeclIdx_2254_);
lean_dec(v_toGoalState_2248_);
v___x_2278_ = lean_box(0);
v_isShared_2279_ = v_isSharedCheck_2310_;
goto v_resetjp_2277_;
}
v_resetjp_2277_:
{
lean_object* v_thmMap_2280_; lean_object* v_gmt_2281_; lean_object* v_thms_2282_; lean_object* v_newThms_2283_; lean_object* v_numInstances_2284_; lean_object* v_numDelayedInstances_2285_; lean_object* v_num_2286_; lean_object* v_preInstances_2287_; lean_object* v_nextThmIdx_2288_; lean_object* v_matchEqNames_2289_; lean_object* v_delayedThmInsts_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2309_; 
v_thmMap_2280_ = lean_ctor_get(v_ematch_2249_, 0);
v_gmt_2281_ = lean_ctor_get(v_ematch_2249_, 1);
v_thms_2282_ = lean_ctor_get(v_ematch_2249_, 2);
v_newThms_2283_ = lean_ctor_get(v_ematch_2249_, 3);
v_numInstances_2284_ = lean_ctor_get(v_ematch_2249_, 4);
v_numDelayedInstances_2285_ = lean_ctor_get(v_ematch_2249_, 5);
v_num_2286_ = lean_ctor_get(v_ematch_2249_, 6);
v_preInstances_2287_ = lean_ctor_get(v_ematch_2249_, 7);
v_nextThmIdx_2288_ = lean_ctor_get(v_ematch_2249_, 8);
v_matchEqNames_2289_ = lean_ctor_get(v_ematch_2249_, 9);
v_delayedThmInsts_2290_ = lean_ctor_get(v_ematch_2249_, 10);
v_isSharedCheck_2309_ = !lean_is_exclusive(v_ematch_2249_);
if (v_isSharedCheck_2309_ == 0)
{
v___x_2292_ = v_ematch_2249_;
v_isShared_2293_ = v_isSharedCheck_2309_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_delayedThmInsts_2290_);
lean_inc(v_matchEqNames_2289_);
lean_inc(v_nextThmIdx_2288_);
lean_inc(v_preInstances_2287_);
lean_inc(v_num_2286_);
lean_inc(v_numDelayedInstances_2285_);
lean_inc(v_numInstances_2284_);
lean_inc(v_newThms_2283_);
lean_inc(v_thms_2282_);
lean_inc(v_gmt_2281_);
lean_inc(v_thmMap_2280_);
lean_dec(v_ematch_2249_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2309_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
lean_object* v___x_2294_; lean_object* v___x_2296_; 
v___x_2294_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_delayedThmInsts_2290_, v_head_2238_);
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 10, v___x_2294_);
v___x_2296_ = v___x_2292_;
goto v_reusejp_2295_;
}
else
{
lean_object* v_reuseFailAlloc_2308_; 
v_reuseFailAlloc_2308_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2308_, 0, v_thmMap_2280_);
lean_ctor_set(v_reuseFailAlloc_2308_, 1, v_gmt_2281_);
lean_ctor_set(v_reuseFailAlloc_2308_, 2, v_thms_2282_);
lean_ctor_set(v_reuseFailAlloc_2308_, 3, v_newThms_2283_);
lean_ctor_set(v_reuseFailAlloc_2308_, 4, v_numInstances_2284_);
lean_ctor_set(v_reuseFailAlloc_2308_, 5, v_numDelayedInstances_2285_);
lean_ctor_set(v_reuseFailAlloc_2308_, 6, v_num_2286_);
lean_ctor_set(v_reuseFailAlloc_2308_, 7, v_preInstances_2287_);
lean_ctor_set(v_reuseFailAlloc_2308_, 8, v_nextThmIdx_2288_);
lean_ctor_set(v_reuseFailAlloc_2308_, 9, v_matchEqNames_2289_);
lean_ctor_set(v_reuseFailAlloc_2308_, 10, v___x_2294_);
v___x_2296_ = v_reuseFailAlloc_2308_;
goto v_reusejp_2295_;
}
v_reusejp_2295_:
{
lean_object* v___x_2298_; 
if (v_isShared_2279_ == 0)
{
lean_ctor_set(v___x_2278_, 14, v___x_2296_);
v___x_2298_ = v___x_2278_;
goto v_reusejp_2297_;
}
else
{
lean_object* v_reuseFailAlloc_2307_; 
v_reuseFailAlloc_2307_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_2307_, 0, v_nextDeclIdx_2254_);
lean_ctor_set(v_reuseFailAlloc_2307_, 1, v_enodeMap_2255_);
lean_ctor_set(v_reuseFailAlloc_2307_, 2, v_exprs_2256_);
lean_ctor_set(v_reuseFailAlloc_2307_, 3, v_parents_2257_);
lean_ctor_set(v_reuseFailAlloc_2307_, 4, v_congrTable_2258_);
lean_ctor_set(v_reuseFailAlloc_2307_, 5, v_appMap_2259_);
lean_ctor_set(v_reuseFailAlloc_2307_, 6, v_indicesFound_2260_);
lean_ctor_set(v_reuseFailAlloc_2307_, 7, v_toProcess_2261_);
lean_ctor_set(v_reuseFailAlloc_2307_, 8, v_internalizing_2262_);
lean_ctor_set(v_reuseFailAlloc_2307_, 9, v_nextIdx_2264_);
lean_ctor_set(v_reuseFailAlloc_2307_, 10, v_newRawFacts_2265_);
lean_ctor_set(v_reuseFailAlloc_2307_, 11, v_facts_2266_);
lean_ctor_set(v_reuseFailAlloc_2307_, 12, v_extThms_2267_);
lean_ctor_set(v_reuseFailAlloc_2307_, 13, v_numExtInstances_2268_);
lean_ctor_set(v_reuseFailAlloc_2307_, 14, v___x_2296_);
lean_ctor_set(v_reuseFailAlloc_2307_, 15, v_inj_2269_);
lean_ctor_set(v_reuseFailAlloc_2307_, 16, v_split_2270_);
lean_ctor_set(v_reuseFailAlloc_2307_, 17, v_clean_2271_);
lean_ctor_set(v_reuseFailAlloc_2307_, 18, v_sstates_2272_);
lean_ctor_set(v_reuseFailAlloc_2307_, 19, v_goalStack_2273_);
lean_ctor_set(v_reuseFailAlloc_2307_, 20, v_numIntros_2275_);
lean_ctor_set(v_reuseFailAlloc_2307_, 21, v_relevance_2276_);
lean_ctor_set_uint8(v_reuseFailAlloc_2307_, sizeof(void*)*22 + 8, v_inconsistent_2263_);
lean_ctor_set_uint64(v_reuseFailAlloc_2307_, sizeof(void*)*22, v_introBase_2274_);
v___x_2298_ = v_reuseFailAlloc_2307_;
goto v_reusejp_2297_;
}
v_reusejp_2297_:
{
lean_object* v___x_2300_; 
if (v_isShared_2253_ == 0)
{
lean_ctor_set(v___x_2252_, 0, v___x_2298_);
v___x_2300_ = v___x_2252_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2306_; 
v_reuseFailAlloc_2306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2306_, 0, v___x_2298_);
lean_ctor_set(v_reuseFailAlloc_2306_, 1, v_mvarId_2250_);
v___x_2300_ = v_reuseFailAlloc_2306_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
lean_object* v___x_2301_; lean_object* v___y_2302_; uint8_t v___y_2303_; 
v___x_2301_ = lean_st_ref_put(v___y_2226_, v___x_2300_);
{
struct lean_results_1 _res = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(v_val_2246_, v___y_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_, v___y_2233_, v___y_2234_, v___y_2235_);
v___y_2302_ = _res.v0;
v___y_2303_ = _res.v1;
}
if (v___y_2303_ == 0)
{
lean_dec(v___y_2302_);
v_as_x27_2224_ = v_tail_2239_;
v_b_2225_ = v___x_2240_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_2302_, v___y_2303_};
return _res;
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
lean_dec(v___x_2245_);
v_as_x27_2224_ = v_tail_2239_;
v_b_2225_ = v___x_2240_;
goto _start;
}
}
else
{
uint8_t v_tag_2237_; 
v_tag_2237_ = 0;
struct lean_results_1 _res = {v_b_2225_, v_tag_2237_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg___boxed(lean_object* v_as_x27_2316_, lean_object* v_b_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_, lean_object* v___y_2322_, lean_object* v___y_2323_, lean_object* v___y_2324_, lean_object* v___y_2325_, lean_object* v___y_2326_, lean_object* v___y_2327_, lean_object* v___y_2328_){
_start:
{
lean_object* v_res_2329_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_as_x27_2316_, v_b_2317_, v___y_2318_, v___y_2319_, v___y_2320_, v___y_2321_, v___y_2322_, v___y_2323_, v___y_2324_, v___y_2325_, v___y_2326_, v___y_2327_);
v_res_2329_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2329_, 0, _res.v0);
}
lean_dec(v___y_2327_);
lean_dec_ref(v___y_2326_);
lean_dec(v___y_2325_);
lean_dec_ref(v___y_2324_);
lean_dec(v___y_2323_);
lean_dec_ref(v___y_2322_);
lean_dec(v___y_2321_);
lean_dec_ref(v___y_2320_);
lean_dec(v___y_2319_);
lean_dec(v___y_2318_);
lean_dec(v_as_x27_2316_);
return v_res_2329_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(lean_object* v_toPropagateDown_2330_, lean_object* v_a_2331_, lean_object* v_a_2332_, lean_object* v_a_2333_, lean_object* v_a_2334_, lean_object* v_a_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_){
_start:
{
lean_object* v___y_2342_; uint8_t v___y_2343_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_2331_);
v___y_2342_ = _res.v0;
v___y_2343_ = _res.v1;
}
if (v___y_2343_ == 0)
{
uint8_t v___x_2344_; 
v___x_2344_ = lean_unbox(v___y_2342_);
lean_dec(v___y_2342_);
if (v___x_2344_ == 0)
{
lean_object* v___x_2345_; lean_object* v_toGoalState_2346_; lean_object* v_ematch_2347_; lean_object* v_delayedThmInsts_2348_; uint8_t v___x_2349_; 
v___x_2345_ = lean_st_ref_get(v_a_2331_);
v_toGoalState_2346_ = lean_ctor_get(v___x_2345_, 0);
lean_inc_ref(v_toGoalState_2346_);
lean_dec(v___x_2345_);
v_ematch_2347_ = lean_ctor_get(v_toGoalState_2346_, 14);
lean_inc_ref(v_ematch_2347_);
lean_dec_ref(v_toGoalState_2346_);
v_delayedThmInsts_2348_ = lean_ctor_get(v_ematch_2347_, 10);
lean_inc_ref(v_delayedThmInsts_2348_);
lean_dec_ref(v_ematch_2347_);
v___x_2349_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_delayedThmInsts_2348_);
lean_dec_ref(v_delayedThmInsts_2348_);
if (v___x_2349_ == 0)
{
lean_object* v___x_2350_; lean_object* v___y_2351_; uint8_t v___y_2352_; 
v___x_2350_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_toPropagateDown_2330_, v___x_2350_, v_a_2331_, v_a_2332_, v_a_2333_, v_a_2334_, v_a_2335_, v_a_2336_, v_a_2337_, v_a_2338_, v_a_2339_, v_a_2340_);
v___y_2351_ = _res.v0;
v___y_2352_ = _res.v1;
}
if (v___y_2352_ == 0)
{
uint8_t v_tag_2353_; 
lean_dec(v___y_2351_);
v_tag_2353_ = 0;
struct lean_results_1 _res = {v___x_2350_, v_tag_2353_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_2351_, v___y_2352_};
return _res;
}
}
else
{
lean_object* v___x_2354_; uint8_t v_tag_2355_; 
v___x_2354_ = lean_box(0);
v_tag_2355_ = 0;
struct lean_results_1 _res = {v___x_2354_, v_tag_2355_};
return _res;
}
}
else
{
lean_object* v___x_2356_; uint8_t v_tag_2357_; 
v___x_2356_ = lean_box(0);
v_tag_2357_ = 0;
struct lean_results_1 _res = {v___x_2356_, v_tag_2357_};
return _res;
}
}
else
{
uint8_t v_tag_2358_; 
v_tag_2358_ = 1;
struct lean_results_1 _res = {v___y_2342_, v_tag_2358_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts___boxed(lean_object* v_toPropagateDown_2359_, lean_object* v_a_2360_, lean_object* v_a_2361_, lean_object* v_a_2362_, lean_object* v_a_2363_, lean_object* v_a_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_){
_start:
{
lean_object* v_res_2371_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(v_toPropagateDown_2359_, v_a_2360_, v_a_2361_, v_a_2362_, v_a_2363_, v_a_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_);
v_res_2371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2371_, 0, _res.v0);
}
lean_dec(v_a_2369_);
lean_dec_ref(v_a_2368_);
lean_dec(v_a_2367_);
lean_dec_ref(v_a_2366_);
lean_dec(v_a_2365_);
lean_dec_ref(v_a_2364_);
lean_dec(v_a_2363_);
lean_dec_ref(v_a_2362_);
lean_dec(v_a_2361_);
lean_dec(v_a_2360_);
lean_dec(v_toPropagateDown_2359_);
return v_res_2371_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1(lean_object* v_00_u03b2_2372_, lean_object* v_x_2373_, lean_object* v_x_2374_){
_start:
{
lean_object* v___x_2375_; 
v___x_2375_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_x_2373_, v_x_2374_);
return v___x_2375_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___boxed(lean_object* v_00_u03b2_2376_, lean_object* v_x_2377_, lean_object* v_x_2378_){
_start:
{
lean_object* v_res_2379_; 
v_res_2379_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1(v_00_u03b2_2376_, v_x_2377_, v_x_2378_);
lean_dec_ref(v_x_2378_);
lean_dec_ref(v_x_2377_);
return v_res_2379_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2(lean_object* v_00_u03b2_2380_, lean_object* v_x_2381_, lean_object* v_x_2382_){
_start:
{
lean_object* v___x_2383_; 
v___x_2383_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_x_2381_, v_x_2382_);
return v___x_2383_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___boxed(lean_object* v_00_u03b2_2384_, lean_object* v_x_2385_, lean_object* v_x_2386_){
_start:
{
lean_object* v_res_2387_; 
v_res_2387_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2(v_00_u03b2_2384_, v_x_2385_, v_x_2386_);
lean_dec_ref(v_x_2386_);
return v_res_2387_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4(lean_object* v_as_2388_, lean_object* v_as_x27_2389_, lean_object* v_b_2390_, lean_object* v_a_2391_, lean_object* v___y_2392_, lean_object* v___y_2393_, lean_object* v___y_2394_, lean_object* v___y_2395_, lean_object* v___y_2396_, lean_object* v___y_2397_, lean_object* v___y_2398_, lean_object* v___y_2399_, lean_object* v___y_2400_, lean_object* v___y_2401_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_as_x27_2389_, v_b_2390_, v___y_2392_, v___y_2393_, v___y_2394_, v___y_2395_, v___y_2396_, v___y_2397_, v___y_2398_, v___y_2399_, v___y_2400_, v___y_2401_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___boxed(lean_object* v_as_2405_, lean_object* v_as_x27_2406_, lean_object* v_b_2407_, lean_object* v_a_2408_, lean_object* v___y_2409_, lean_object* v___y_2410_, lean_object* v___y_2411_, lean_object* v___y_2412_, lean_object* v___y_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_){
_start:
{
lean_object* v_res_2420_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4(v_as_2405_, v_as_x27_2406_, v_b_2407_, v_a_2408_, v___y_2409_, v___y_2410_, v___y_2411_, v___y_2412_, v___y_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_);
v_res_2420_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2420_, 0, _res.v0);
}
lean_dec(v___y_2418_);
lean_dec_ref(v___y_2417_);
lean_dec(v___y_2416_);
lean_dec_ref(v___y_2415_);
lean_dec(v___y_2414_);
lean_dec_ref(v___y_2413_);
lean_dec(v___y_2412_);
lean_dec_ref(v___y_2411_);
lean_dec(v___y_2410_);
lean_dec(v___y_2409_);
lean_dec(v_as_x27_2406_);
lean_dec(v_as_2405_);
return v_res_2420_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1(lean_object* v_00_u03b2_2421_, lean_object* v_x_2422_, size_t v_x_2423_, lean_object* v_x_2424_){
_start:
{
lean_object* v___x_2425_; 
v___x_2425_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2422_, v_x_2423_, v_x_2424_);
return v___x_2425_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2426_, lean_object* v_x_2427_, lean_object* v_x_2428_, lean_object* v_x_2429_){
_start:
{
size_t v_x_18457__boxed_2430_; lean_object* v_res_2431_; 
v_x_18457__boxed_2430_ = lean_unbox_usize(v_x_2428_);
lean_dec(v_x_2428_);
v_res_2431_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1(v_00_u03b2_2426_, v_x_2427_, v_x_18457__boxed_2430_, v_x_2429_);
lean_dec_ref(v_x_2429_);
lean_dec_ref(v_x_2427_);
return v_res_2431_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3(lean_object* v_00_u03b2_2432_, lean_object* v_x_2433_, size_t v_x_2434_, lean_object* v_x_2435_){
_start:
{
lean_object* v___x_2436_; 
v___x_2436_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2433_, v_x_2434_, v_x_2435_);
return v___x_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___boxed(lean_object* v_00_u03b2_2437_, lean_object* v_x_2438_, lean_object* v_x_2439_, lean_object* v_x_2440_){
_start:
{
size_t v_x_18468__boxed_2441_; lean_object* v_res_2442_; 
v_x_18468__boxed_2441_ = lean_unbox_usize(v_x_2439_);
lean_dec(v_x_2439_);
v_res_2442_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3(v_00_u03b2_2437_, v_x_2438_, v_x_18468__boxed_2441_, v_x_2440_);
lean_dec_ref(v_x_2440_);
return v_res_2442_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2443_, lean_object* v_keys_2444_, lean_object* v_vals_2445_, lean_object* v_heq_2446_, lean_object* v_k_2447_, lean_object* v_miss_2448_, size_t v_i_2449_){
_start:
{
lean_object* v___x_2450_; 
v___x_2450_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_keys_2444_, v_vals_2445_, v_k_2447_, v_miss_2448_, v_i_2449_);
return v___x_2450_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2451_, lean_object* v_keys_2452_, lean_object* v_vals_2453_, lean_object* v_heq_2454_, lean_object* v_k_2455_, lean_object* v_miss_2456_, lean_object* v_i_2457_){
_start:
{
size_t v_i_boxed_2458_; lean_object* v_res_2459_; 
v_i_boxed_2458_ = lean_unbox_usize(v_i_2457_);
lean_dec(v_i_2457_);
v_res_2459_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2(v_00_u03b2_2451_, v_keys_2452_, v_vals_2453_, v_heq_2454_, v_k_2455_, v_miss_2456_, v_i_boxed_2458_);
lean_dec(v_miss_2456_);
lean_dec_ref(v_k_2455_);
lean_dec_ref(v_vals_2453_);
lean_dec_ref(v_keys_2452_);
return v_res_2459_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(lean_object* v___x_2460_, lean_object* v_keys_2461_, lean_object* v_vals_2462_, lean_object* v_k_2463_, lean_object* v_miss_2464_, size_t v_i_2465_){
_start:
{
size_t v___x_2466_; uint8_t v___x_2467_; 
v___x_2466_ = lean_array_size(v_keys_2461_);
v___x_2467_ = lean_usize_dec_lt(v_i_2465_, v___x_2466_);
if (v___x_2467_ == 0)
{
lean_dec_ref(v_k_2463_);
lean_inc(v_miss_2464_);
return v_miss_2464_;
}
else
{
lean_object* v_key_2468_; uint8_t v___x_2469_; 
v_key_2468_ = lean_array_uget_borrowed(v_keys_2461_, v_i_2465_);
lean_inc(v_key_2468_);
lean_inc_ref(v_k_2463_);
v___x_2469_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2460_, v_k_2463_, v_key_2468_);
if (v___x_2469_ == 0)
{
size_t v___x_2470_; size_t v___x_2471_; 
v___x_2470_ = ((size_t)1ULL);
v___x_2471_ = lean_usize_add(v_i_2465_, v___x_2470_);
v_i_2465_ = v___x_2471_;
goto _start;
}
else
{
lean_object* v___x_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; 
lean_dec_ref(v_k_2463_);
v___x_2473_ = lean_array_uget_borrowed(v_vals_2462_, v_i_2465_);
lean_inc(v___x_2473_);
lean_inc(v_key_2468_);
v___x_2474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2474_, 0, v_key_2468_);
lean_ctor_set(v___x_2474_, 1, v___x_2473_);
v___x_2475_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2475_, 0, v___x_2474_);
return v___x_2475_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___x_2476_, lean_object* v_keys_2477_, lean_object* v_vals_2478_, lean_object* v_k_2479_, lean_object* v_miss_2480_, lean_object* v_i_2481_){
_start:
{
size_t v_i_boxed_2482_; lean_object* v_res_2483_; 
v_i_boxed_2482_ = lean_unbox_usize(v_i_2481_);
lean_dec(v_i_2481_);
v_res_2483_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_2476_, v_keys_2477_, v_vals_2478_, v_k_2479_, v_miss_2480_, v_i_boxed_2482_);
lean_dec(v_miss_2480_);
lean_dec_ref(v_vals_2478_);
lean_dec_ref(v_keys_2477_);
lean_dec_ref(v___x_2476_);
return v_res_2483_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(lean_object* v___x_2484_, lean_object* v_x_2485_, size_t v_x_2486_, lean_object* v_x_2487_){
_start:
{
if (lean_ptr_tag(v_x_2485_) == 0)
{
lean_object* v_es_2488_; lean_object* v___x_2489_; size_t v___x_2490_; size_t v___x_2491_; lean_object* v_j_2492_; lean_object* v___x_2493_; 
v_es_2488_ = lean_ctor_get(v_x_2485_, 0);
lean_inc_ref(v_es_2488_);
lean_dec_ref_known(v_x_2485_, 1);
v___x_2489_ = lean_box(2);
v___x_2490_ = ((size_t)31ULL);
v___x_2491_ = lean_usize_land(v_x_2486_, v___x_2490_);
v_j_2492_ = lean_usize_to_nat(v___x_2491_);
v___x_2493_ = lean_array_get(v___x_2489_, v_es_2488_, v_j_2492_);
lean_dec(v_j_2492_);
lean_dec_ref(v_es_2488_);
switch(lean_obj_tag(v___x_2493_))
{
case 0:
{
lean_object* v_key_2494_; lean_object* v_val_2495_; uint8_t v___x_2496_; 
v_key_2494_ = lean_ctor_get(v___x_2493_, 0);
lean_inc_n(v_key_2494_, 2);
v_val_2495_ = lean_ctor_get(v___x_2493_, 1);
lean_inc(v_val_2495_);
lean_dec_ref_known(v___x_2493_, 2);
v___x_2496_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2484_, v_x_2487_, v_key_2494_);
if (v___x_2496_ == 0)
{
lean_object* v___x_2497_; 
lean_dec(v_val_2495_);
lean_dec(v_key_2494_);
v___x_2497_ = lean_box(0);
return v___x_2497_;
}
else
{
lean_object* v___x_2498_; lean_object* v___x_2499_; 
v___x_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2498_, 0, v_key_2494_);
lean_ctor_set(v___x_2498_, 1, v_val_2495_);
v___x_2499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2499_, 0, v___x_2498_);
return v___x_2499_;
}
}
case 1:
{
lean_object* v_node_2500_; size_t v___x_2501_; size_t v___x_2502_; 
v_node_2500_ = lean_ctor_get(v___x_2493_, 0);
lean_inc(v_node_2500_);
lean_dec_ref_known(v___x_2493_, 1);
v___x_2501_ = ((size_t)5ULL);
v___x_2502_ = lean_usize_shift_right(v_x_2486_, v___x_2501_);
v_x_2485_ = v_node_2500_;
v_x_2486_ = v___x_2502_;
goto _start;
}
case 2:
{
lean_object* v___x_2504_; 
lean_dec_ref(v_x_2487_);
v___x_2504_ = lean_box(0);
return v___x_2504_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2505_; lean_object* v_vs_2506_; lean_object* v___x_2507_; size_t v_i_2508_; lean_object* v___x_2509_; 
v_ks_2505_ = lean_ctor_get(v_x_2485_, 0);
lean_inc_ref(v_ks_2505_);
v_vs_2506_ = lean_ctor_get(v_x_2485_, 1);
lean_inc_ref(v_vs_2506_);
lean_dec_ref_known(v_x_2485_, 2);
v___x_2507_ = lean_box(0);
v_i_2508_ = ((size_t)0ULL);
v___x_2509_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_2484_, v_ks_2505_, v_vs_2506_, v_x_2487_, v___x_2507_, v_i_2508_);
lean_dec_ref(v_vs_2506_);
lean_dec_ref(v_ks_2505_);
return v___x_2509_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg___boxed(lean_object* v___x_2510_, lean_object* v_x_2511_, lean_object* v_x_2512_, lean_object* v_x_2513_){
_start:
{
size_t v_x_25605__boxed_2514_; lean_object* v_res_2515_; 
v_x_25605__boxed_2514_ = lean_unbox_usize(v_x_2512_);
lean_dec(v_x_2512_);
v_res_2515_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_2510_, v_x_2511_, v_x_25605__boxed_2514_, v_x_2513_);
lean_dec_ref(v___x_2510_);
return v_res_2515_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(lean_object* v___x_2516_, lean_object* v_x_2517_, lean_object* v_x_2518_){
_start:
{
uint64_t v___x_2519_; size_t v___x_2520_; lean_object* v___x_2521_; 
v___x_2519_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2516_, v_x_2518_);
v___x_2520_ = lean_uint64_to_usize(v___x_2519_);
lean_inc_ref(v_x_2517_);
v___x_2521_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_2516_, v_x_2517_, v___x_2520_, v_x_2518_);
return v___x_2521_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg___boxed(lean_object* v___x_2522_, lean_object* v_x_2523_, lean_object* v_x_2524_){
_start:
{
lean_object* v_res_2525_; 
v_res_2525_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v___x_2522_, v_x_2523_, v_x_2524_);
lean_dec_ref(v_x_2523_);
lean_dec_ref(v___x_2522_);
return v_res_2525_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(lean_object* v___x_2526_, lean_object* v_x_2527_, lean_object* v_x_2528_, lean_object* v_x_2529_, lean_object* v_x_2530_){
_start:
{
lean_object* v_ks_2531_; lean_object* v_vs_2532_; lean_object* v___x_2534_; uint8_t v_isShared_2535_; uint8_t v_isSharedCheck_2556_; 
v_ks_2531_ = lean_ctor_get(v_x_2527_, 0);
v_vs_2532_ = lean_ctor_get(v_x_2527_, 1);
v_isSharedCheck_2556_ = !lean_is_exclusive(v_x_2527_);
if (v_isSharedCheck_2556_ == 0)
{
v___x_2534_ = v_x_2527_;
v_isShared_2535_ = v_isSharedCheck_2556_;
goto v_resetjp_2533_;
}
else
{
lean_inc(v_vs_2532_);
lean_inc(v_ks_2531_);
lean_dec(v_x_2527_);
v___x_2534_ = lean_box(0);
v_isShared_2535_ = v_isSharedCheck_2556_;
goto v_resetjp_2533_;
}
v_resetjp_2533_:
{
lean_object* v___x_2536_; uint8_t v___x_2537_; 
v___x_2536_ = lean_array_get_size(v_ks_2531_);
v___x_2537_ = lean_nat_dec_lt(v_x_2528_, v___x_2536_);
if (v___x_2537_ == 0)
{
lean_object* v___x_2538_; lean_object* v___x_2539_; lean_object* v___x_2541_; 
lean_dec(v_x_2528_);
v___x_2538_ = lean_array_push(v_ks_2531_, v_x_2529_);
v___x_2539_ = lean_array_push(v_vs_2532_, v_x_2530_);
if (v_isShared_2535_ == 0)
{
lean_ctor_set(v___x_2534_, 1, v___x_2539_);
lean_ctor_set(v___x_2534_, 0, v___x_2538_);
v___x_2541_ = v___x_2534_;
goto v_reusejp_2540_;
}
else
{
lean_object* v_reuseFailAlloc_2542_; 
v_reuseFailAlloc_2542_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2542_, 0, v___x_2538_);
lean_ctor_set(v_reuseFailAlloc_2542_, 1, v___x_2539_);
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
lean_object* v_k_x27_2543_; uint8_t v___x_2544_; 
v_k_x27_2543_ = lean_array_fget_borrowed(v_ks_2531_, v_x_2528_);
lean_inc(v_k_x27_2543_);
lean_inc_ref(v_x_2529_);
v___x_2544_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2526_, v_x_2529_, v_k_x27_2543_);
if (v___x_2544_ == 0)
{
lean_object* v___x_2546_; 
if (v_isShared_2535_ == 0)
{
v___x_2546_ = v___x_2534_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2550_; 
v_reuseFailAlloc_2550_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2550_, 0, v_ks_2531_);
lean_ctor_set(v_reuseFailAlloc_2550_, 1, v_vs_2532_);
v___x_2546_ = v_reuseFailAlloc_2550_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
lean_object* v___x_2547_; lean_object* v___x_2548_; 
v___x_2547_ = lean_unsigned_to_nat(1u);
v___x_2548_ = lean_nat_add(v_x_2528_, v___x_2547_);
lean_dec(v_x_2528_);
v_x_2527_ = v___x_2546_;
v_x_2528_ = v___x_2548_;
goto _start;
}
}
else
{
lean_object* v___x_2551_; lean_object* v___x_2552_; lean_object* v___x_2554_; 
v___x_2551_ = lean_array_fset(v_ks_2531_, v_x_2528_, v_x_2529_);
v___x_2552_ = lean_array_fset(v_vs_2532_, v_x_2528_, v_x_2530_);
lean_dec(v_x_2528_);
if (v_isShared_2535_ == 0)
{
lean_ctor_set(v___x_2534_, 1, v___x_2552_);
lean_ctor_set(v___x_2534_, 0, v___x_2551_);
v___x_2554_ = v___x_2534_;
goto v_reusejp_2553_;
}
else
{
lean_object* v_reuseFailAlloc_2555_; 
v_reuseFailAlloc_2555_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2555_, 0, v___x_2551_);
lean_ctor_set(v_reuseFailAlloc_2555_, 1, v___x_2552_);
v___x_2554_ = v_reuseFailAlloc_2555_;
goto v_reusejp_2553_;
}
v_reusejp_2553_:
{
return v___x_2554_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v___x_2557_, lean_object* v_x_2558_, lean_object* v_x_2559_, lean_object* v_x_2560_, lean_object* v_x_2561_){
_start:
{
lean_object* v_res_2562_; 
v_res_2562_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_2557_, v_x_2558_, v_x_2559_, v_x_2560_, v_x_2561_);
lean_dec_ref(v___x_2557_);
return v_res_2562_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(lean_object* v___x_2563_, lean_object* v_n_2564_, lean_object* v_k_2565_, lean_object* v_v_2566_){
_start:
{
lean_object* v___x_2567_; lean_object* v___x_2568_; 
v___x_2567_ = lean_unsigned_to_nat(0u);
v___x_2568_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_2563_, v_n_2564_, v___x_2567_, v_k_2565_, v_v_2566_);
return v___x_2568_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v___x_2569_, lean_object* v_n_2570_, lean_object* v_k_2571_, lean_object* v_v_2572_){
_start:
{
lean_object* v_res_2573_; 
v_res_2573_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_2569_, v_n_2570_, v_k_2571_, v_v_2572_);
lean_dec_ref(v___x_2569_);
return v_res_2573_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2574_; 
v___x_2574_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2574_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(lean_object* v___x_2575_, lean_object* v_x_2576_, size_t v_x_2577_, size_t v_x_2578_, lean_object* v_x_2579_, lean_object* v_x_2580_){
_start:
{
if (lean_ptr_tag(v_x_2576_) == 0)
{
lean_object* v_es_2581_; size_t v___x_2582_; size_t v___x_2583_; lean_object* v_j_2584_; lean_object* v___x_2585_; uint8_t v___x_2586_; 
v_es_2581_ = lean_ctor_get(v_x_2576_, 0);
v___x_2582_ = ((size_t)31ULL);
v___x_2583_ = lean_usize_land(v_x_2577_, v___x_2582_);
v_j_2584_ = lean_usize_to_nat(v___x_2583_);
v___x_2585_ = lean_array_get_size(v_es_2581_);
v___x_2586_ = lean_nat_dec_lt(v_j_2584_, v___x_2585_);
if (v___x_2586_ == 0)
{
lean_dec(v_j_2584_);
lean_dec(v_x_2580_);
lean_dec_ref(v_x_2579_);
return v_x_2576_;
}
else
{
lean_object* v___x_2588_; uint8_t v_isShared_2589_; uint8_t v_isSharedCheck_2626_; 
lean_inc_ref(v_es_2581_);
v_isSharedCheck_2626_ = !lean_is_exclusive(v_x_2576_);
if (v_isSharedCheck_2626_ == 0)
{
lean_object* v_unused_2627_; 
v_unused_2627_ = lean_ctor_get(v_x_2576_, 0);
lean_dec(v_unused_2627_);
v___x_2588_ = v_x_2576_;
v_isShared_2589_ = v_isSharedCheck_2626_;
goto v_resetjp_2587_;
}
else
{
lean_dec(v_x_2576_);
v___x_2588_ = lean_box(0);
v_isShared_2589_ = v_isSharedCheck_2626_;
goto v_resetjp_2587_;
}
v_resetjp_2587_:
{
lean_object* v_xs_2590_; lean_object* v_v_2591_; lean_object* v___x_2592_; lean_object* v_xs_x27_2593_; lean_object* v___y_2595_; 
v_xs_2590_ = lean_ensure_exclusive_array(v_es_2581_);
v_v_2591_ = lean_array_fget_borrowed(v_xs_2590_, v_j_2584_);
v___x_2592_ = lean_box(0);
v_xs_x27_2593_ = lean_array_fset_exclusive_no_dec(v_xs_2590_, v_j_2584_, v___x_2592_);
switch(lean_obj_tag(v_v_2591_))
{
case 0:
{
lean_object* v_key_2600_; lean_object* v_val_2601_; lean_object* v___x_2603_; uint8_t v_isShared_2604_; uint8_t v_isSharedCheck_2611_; 
v_key_2600_ = lean_ctor_get(v_v_2591_, 0);
v_val_2601_ = lean_ctor_get(v_v_2591_, 1);
v_isSharedCheck_2611_ = !lean_is_exclusive(v_v_2591_);
if (v_isSharedCheck_2611_ == 0)
{
v___x_2603_ = v_v_2591_;
v_isShared_2604_ = v_isSharedCheck_2611_;
goto v_resetjp_2602_;
}
else
{
lean_inc(v_val_2601_);
lean_inc(v_key_2600_);
lean_dec(v_v_2591_);
v___x_2603_ = lean_box(0);
v_isShared_2604_ = v_isSharedCheck_2611_;
goto v_resetjp_2602_;
}
v_resetjp_2602_:
{
uint8_t v___x_2605_; 
lean_inc(v_key_2600_);
lean_inc_ref(v_x_2579_);
v___x_2605_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2575_, v_x_2579_, v_key_2600_);
if (v___x_2605_ == 0)
{
lean_object* v___x_2606_; lean_object* v___x_2607_; 
lean_del_object(v___x_2603_);
v___x_2606_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2600_, v_val_2601_, v_x_2579_, v_x_2580_);
v___x_2607_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2606_);
v___y_2595_ = v___x_2607_;
goto v___jp_2594_;
}
else
{
lean_object* v___x_2609_; 
lean_dec(v_val_2601_);
lean_dec(v_key_2600_);
if (v_isShared_2604_ == 0)
{
lean_ctor_set(v___x_2603_, 1, v_x_2580_);
lean_ctor_set(v___x_2603_, 0, v_x_2579_);
v___x_2609_ = v___x_2603_;
goto v_reusejp_2608_;
}
else
{
lean_object* v_reuseFailAlloc_2610_; 
v_reuseFailAlloc_2610_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2610_, 0, v_x_2579_);
lean_ctor_set(v_reuseFailAlloc_2610_, 1, v_x_2580_);
v___x_2609_ = v_reuseFailAlloc_2610_;
goto v_reusejp_2608_;
}
v_reusejp_2608_:
{
v___y_2595_ = v___x_2609_;
goto v___jp_2594_;
}
}
}
}
case 1:
{
lean_object* v_node_2612_; lean_object* v___x_2614_; uint8_t v_isShared_2615_; uint8_t v_isSharedCheck_2624_; 
v_node_2612_ = lean_ctor_get(v_v_2591_, 0);
v_isSharedCheck_2624_ = !lean_is_exclusive(v_v_2591_);
if (v_isSharedCheck_2624_ == 0)
{
v___x_2614_ = v_v_2591_;
v_isShared_2615_ = v_isSharedCheck_2624_;
goto v_resetjp_2613_;
}
else
{
lean_inc(v_node_2612_);
lean_dec(v_v_2591_);
v___x_2614_ = lean_box(0);
v_isShared_2615_ = v_isSharedCheck_2624_;
goto v_resetjp_2613_;
}
v_resetjp_2613_:
{
size_t v___x_2616_; size_t v___x_2617_; size_t v___x_2618_; size_t v___x_2619_; lean_object* v___x_2620_; lean_object* v___x_2622_; 
v___x_2616_ = ((size_t)5ULL);
v___x_2617_ = lean_usize_shift_right(v_x_2577_, v___x_2616_);
v___x_2618_ = ((size_t)1ULL);
v___x_2619_ = lean_usize_add(v_x_2578_, v___x_2618_);
v___x_2620_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2575_, v_node_2612_, v___x_2617_, v___x_2619_, v_x_2579_, v_x_2580_);
if (v_isShared_2615_ == 0)
{
lean_ctor_set(v___x_2614_, 0, v___x_2620_);
v___x_2622_ = v___x_2614_;
goto v_reusejp_2621_;
}
else
{
lean_object* v_reuseFailAlloc_2623_; 
v_reuseFailAlloc_2623_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2623_, 0, v___x_2620_);
v___x_2622_ = v_reuseFailAlloc_2623_;
goto v_reusejp_2621_;
}
v_reusejp_2621_:
{
v___y_2595_ = v___x_2622_;
goto v___jp_2594_;
}
}
}
case 2:
{
lean_object* v___x_2625_; 
v___x_2625_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2625_, 0, v_x_2579_);
lean_ctor_set(v___x_2625_, 1, v_x_2580_);
v___y_2595_ = v___x_2625_;
goto v___jp_2594_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2594_:
{
lean_object* v___x_2596_; lean_object* v___x_2598_; 
v___x_2596_ = lean_array_fset(v_xs_x27_2593_, v_j_2584_, v___y_2595_);
lean_dec(v_j_2584_);
if (v_isShared_2589_ == 0)
{
lean_ctor_set(v___x_2588_, 0, v___x_2596_);
v___x_2598_ = v___x_2588_;
goto v_reusejp_2597_;
}
else
{
lean_object* v_reuseFailAlloc_2599_; 
v_reuseFailAlloc_2599_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2599_, 0, v___x_2596_);
v___x_2598_ = v_reuseFailAlloc_2599_;
goto v_reusejp_2597_;
}
v_reusejp_2597_:
{
return v___x_2598_;
}
}
}
}
}
else
{
lean_object* v_ks_2628_; lean_object* v_vs_2629_; lean_object* v___x_2631_; uint8_t v_isShared_2632_; uint8_t v_isSharedCheck_2647_; 
v_ks_2628_ = lean_ctor_get(v_x_2576_, 0);
v_vs_2629_ = lean_ctor_get(v_x_2576_, 1);
v_isSharedCheck_2647_ = !lean_is_exclusive(v_x_2576_);
if (v_isSharedCheck_2647_ == 0)
{
v___x_2631_ = v_x_2576_;
v_isShared_2632_ = v_isSharedCheck_2647_;
goto v_resetjp_2630_;
}
else
{
lean_inc(v_vs_2629_);
lean_inc(v_ks_2628_);
lean_dec(v_x_2576_);
v___x_2631_ = lean_box(0);
v_isShared_2632_ = v_isSharedCheck_2647_;
goto v_resetjp_2630_;
}
v_resetjp_2630_:
{
lean_object* v___x_2634_; 
if (v_isShared_2632_ == 0)
{
v___x_2634_ = v___x_2631_;
goto v_reusejp_2633_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v_ks_2628_);
lean_ctor_set(v_reuseFailAlloc_2646_, 1, v_vs_2629_);
v___x_2634_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2633_;
}
v_reusejp_2633_:
{
lean_object* v_newNode_2635_; size_t v___x_2636_; uint8_t v___x_2637_; 
v_newNode_2635_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_2575_, v___x_2634_, v_x_2579_, v_x_2580_);
v___x_2636_ = ((size_t)7ULL);
v___x_2637_ = lean_usize_dec_le(v___x_2636_, v_x_2578_);
if (v___x_2637_ == 0)
{
lean_object* v___x_2638_; lean_object* v___x_2639_; uint8_t v___x_2640_; 
v___x_2638_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2635_);
v___x_2639_ = lean_unsigned_to_nat(4u);
v___x_2640_ = lean_nat_dec_lt(v___x_2638_, v___x_2639_);
lean_dec(v___x_2638_);
if (v___x_2640_ == 0)
{
lean_object* v_ks_2641_; lean_object* v_vs_2642_; lean_object* v___x_2643_; lean_object* v___x_2644_; lean_object* v___x_2645_; 
v_ks_2641_ = lean_ctor_get(v_newNode_2635_, 0);
lean_inc_ref(v_ks_2641_);
v_vs_2642_ = lean_ctor_get(v_newNode_2635_, 1);
lean_inc_ref(v_vs_2642_);
lean_dec_ref(v_newNode_2635_);
v___x_2643_ = lean_unsigned_to_nat(0u);
v___x_2644_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0);
v___x_2645_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_2575_, v_x_2578_, v_ks_2641_, v_vs_2642_, v___x_2643_, v___x_2644_);
lean_dec_ref(v_vs_2642_);
lean_dec_ref(v_ks_2641_);
return v___x_2645_;
}
else
{
return v_newNode_2635_;
}
}
else
{
return v_newNode_2635_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(lean_object* v___x_2648_, size_t v_depth_2649_, lean_object* v_keys_2650_, lean_object* v_vals_2651_, lean_object* v_i_2652_, lean_object* v_entries_2653_){
_start:
{
lean_object* v___x_2654_; uint8_t v___x_2655_; 
v___x_2654_ = lean_array_get_size(v_keys_2650_);
v___x_2655_ = lean_nat_dec_lt(v_i_2652_, v___x_2654_);
if (v___x_2655_ == 0)
{
lean_dec(v_i_2652_);
return v_entries_2653_;
}
else
{
lean_object* v_k_2656_; lean_object* v_v_2657_; uint64_t v___x_2658_; size_t v_h_2659_; size_t v___x_2660_; lean_object* v___x_2661_; size_t v___x_2662_; size_t v___x_2663_; size_t v___x_2664_; size_t v_h_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; 
v_k_2656_ = lean_array_fget_borrowed(v_keys_2650_, v_i_2652_);
v_v_2657_ = lean_array_fget_borrowed(v_vals_2651_, v_i_2652_);
v___x_2658_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2648_, v_k_2656_);
v_h_2659_ = lean_uint64_to_usize(v___x_2658_);
v___x_2660_ = ((size_t)5ULL);
v___x_2661_ = lean_unsigned_to_nat(1u);
v___x_2662_ = ((size_t)1ULL);
v___x_2663_ = lean_usize_sub(v_depth_2649_, v___x_2662_);
v___x_2664_ = lean_usize_mul(v___x_2660_, v___x_2663_);
v_h_2665_ = lean_usize_shift_right(v_h_2659_, v___x_2664_);
v___x_2666_ = lean_nat_add(v_i_2652_, v___x_2661_);
lean_dec(v_i_2652_);
lean_inc(v_v_2657_);
lean_inc(v_k_2656_);
v___x_2667_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2648_, v_entries_2653_, v_h_2665_, v_depth_2649_, v_k_2656_, v_v_2657_);
v_i_2652_ = v___x_2666_;
v_entries_2653_ = v___x_2667_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v___x_2669_, lean_object* v_depth_2670_, lean_object* v_keys_2671_, lean_object* v_vals_2672_, lean_object* v_i_2673_, lean_object* v_entries_2674_){
_start:
{
size_t v_depth_boxed_2675_; lean_object* v_res_2676_; 
v_depth_boxed_2675_ = lean_unbox_usize(v_depth_2670_);
lean_dec(v_depth_2670_);
v_res_2676_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_2669_, v_depth_boxed_2675_, v_keys_2671_, v_vals_2672_, v_i_2673_, v_entries_2674_);
lean_dec_ref(v_vals_2672_);
lean_dec_ref(v_keys_2671_);
lean_dec_ref(v___x_2669_);
return v_res_2676_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___boxed(lean_object* v___x_2677_, lean_object* v_x_2678_, lean_object* v_x_2679_, lean_object* v_x_2680_, lean_object* v_x_2681_, lean_object* v_x_2682_){
_start:
{
size_t v_x_25759__boxed_2683_; size_t v_x_25760__boxed_2684_; lean_object* v_res_2685_; 
v_x_25759__boxed_2683_ = lean_unbox_usize(v_x_2679_);
lean_dec(v_x_2679_);
v_x_25760__boxed_2684_ = lean_unbox_usize(v_x_2680_);
lean_dec(v_x_2680_);
v_res_2685_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2677_, v_x_2678_, v_x_25759__boxed_2683_, v_x_25760__boxed_2684_, v_x_2681_, v_x_2682_);
lean_dec_ref(v___x_2677_);
return v_res_2685_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(lean_object* v___x_2686_, lean_object* v_x_2687_, lean_object* v_x_2688_, lean_object* v_x_2689_){
_start:
{
uint64_t v___x_2690_; size_t v___x_2691_; size_t v___x_2692_; lean_object* v___x_2693_; 
v___x_2690_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2686_, v_x_2688_);
v___x_2691_ = lean_uint64_to_usize(v___x_2690_);
v___x_2692_ = ((size_t)1ULL);
v___x_2693_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2686_, v_x_2687_, v___x_2691_, v___x_2692_, v_x_2688_, v_x_2689_);
return v___x_2693_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg___boxed(lean_object* v___x_2694_, lean_object* v_x_2695_, lean_object* v_x_2696_, lean_object* v_x_2697_){
_start:
{
lean_object* v_res_2698_; 
v_res_2698_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v___x_2694_, v_x_2695_, v_x_2696_, v_x_2697_);
lean_dec_ref(v___x_2694_);
return v_res_2698_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(lean_object* v_lhs_2703_, lean_object* v_rootNew_2704_, uint8_t v_a_2705_, lean_object* v_a_2706_, lean_object* v___y_2707_, lean_object* v___y_2708_, lean_object* v___y_2709_, lean_object* v___y_2710_, lean_object* v___y_2711_, lean_object* v___y_2712_){
_start:
{
lean_object* v_snd_2714_; lean_object* v___x_2716_; uint8_t v_isShared_2717_; uint8_t v_isSharedCheck_2860_; 
v_snd_2714_ = lean_ctor_get(v_a_2706_, 1);
v_isSharedCheck_2860_ = !lean_is_exclusive(v_a_2706_);
if (v_isSharedCheck_2860_ == 0)
{
lean_object* v_unused_2861_; 
v_unused_2861_ = lean_ctor_get(v_a_2706_, 0);
lean_dec(v_unused_2861_);
v___x_2716_ = v_a_2706_;
v_isShared_2717_ = v_isSharedCheck_2860_;
goto v_resetjp_2715_;
}
else
{
lean_inc(v_snd_2714_);
lean_dec(v_a_2706_);
v___x_2716_ = lean_box(0);
v_isShared_2717_ = v_isSharedCheck_2860_;
goto v_resetjp_2715_;
}
v_resetjp_2715_:
{
lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___y_2720_; uint8_t v___y_2721_; 
v___x_2718_ = lean_box(0);
v___x_2719_ = lean_st_ref_get(v___y_2707_);
lean_inc(v_snd_2714_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_2719_, v_snd_2714_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_);
v___y_2720_ = _res.v0;
v___y_2721_ = _res.v1;
}
lean_dec(v___x_2719_);
if (v___y_2721_ == 0)
{
lean_object* v_self_2722_; lean_object* v_next_2723_; lean_object* v_congr_2724_; lean_object* v_target_x3f_2725_; lean_object* v_proof_x3f_2726_; uint8_t v_flipped_2727_; lean_object* v_size_2728_; uint8_t v_interpreted_2729_; uint8_t v_ctor_2730_; uint8_t v_hasLambdas_2731_; uint8_t v_heqProofs_2732_; lean_object* v_idx_2733_; lean_object* v_generation_2734_; lean_object* v_mt_2735_; lean_object* v_sTerms_2736_; uint8_t v_funCC_2737_; lean_object* v_ematchDiagSource_2738_; lean_object* v___x_2740_; uint8_t v_isShared_2741_; uint8_t v_isSharedCheck_2857_; 
v_self_2722_ = lean_ctor_get(v___y_2720_, 0);
v_next_2723_ = lean_ctor_get(v___y_2720_, 1);
v_congr_2724_ = lean_ctor_get(v___y_2720_, 3);
v_target_x3f_2725_ = lean_ctor_get(v___y_2720_, 4);
v_proof_x3f_2726_ = lean_ctor_get(v___y_2720_, 5);
v_flipped_2727_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*12);
v_size_2728_ = lean_ctor_get(v___y_2720_, 6);
v_interpreted_2729_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*12 + 1);
v_ctor_2730_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*12 + 2);
v_hasLambdas_2731_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*12 + 3);
v_heqProofs_2732_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*12 + 4);
v_idx_2733_ = lean_ctor_get(v___y_2720_, 7);
v_generation_2734_ = lean_ctor_get(v___y_2720_, 8);
v_mt_2735_ = lean_ctor_get(v___y_2720_, 9);
v_sTerms_2736_ = lean_ctor_get(v___y_2720_, 10);
v_funCC_2737_ = lean_ctor_get_uint8(v___y_2720_, sizeof(void*)*12 + 5);
v_ematchDiagSource_2738_ = lean_ctor_get(v___y_2720_, 11);
v_isSharedCheck_2857_ = !lean_is_exclusive(v___y_2720_);
if (v_isSharedCheck_2857_ == 0)
{
lean_object* v_unused_2858_; 
v_unused_2858_ = lean_ctor_get(v___y_2720_, 2);
lean_dec(v_unused_2858_);
v___x_2740_ = v___y_2720_;
v_isShared_2741_ = v_isSharedCheck_2857_;
goto v_resetjp_2739_;
}
else
{
lean_inc(v_ematchDiagSource_2738_);
lean_inc(v_sTerms_2736_);
lean_inc(v_mt_2735_);
lean_inc(v_generation_2734_);
lean_inc(v_idx_2733_);
lean_inc(v_size_2728_);
lean_inc(v_proof_x3f_2726_);
lean_inc(v_target_x3f_2725_);
lean_inc(v_congr_2724_);
lean_inc(v_next_2723_);
lean_inc(v_self_2722_);
lean_dec(v___y_2720_);
v___x_2740_ = lean_box(0);
v_isShared_2741_ = v_isSharedCheck_2857_;
goto v_resetjp_2739_;
}
v_resetjp_2739_:
{
lean_object* v___x_2757_; 
lean_inc(v_ematchDiagSource_2738_);
lean_inc(v_sTerms_2736_);
lean_inc(v_mt_2735_);
lean_inc(v_generation_2734_);
lean_inc(v_idx_2733_);
lean_inc(v_size_2728_);
lean_inc(v_proof_x3f_2726_);
lean_inc(v_target_x3f_2725_);
lean_inc_ref(v_rootNew_2704_);
lean_inc_ref(v_next_2723_);
lean_inc_ref(v_self_2722_);
if (v_isShared_2741_ == 0)
{
lean_ctor_set(v___x_2740_, 2, v_rootNew_2704_);
v___x_2757_ = v___x_2740_;
goto v_reusejp_2756_;
}
else
{
lean_object* v_reuseFailAlloc_2856_; 
v_reuseFailAlloc_2856_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_2856_, 0, v_self_2722_);
lean_ctor_set(v_reuseFailAlloc_2856_, 1, v_next_2723_);
lean_ctor_set(v_reuseFailAlloc_2856_, 2, v_rootNew_2704_);
lean_ctor_set(v_reuseFailAlloc_2856_, 3, v_congr_2724_);
lean_ctor_set(v_reuseFailAlloc_2856_, 4, v_target_x3f_2725_);
lean_ctor_set(v_reuseFailAlloc_2856_, 5, v_proof_x3f_2726_);
lean_ctor_set(v_reuseFailAlloc_2856_, 6, v_size_2728_);
lean_ctor_set(v_reuseFailAlloc_2856_, 7, v_idx_2733_);
lean_ctor_set(v_reuseFailAlloc_2856_, 8, v_generation_2734_);
lean_ctor_set(v_reuseFailAlloc_2856_, 9, v_mt_2735_);
lean_ctor_set(v_reuseFailAlloc_2856_, 10, v_sTerms_2736_);
lean_ctor_set(v_reuseFailAlloc_2856_, 11, v_ematchDiagSource_2738_);
lean_ctor_set_uint8(v_reuseFailAlloc_2856_, sizeof(void*)*12, v_flipped_2727_);
lean_ctor_set_uint8(v_reuseFailAlloc_2856_, sizeof(void*)*12 + 1, v_interpreted_2729_);
lean_ctor_set_uint8(v_reuseFailAlloc_2856_, sizeof(void*)*12 + 2, v_ctor_2730_);
lean_ctor_set_uint8(v_reuseFailAlloc_2856_, sizeof(void*)*12 + 3, v_hasLambdas_2731_);
lean_ctor_set_uint8(v_reuseFailAlloc_2856_, sizeof(void*)*12 + 4, v_heqProofs_2732_);
lean_ctor_set_uint8(v_reuseFailAlloc_2856_, sizeof(void*)*12 + 5, v_funCC_2737_);
v___x_2757_ = v_reuseFailAlloc_2856_;
goto v_reusejp_2756_;
}
v___jp_2742_:
{
size_t v___x_2743_; size_t v___x_2744_; uint8_t v___x_2745_; 
v___x_2743_ = lean_ptr_addr(v_next_2723_);
v___x_2744_ = lean_ptr_addr(v_lhs_2703_);
v___x_2745_ = lean_usize_dec_eq(v___x_2743_, v___x_2744_);
if (v___x_2745_ == 0)
{
lean_object* v___x_2747_; 
lean_dec(v_snd_2714_);
if (v_isShared_2717_ == 0)
{
lean_ctor_set(v___x_2716_, 1, v_next_2723_);
lean_ctor_set(v___x_2716_, 0, v___x_2718_);
v___x_2747_ = v___x_2716_;
goto v_reusejp_2746_;
}
else
{
lean_object* v_reuseFailAlloc_2750_; 
v_reuseFailAlloc_2750_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2750_, 0, v___x_2718_);
lean_ctor_set(v_reuseFailAlloc_2750_, 1, v_next_2723_);
v___x_2747_ = v_reuseFailAlloc_2750_;
goto v_reusejp_2746_;
}
v_reusejp_2746_:
{
v_a_2706_ = v___x_2747_;
goto _start;
}
}
else
{
lean_object* v___x_2751_; lean_object* v___x_2753_; 
lean_dec_ref(v_next_2723_);
lean_dec_ref(v_rootNew_2704_);
v___x_2751_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__0));
if (v_isShared_2717_ == 0)
{
lean_ctor_set(v___x_2716_, 0, v___x_2751_);
v___x_2753_ = v___x_2716_;
goto v_reusejp_2752_;
}
else
{
lean_object* v_reuseFailAlloc_2755_; 
v_reuseFailAlloc_2755_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2755_, 0, v___x_2751_);
lean_ctor_set(v_reuseFailAlloc_2755_, 1, v_snd_2714_);
v___x_2753_ = v_reuseFailAlloc_2755_;
goto v_reusejp_2752_;
}
v_reusejp_2752_:
{
uint8_t v_tag_2754_; 
v_tag_2754_ = 0;
struct lean_results_1 _res = {v___x_2753_, v_tag_2754_};
return _res;
}
}
}
v_reusejp_2756_:
{
lean_object* v___y_2758_; uint8_t v___y_2759_; 
lean_inc_ref(v___x_2757_);
lean_inc_ref(v_self_2722_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_setENode___redArg(v_self_2722_, v___x_2757_, v___y_2707_);
v___y_2758_ = _res.v0;
v___y_2759_ = _res.v1;
}
if (v___y_2759_ == 0)
{
lean_dec(v___y_2758_);
if (v_a_2705_ == 0)
{
lean_dec_ref(v___x_2757_);
lean_dec(v_ematchDiagSource_2738_);
lean_dec(v_sTerms_2736_);
lean_dec(v_mt_2735_);
lean_dec(v_generation_2734_);
lean_dec(v_idx_2733_);
lean_dec(v_size_2728_);
lean_dec(v_proof_x3f_2726_);
lean_dec(v_target_x3f_2725_);
lean_dec_ref(v_self_2722_);
goto v___jp_2742_;
}
else
{
lean_object* v___x_2760_; lean_object* v___x_2761_; uint8_t v___x_2762_; 
v___x_2760_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1));
v___x_2761_ = lean_unsigned_to_nat(3u);
v___x_2762_ = l_Lean_Expr_isAppOfArity(v_self_2722_, v___x_2760_, v___x_2761_);
if (v___x_2762_ == 0)
{
lean_dec_ref(v___x_2757_);
lean_dec(v_ematchDiagSource_2738_);
lean_dec(v_sTerms_2736_);
lean_dec(v_mt_2735_);
lean_dec(v_generation_2734_);
lean_dec(v_idx_2733_);
lean_dec(v_size_2728_);
lean_dec(v_proof_x3f_2726_);
lean_dec(v_target_x3f_2725_);
lean_dec_ref(v_self_2722_);
goto v___jp_2742_;
}
else
{
uint8_t v___x_2763_; 
v___x_2763_ = l_Lean_Meta_Grind_ENode_isCongrRoot(v___x_2757_);
lean_dec_ref(v___x_2757_);
if (v___x_2763_ == 0)
{
lean_object* v___x_2764_; lean_object* v_toGoalState_2765_; lean_object* v_enodeMap_2766_; lean_object* v_congrTable_2767_; lean_object* v___x_2768_; 
v___x_2764_ = lean_st_ref_get(v___y_2707_);
v_toGoalState_2765_ = lean_ctor_get(v___x_2764_, 0);
lean_inc_ref(v_toGoalState_2765_);
lean_dec(v___x_2764_);
v_enodeMap_2766_ = lean_ctor_get(v_toGoalState_2765_, 1);
lean_inc_ref(v_enodeMap_2766_);
v_congrTable_2767_ = lean_ctor_get(v_toGoalState_2765_, 4);
lean_inc_ref(v_congrTable_2767_);
lean_dec_ref(v_toGoalState_2765_);
lean_inc_ref(v_self_2722_);
v___x_2768_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v_enodeMap_2766_, v_congrTable_2767_, v_self_2722_);
lean_dec_ref(v_congrTable_2767_);
lean_dec_ref(v_enodeMap_2766_);
if (!lean_is_scalar(v___x_2768_))
{
lean_object* v_val_2769_; lean_object* v_fst_2770_; lean_object* v___y_2771_; uint8_t v___y_2772_; 
v_val_2769_ = lean_ctor_get(v___x_2768_, 0);
lean_inc(v_val_2769_);
lean_dec_ref_known(v___x_2768_, 1);
v_fst_2770_ = lean_ctor_get(v_val_2769_, 0);
lean_inc(v_fst_2770_);
lean_dec(v_val_2769_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_fst_2770_, v___y_2708_);
v___y_2771_ = _res.v0;
v___y_2772_ = _res.v1;
}
if (v___y_2772_ == 0)
{
uint8_t v___x_2773_; 
v___x_2773_ = lean_unbox(v___y_2771_);
lean_dec(v___y_2771_);
if (v___x_2773_ == 0)
{
lean_object* v___x_2774_; lean_object* v_toGoalState_2775_; lean_object* v_mvarId_2776_; lean_object* v___x_2778_; uint8_t v_isShared_2779_; uint8_t v_isSharedCheck_2853_; 
v___x_2774_ = lean_st_ref_take(v___y_2707_);
v_toGoalState_2775_ = lean_ctor_get(v___x_2774_, 0);
v_mvarId_2776_ = lean_ctor_get(v___x_2774_, 1);
v_isSharedCheck_2853_ = !lean_is_exclusive(v___x_2774_);
if (v_isSharedCheck_2853_ == 0)
{
v___x_2778_ = v___x_2774_;
v_isShared_2779_ = v_isSharedCheck_2853_;
goto v_resetjp_2777_;
}
else
{
lean_inc(v_mvarId_2776_);
lean_inc(v_toGoalState_2775_);
lean_dec(v___x_2774_);
v___x_2778_ = lean_box(0);
v_isShared_2779_ = v_isSharedCheck_2853_;
goto v_resetjp_2777_;
}
v_resetjp_2777_:
{
lean_object* v_nextDeclIdx_2780_; lean_object* v_enodeMap_2781_; lean_object* v_exprs_2782_; lean_object* v_parents_2783_; lean_object* v_congrTable_2784_; lean_object* v_appMap_2785_; lean_object* v_indicesFound_2786_; lean_object* v_toProcess_2787_; lean_object* v_internalizing_2788_; uint8_t v_inconsistent_2789_; lean_object* v_nextIdx_2790_; lean_object* v_newRawFacts_2791_; lean_object* v_facts_2792_; lean_object* v_extThms_2793_; lean_object* v_numExtInstances_2794_; lean_object* v_ematch_2795_; lean_object* v_inj_2796_; lean_object* v_split_2797_; lean_object* v_clean_2798_; lean_object* v_sstates_2799_; lean_object* v_goalStack_2800_; uint64_t v_introBase_2801_; lean_object* v_numIntros_2802_; lean_object* v_relevance_2803_; lean_object* v___x_2805_; uint8_t v_isShared_2806_; uint8_t v_isSharedCheck_2852_; 
v_nextDeclIdx_2780_ = lean_ctor_get(v_toGoalState_2775_, 0);
v_enodeMap_2781_ = lean_ctor_get(v_toGoalState_2775_, 1);
v_exprs_2782_ = lean_ctor_get(v_toGoalState_2775_, 2);
v_parents_2783_ = lean_ctor_get(v_toGoalState_2775_, 3);
v_congrTable_2784_ = lean_ctor_get(v_toGoalState_2775_, 4);
v_appMap_2785_ = lean_ctor_get(v_toGoalState_2775_, 5);
v_indicesFound_2786_ = lean_ctor_get(v_toGoalState_2775_, 6);
v_toProcess_2787_ = lean_ctor_get(v_toGoalState_2775_, 7);
v_internalizing_2788_ = lean_ctor_get(v_toGoalState_2775_, 8);
v_inconsistent_2789_ = lean_ctor_get_uint8(v_toGoalState_2775_, sizeof(void*)*22 + 8);
v_nextIdx_2790_ = lean_ctor_get(v_toGoalState_2775_, 9);
v_newRawFacts_2791_ = lean_ctor_get(v_toGoalState_2775_, 10);
v_facts_2792_ = lean_ctor_get(v_toGoalState_2775_, 11);
v_extThms_2793_ = lean_ctor_get(v_toGoalState_2775_, 12);
v_numExtInstances_2794_ = lean_ctor_get(v_toGoalState_2775_, 13);
v_ematch_2795_ = lean_ctor_get(v_toGoalState_2775_, 14);
v_inj_2796_ = lean_ctor_get(v_toGoalState_2775_, 15);
v_split_2797_ = lean_ctor_get(v_toGoalState_2775_, 16);
v_clean_2798_ = lean_ctor_get(v_toGoalState_2775_, 17);
v_sstates_2799_ = lean_ctor_get(v_toGoalState_2775_, 18);
v_goalStack_2800_ = lean_ctor_get(v_toGoalState_2775_, 19);
v_introBase_2801_ = lean_ctor_get_uint64(v_toGoalState_2775_, sizeof(void*)*22);
v_numIntros_2802_ = lean_ctor_get(v_toGoalState_2775_, 20);
v_relevance_2803_ = lean_ctor_get(v_toGoalState_2775_, 21);
v_isSharedCheck_2852_ = !lean_is_exclusive(v_toGoalState_2775_);
if (v_isSharedCheck_2852_ == 0)
{
v___x_2805_ = v_toGoalState_2775_;
v_isShared_2806_ = v_isSharedCheck_2852_;
goto v_resetjp_2804_;
}
else
{
lean_inc(v_relevance_2803_);
lean_inc(v_numIntros_2802_);
lean_inc(v_goalStack_2800_);
lean_inc(v_sstates_2799_);
lean_inc(v_clean_2798_);
lean_inc(v_split_2797_);
lean_inc(v_inj_2796_);
lean_inc(v_ematch_2795_);
lean_inc(v_numExtInstances_2794_);
lean_inc(v_extThms_2793_);
lean_inc(v_facts_2792_);
lean_inc(v_newRawFacts_2791_);
lean_inc(v_nextIdx_2790_);
lean_inc(v_internalizing_2788_);
lean_inc(v_toProcess_2787_);
lean_inc(v_indicesFound_2786_);
lean_inc(v_appMap_2785_);
lean_inc(v_congrTable_2784_);
lean_inc(v_parents_2783_);
lean_inc(v_exprs_2782_);
lean_inc(v_enodeMap_2781_);
lean_inc(v_nextDeclIdx_2780_);
lean_dec(v_toGoalState_2775_);
v___x_2805_ = lean_box(0);
v_isShared_2806_ = v_isSharedCheck_2852_;
goto v_resetjp_2804_;
}
v_resetjp_2804_:
{
lean_object* v___x_2807_; lean_object* v___x_2808_; lean_object* v___x_2810_; 
v___x_2807_ = lean_box(0);
lean_inc_ref(v_self_2722_);
v___x_2808_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v_enodeMap_2781_, v_congrTable_2784_, v_self_2722_, v___x_2807_);
if (v_isShared_2806_ == 0)
{
lean_ctor_set(v___x_2805_, 4, v___x_2808_);
v___x_2810_ = v___x_2805_;
goto v_reusejp_2809_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v_nextDeclIdx_2780_);
lean_ctor_set(v_reuseFailAlloc_2851_, 1, v_enodeMap_2781_);
lean_ctor_set(v_reuseFailAlloc_2851_, 2, v_exprs_2782_);
lean_ctor_set(v_reuseFailAlloc_2851_, 3, v_parents_2783_);
lean_ctor_set(v_reuseFailAlloc_2851_, 4, v___x_2808_);
lean_ctor_set(v_reuseFailAlloc_2851_, 5, v_appMap_2785_);
lean_ctor_set(v_reuseFailAlloc_2851_, 6, v_indicesFound_2786_);
lean_ctor_set(v_reuseFailAlloc_2851_, 7, v_toProcess_2787_);
lean_ctor_set(v_reuseFailAlloc_2851_, 8, v_internalizing_2788_);
lean_ctor_set(v_reuseFailAlloc_2851_, 9, v_nextIdx_2790_);
lean_ctor_set(v_reuseFailAlloc_2851_, 10, v_newRawFacts_2791_);
lean_ctor_set(v_reuseFailAlloc_2851_, 11, v_facts_2792_);
lean_ctor_set(v_reuseFailAlloc_2851_, 12, v_extThms_2793_);
lean_ctor_set(v_reuseFailAlloc_2851_, 13, v_numExtInstances_2794_);
lean_ctor_set(v_reuseFailAlloc_2851_, 14, v_ematch_2795_);
lean_ctor_set(v_reuseFailAlloc_2851_, 15, v_inj_2796_);
lean_ctor_set(v_reuseFailAlloc_2851_, 16, v_split_2797_);
lean_ctor_set(v_reuseFailAlloc_2851_, 17, v_clean_2798_);
lean_ctor_set(v_reuseFailAlloc_2851_, 18, v_sstates_2799_);
lean_ctor_set(v_reuseFailAlloc_2851_, 19, v_goalStack_2800_);
lean_ctor_set(v_reuseFailAlloc_2851_, 20, v_numIntros_2802_);
lean_ctor_set(v_reuseFailAlloc_2851_, 21, v_relevance_2803_);
lean_ctor_set_uint8(v_reuseFailAlloc_2851_, sizeof(void*)*22 + 8, v_inconsistent_2789_);
lean_ctor_set_uint64(v_reuseFailAlloc_2851_, sizeof(void*)*22, v_introBase_2801_);
v___x_2810_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2809_;
}
v_reusejp_2809_:
{
lean_object* v___x_2812_; 
if (v_isShared_2779_ == 0)
{
lean_ctor_set(v___x_2778_, 0, v___x_2810_);
v___x_2812_ = v___x_2778_;
goto v_reusejp_2811_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___x_2810_);
lean_ctor_set(v_reuseFailAlloc_2850_, 1, v_mvarId_2776_);
v___x_2812_ = v_reuseFailAlloc_2850_;
goto v_reusejp_2811_;
}
v_reusejp_2811_:
{
lean_object* v___x_2813_; lean_object* v___x_2814_; lean_object* v___y_2815_; uint8_t v___y_2816_; 
v___x_2813_ = lean_st_ref_put(v___y_2707_, v___x_2812_);
lean_inc_ref(v_rootNew_2704_);
lean_inc_ref(v_next_2723_);
lean_inc_ref_n(v_self_2722_, 3);
v___x_2814_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v___x_2814_, 0, v_self_2722_);
lean_ctor_set(v___x_2814_, 1, v_next_2723_);
lean_ctor_set(v___x_2814_, 2, v_rootNew_2704_);
lean_ctor_set(v___x_2814_, 3, v_self_2722_);
lean_ctor_set(v___x_2814_, 4, v_target_x3f_2725_);
lean_ctor_set(v___x_2814_, 5, v_proof_x3f_2726_);
lean_ctor_set(v___x_2814_, 6, v_size_2728_);
lean_ctor_set(v___x_2814_, 7, v_idx_2733_);
lean_ctor_set(v___x_2814_, 8, v_generation_2734_);
lean_ctor_set(v___x_2814_, 9, v_mt_2735_);
lean_ctor_set(v___x_2814_, 10, v_sTerms_2736_);
lean_ctor_set(v___x_2814_, 11, v_ematchDiagSource_2738_);
lean_ctor_set_uint8(v___x_2814_, sizeof(void*)*12, v_flipped_2727_);
lean_ctor_set_uint8(v___x_2814_, sizeof(void*)*12 + 1, v_interpreted_2729_);
lean_ctor_set_uint8(v___x_2814_, sizeof(void*)*12 + 2, v_ctor_2730_);
lean_ctor_set_uint8(v___x_2814_, sizeof(void*)*12 + 3, v_hasLambdas_2731_);
lean_ctor_set_uint8(v___x_2814_, sizeof(void*)*12 + 4, v_heqProofs_2732_);
lean_ctor_set_uint8(v___x_2814_, sizeof(void*)*12 + 5, v_funCC_2737_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_setENode___redArg(v_self_2722_, v___x_2814_, v___y_2707_);
v___y_2815_ = _res.v0;
v___y_2816_ = _res.v1;
}
if (v___y_2816_ == 0)
{
lean_object* v___x_2817_; lean_object* v___y_2818_; uint8_t v___y_2819_; 
lean_dec(v___y_2815_);
v___x_2817_ = lean_st_ref_get(v___y_2707_);
lean_inc(v_fst_2770_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_2817_, v_fst_2770_, v___y_2709_, v___y_2710_, v___y_2711_, v___y_2712_);
v___y_2818_ = _res.v0;
v___y_2819_ = _res.v1;
}
lean_dec(v___x_2817_);
if (v___y_2819_ == 0)
{
lean_object* v_self_2820_; lean_object* v_next_2821_; lean_object* v_root_2822_; lean_object* v_target_x3f_2823_; lean_object* v_proof_x3f_2824_; uint8_t v_flipped_2825_; lean_object* v_size_2826_; uint8_t v_interpreted_2827_; uint8_t v_ctor_2828_; uint8_t v_hasLambdas_2829_; uint8_t v_heqProofs_2830_; lean_object* v_idx_2831_; lean_object* v_generation_2832_; lean_object* v_mt_2833_; lean_object* v_sTerms_2834_; uint8_t v_funCC_2835_; lean_object* v_ematchDiagSource_2836_; lean_object* v___x_2838_; uint8_t v_isShared_2839_; uint8_t v_isSharedCheck_2846_; 
v_self_2820_ = lean_ctor_get(v___y_2818_, 0);
v_next_2821_ = lean_ctor_get(v___y_2818_, 1);
v_root_2822_ = lean_ctor_get(v___y_2818_, 2);
v_target_x3f_2823_ = lean_ctor_get(v___y_2818_, 4);
v_proof_x3f_2824_ = lean_ctor_get(v___y_2818_, 5);
v_flipped_2825_ = lean_ctor_get_uint8(v___y_2818_, sizeof(void*)*12);
v_size_2826_ = lean_ctor_get(v___y_2818_, 6);
v_interpreted_2827_ = lean_ctor_get_uint8(v___y_2818_, sizeof(void*)*12 + 1);
v_ctor_2828_ = lean_ctor_get_uint8(v___y_2818_, sizeof(void*)*12 + 2);
v_hasLambdas_2829_ = lean_ctor_get_uint8(v___y_2818_, sizeof(void*)*12 + 3);
v_heqProofs_2830_ = lean_ctor_get_uint8(v___y_2818_, sizeof(void*)*12 + 4);
v_idx_2831_ = lean_ctor_get(v___y_2818_, 7);
v_generation_2832_ = lean_ctor_get(v___y_2818_, 8);
v_mt_2833_ = lean_ctor_get(v___y_2818_, 9);
v_sTerms_2834_ = lean_ctor_get(v___y_2818_, 10);
v_funCC_2835_ = lean_ctor_get_uint8(v___y_2818_, sizeof(void*)*12 + 5);
v_ematchDiagSource_2836_ = lean_ctor_get(v___y_2818_, 11);
v_isSharedCheck_2846_ = !lean_is_exclusive(v___y_2818_);
if (v_isSharedCheck_2846_ == 0)
{
lean_object* v_unused_2847_; 
v_unused_2847_ = lean_ctor_get(v___y_2818_, 3);
lean_dec(v_unused_2847_);
v___x_2838_ = v___y_2818_;
v_isShared_2839_ = v_isSharedCheck_2846_;
goto v_resetjp_2837_;
}
else
{
lean_inc(v_ematchDiagSource_2836_);
lean_inc(v_sTerms_2834_);
lean_inc(v_mt_2833_);
lean_inc(v_generation_2832_);
lean_inc(v_idx_2831_);
lean_inc(v_size_2826_);
lean_inc(v_proof_x3f_2824_);
lean_inc(v_target_x3f_2823_);
lean_inc(v_root_2822_);
lean_inc(v_next_2821_);
lean_inc(v_self_2820_);
lean_dec(v___y_2818_);
v___x_2838_ = lean_box(0);
v_isShared_2839_ = v_isSharedCheck_2846_;
goto v_resetjp_2837_;
}
v_resetjp_2837_:
{
lean_object* v___x_2841_; 
if (v_isShared_2839_ == 0)
{
lean_ctor_set(v___x_2838_, 3, v_self_2722_);
v___x_2841_ = v___x_2838_;
goto v_reusejp_2840_;
}
else
{
lean_object* v_reuseFailAlloc_2845_; 
v_reuseFailAlloc_2845_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_2845_, 0, v_self_2820_);
lean_ctor_set(v_reuseFailAlloc_2845_, 1, v_next_2821_);
lean_ctor_set(v_reuseFailAlloc_2845_, 2, v_root_2822_);
lean_ctor_set(v_reuseFailAlloc_2845_, 3, v_self_2722_);
lean_ctor_set(v_reuseFailAlloc_2845_, 4, v_target_x3f_2823_);
lean_ctor_set(v_reuseFailAlloc_2845_, 5, v_proof_x3f_2824_);
lean_ctor_set(v_reuseFailAlloc_2845_, 6, v_size_2826_);
lean_ctor_set(v_reuseFailAlloc_2845_, 7, v_idx_2831_);
lean_ctor_set(v_reuseFailAlloc_2845_, 8, v_generation_2832_);
lean_ctor_set(v_reuseFailAlloc_2845_, 9, v_mt_2833_);
lean_ctor_set(v_reuseFailAlloc_2845_, 10, v_sTerms_2834_);
lean_ctor_set(v_reuseFailAlloc_2845_, 11, v_ematchDiagSource_2836_);
lean_ctor_set_uint8(v_reuseFailAlloc_2845_, sizeof(void*)*12, v_flipped_2825_);
lean_ctor_set_uint8(v_reuseFailAlloc_2845_, sizeof(void*)*12 + 1, v_interpreted_2827_);
lean_ctor_set_uint8(v_reuseFailAlloc_2845_, sizeof(void*)*12 + 2, v_ctor_2828_);
lean_ctor_set_uint8(v_reuseFailAlloc_2845_, sizeof(void*)*12 + 3, v_hasLambdas_2829_);
lean_ctor_set_uint8(v_reuseFailAlloc_2845_, sizeof(void*)*12 + 4, v_heqProofs_2830_);
lean_ctor_set_uint8(v_reuseFailAlloc_2845_, sizeof(void*)*12 + 5, v_funCC_2835_);
v___x_2841_ = v_reuseFailAlloc_2845_;
goto v_reusejp_2840_;
}
v_reusejp_2840_:
{
lean_object* v___y_2842_; uint8_t v___y_2843_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_setENode___redArg(v_fst_2770_, v___x_2841_, v___y_2707_);
v___y_2842_ = _res.v0;
v___y_2843_ = _res.v1;
}
if (v___y_2843_ == 0)
{
lean_dec(v___y_2842_);
goto v___jp_2742_;
}
else
{
uint8_t v_tag_2844_; 
lean_dec_ref(v_next_2723_);
lean_del_object(v___x_2716_);
lean_dec(v_snd_2714_);
lean_dec_ref(v_rootNew_2704_);
v_tag_2844_ = 1;
struct lean_results_1 _res = {v___y_2842_, v_tag_2844_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2848_; 
lean_dec(v_fst_2770_);
lean_dec_ref(v_next_2723_);
lean_dec_ref(v_self_2722_);
lean_del_object(v___x_2716_);
lean_dec(v_snd_2714_);
lean_dec_ref(v_rootNew_2704_);
v_tag_2848_ = 1;
struct lean_results_1 _res = {v___y_2818_, v_tag_2848_};
return _res;
}
}
else
{
uint8_t v_tag_2849_; 
lean_dec(v_fst_2770_);
lean_dec_ref(v_next_2723_);
lean_dec_ref(v_self_2722_);
lean_del_object(v___x_2716_);
lean_dec(v_snd_2714_);
lean_dec_ref(v_rootNew_2704_);
v_tag_2849_ = 1;
struct lean_results_1 _res = {v___y_2815_, v_tag_2849_};
return _res;
}
}
}
}
}
}
else
{
lean_dec(v_fst_2770_);
lean_dec(v_ematchDiagSource_2738_);
lean_dec(v_sTerms_2736_);
lean_dec(v_mt_2735_);
lean_dec(v_generation_2734_);
lean_dec(v_idx_2733_);
lean_dec(v_size_2728_);
lean_dec(v_proof_x3f_2726_);
lean_dec(v_target_x3f_2725_);
lean_dec_ref(v_self_2722_);
goto v___jp_2742_;
}
}
else
{
uint8_t v_tag_2854_; 
lean_dec(v_fst_2770_);
lean_dec(v_ematchDiagSource_2738_);
lean_dec(v_sTerms_2736_);
lean_dec(v_mt_2735_);
lean_dec(v_generation_2734_);
lean_dec(v_idx_2733_);
lean_dec(v_size_2728_);
lean_dec(v_proof_x3f_2726_);
lean_dec(v_target_x3f_2725_);
lean_dec_ref(v_next_2723_);
lean_dec_ref(v_self_2722_);
lean_del_object(v___x_2716_);
lean_dec(v_snd_2714_);
lean_dec_ref(v_rootNew_2704_);
v_tag_2854_ = 1;
struct lean_results_1 _res = {v___y_2771_, v_tag_2854_};
return _res;
}
}
else
{
lean_dec(v_ematchDiagSource_2738_);
lean_dec(v_sTerms_2736_);
lean_dec(v_mt_2735_);
lean_dec(v_generation_2734_);
lean_dec(v_idx_2733_);
lean_dec(v_size_2728_);
lean_dec(v_proof_x3f_2726_);
lean_dec(v_target_x3f_2725_);
lean_dec_ref(v_self_2722_);
goto v___jp_2742_;
}
}
else
{
lean_dec(v_ematchDiagSource_2738_);
lean_dec(v_sTerms_2736_);
lean_dec(v_mt_2735_);
lean_dec(v_generation_2734_);
lean_dec(v_idx_2733_);
lean_dec(v_size_2728_);
lean_dec(v_proof_x3f_2726_);
lean_dec(v_target_x3f_2725_);
lean_dec_ref(v_self_2722_);
goto v___jp_2742_;
}
}
}
}
else
{
uint8_t v_tag_2855_; 
lean_dec_ref(v___x_2757_);
lean_dec(v_ematchDiagSource_2738_);
lean_dec(v_sTerms_2736_);
lean_dec(v_mt_2735_);
lean_dec(v_generation_2734_);
lean_dec(v_idx_2733_);
lean_dec(v_size_2728_);
lean_dec(v_proof_x3f_2726_);
lean_dec(v_target_x3f_2725_);
lean_dec_ref(v_next_2723_);
lean_dec_ref(v_self_2722_);
lean_del_object(v___x_2716_);
lean_dec(v_snd_2714_);
lean_dec_ref(v_rootNew_2704_);
v_tag_2855_ = 1;
struct lean_results_1 _res = {v___y_2758_, v_tag_2855_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2859_; 
lean_del_object(v___x_2716_);
lean_dec(v_snd_2714_);
lean_dec_ref(v_rootNew_2704_);
v_tag_2859_ = 1;
struct lean_results_1 _res = {v___y_2720_, v_tag_2859_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___boxed(lean_object* v_lhs_2862_, lean_object* v_rootNew_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_, lean_object* v___y_2868_, lean_object* v___y_2869_, lean_object* v___y_2870_, lean_object* v___y_2871_, lean_object* v___y_2872_){
_start:
{
uint8_t v_a_25966__boxed_2873_; lean_object* v_res_2874_; 
v_a_25966__boxed_2873_ = lean_unbox(v_a_2864_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_2862_, v_rootNew_2863_, v_a_25966__boxed_2873_, v_a_2865_, v___y_2866_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_, v___y_2871_);
v_res_2874_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2874_, 0, _res.v0);
}
lean_dec(v___y_2871_);
lean_dec_ref(v___y_2870_);
lean_dec(v___y_2869_);
lean_dec_ref(v___y_2868_);
lean_dec_ref(v___y_2867_);
lean_dec(v___y_2866_);
lean_dec_ref(v_lhs_2862_);
return v_res_2874_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(lean_object* v_lhs_2875_, lean_object* v_rootNew_2876_, lean_object* v_a_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_, lean_object* v_a_2880_, lean_object* v_a_2881_, lean_object* v_a_2882_, lean_object* v_a_2883_, lean_object* v_a_2884_, lean_object* v_a_2885_, lean_object* v_a_2886_){
_start:
{
lean_object* v___y_2888_; uint8_t v___y_2889_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_isFalseExpr___redArg(v_rootNew_2876_, v_a_2881_);
v___y_2888_ = _res.v0;
v___y_2889_ = _res.v1;
}
if (v___y_2889_ == 0)
{
lean_object* v___x_2890_; lean_object* v___x_2891_; uint8_t v___x_2892_; lean_object* v___y_2893_; uint8_t v___y_2894_; 
v___x_2890_ = lean_box(0);
lean_inc_ref(v_lhs_2875_);
v___x_2891_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2891_, 0, v___x_2890_);
lean_ctor_set(v___x_2891_, 1, v_lhs_2875_);
v___x_2892_ = lean_unbox(v___y_2888_);
lean_dec(v___y_2888_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_2875_, v_rootNew_2876_, v___x_2892_, v___x_2891_, v_a_2877_, v_a_2881_, v_a_2883_, v_a_2884_, v_a_2885_, v_a_2886_);
v___y_2893_ = _res.v0;
v___y_2894_ = _res.v1;
}
lean_dec_ref(v_lhs_2875_);
if (v___y_2894_ == 0)
{
lean_object* v_fst_2895_; 
v_fst_2895_ = lean_ctor_get(v___y_2893_, 0);
lean_inc(v_fst_2895_);
lean_dec(v___y_2893_);
if (!lean_is_scalar(v_fst_2895_))
{
lean_object* v_val_2898_; uint8_t v_tag_2899_; 
v_val_2898_ = lean_ctor_get(v_fst_2895_, 0);
lean_inc(v_val_2898_);
lean_dec_ref_known(v_fst_2895_, 1);
v_tag_2899_ = 0;
struct lean_results_1 _res = {v_val_2898_, v_tag_2899_};
return _res;
}
else
{
lean_object* v___x_2896_; uint8_t v_tag_2897_; 
v___x_2896_ = lean_box(0);
v_tag_2897_ = 0;
struct lean_results_1 _res = {v___x_2896_, v_tag_2897_};
return _res;
}
}
else
{
uint8_t v_tag_2900_; 
v_tag_2900_ = 1;
struct lean_results_1 _res = {v___y_2893_, v_tag_2900_};
return _res;
}
}
else
{
uint8_t v_tag_2901_; 
lean_dec_ref(v_rootNew_2876_);
lean_dec_ref(v_lhs_2875_);
v_tag_2901_ = 1;
struct lean_results_1 _res = {v___y_2888_, v_tag_2901_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots___boxed(lean_object* v_lhs_2902_, lean_object* v_rootNew_2903_, lean_object* v_a_2904_, lean_object* v_a_2905_, lean_object* v_a_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_){
_start:
{
lean_object* v_res_2915_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(v_lhs_2902_, v_rootNew_2903_, v_a_2904_, v_a_2905_, v_a_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_);
v_res_2915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2915_, 0, _res.v0);
}
lean_dec(v_a_2913_);
lean_dec_ref(v_a_2912_);
lean_dec(v_a_2911_);
lean_dec_ref(v_a_2910_);
lean_dec(v_a_2909_);
lean_dec_ref(v_a_2908_);
lean_dec(v_a_2907_);
lean_dec_ref(v_a_2906_);
lean_dec(v_a_2905_);
lean_dec(v_a_2904_);
return v_res_2915_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0(lean_object* v___x_2916_, lean_object* v_00_u03b2_2917_, lean_object* v_x_2918_, lean_object* v_x_2919_){
_start:
{
lean_object* v___x_2920_; 
v___x_2920_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v___x_2916_, v_x_2918_, v_x_2919_);
return v___x_2920_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___boxed(lean_object* v___x_2921_, lean_object* v_00_u03b2_2922_, lean_object* v_x_2923_, lean_object* v_x_2924_){
_start:
{
lean_object* v_res_2925_; 
v_res_2925_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0(v___x_2921_, v_00_u03b2_2922_, v_x_2923_, v_x_2924_);
lean_dec_ref(v_x_2923_);
lean_dec_ref(v___x_2921_);
return v_res_2925_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1(lean_object* v___x_2926_, lean_object* v_00_u03b2_2927_, lean_object* v_x_2928_, lean_object* v_x_2929_, lean_object* v_x_2930_){
_start:
{
lean_object* v___x_2931_; 
v___x_2931_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v___x_2926_, v_x_2928_, v_x_2929_, v_x_2930_);
return v___x_2931_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___boxed(lean_object* v___x_2932_, lean_object* v_00_u03b2_2933_, lean_object* v_x_2934_, lean_object* v_x_2935_, lean_object* v_x_2936_){
_start:
{
lean_object* v_res_2937_; 
v_res_2937_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1(v___x_2932_, v_00_u03b2_2933_, v_x_2934_, v_x_2935_, v_x_2936_);
lean_dec_ref(v___x_2932_);
return v_res_2937_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2(lean_object* v_lhs_2938_, lean_object* v_rootNew_2939_, uint8_t v_a_2940_, lean_object* v_inst_2941_, lean_object* v_a_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_, lean_object* v___y_2947_, lean_object* v___y_2948_, lean_object* v___y_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_, lean_object* v___y_2952_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_2938_, v_rootNew_2939_, v_a_2940_, v_a_2942_, v___y_2943_, v___y_2947_, v___y_2949_, v___y_2950_, v___y_2951_, v___y_2952_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___boxed(lean_object* v_lhs_2956_, lean_object* v_rootNew_2957_, lean_object* v_a_2958_, lean_object* v_inst_2959_, lean_object* v_a_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_, lean_object* v___y_2967_, lean_object* v___y_2968_, lean_object* v___y_2969_, lean_object* v___y_2970_, lean_object* v___y_2971_){
_start:
{
uint8_t v_a_26227__boxed_2972_; lean_object* v_res_2973_; 
v_a_26227__boxed_2972_ = lean_unbox(v_a_2958_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2(v_lhs_2956_, v_rootNew_2957_, v_a_26227__boxed_2972_, v_inst_2959_, v_a_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_, v___y_2967_, v___y_2968_, v___y_2969_, v___y_2970_);
v_res_2973_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2973_, 0, _res.v0);
}
lean_dec(v___y_2970_);
lean_dec_ref(v___y_2969_);
lean_dec(v___y_2968_);
lean_dec_ref(v___y_2967_);
lean_dec(v___y_2966_);
lean_dec_ref(v___y_2965_);
lean_dec(v___y_2964_);
lean_dec_ref(v___y_2963_);
lean_dec(v___y_2962_);
lean_dec(v___y_2961_);
lean_dec_ref(v_lhs_2956_);
return v_res_2973_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0(lean_object* v___x_2974_, lean_object* v_00_u03b2_2975_, lean_object* v_x_2976_, size_t v_x_2977_, lean_object* v_x_2978_){
_start:
{
lean_object* v___x_2979_; 
lean_inc_ref(v_x_2976_);
v___x_2979_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_2974_, v_x_2976_, v_x_2977_, v_x_2978_);
return v___x_2979_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___boxed(lean_object* v___x_2980_, lean_object* v_00_u03b2_2981_, lean_object* v_x_2982_, lean_object* v_x_2983_, lean_object* v_x_2984_){
_start:
{
size_t v_x_26272__boxed_2985_; lean_object* v_res_2986_; 
v_x_26272__boxed_2985_ = lean_unbox_usize(v_x_2983_);
lean_dec(v_x_2983_);
v_res_2986_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0(v___x_2980_, v_00_u03b2_2981_, v_x_2982_, v_x_26272__boxed_2985_, v_x_2984_);
lean_dec_ref(v_x_2982_);
lean_dec_ref(v___x_2980_);
return v_res_2986_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2(lean_object* v___x_2987_, lean_object* v_00_u03b2_2988_, lean_object* v_x_2989_, size_t v_x_2990_, size_t v_x_2991_, lean_object* v_x_2992_, lean_object* v_x_2993_){
_start:
{
lean_object* v___x_2994_; 
v___x_2994_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2987_, v_x_2989_, v_x_2990_, v_x_2991_, v_x_2992_, v_x_2993_);
return v___x_2994_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___boxed(lean_object* v___x_2995_, lean_object* v_00_u03b2_2996_, lean_object* v_x_2997_, lean_object* v_x_2998_, lean_object* v_x_2999_, lean_object* v_x_3000_, lean_object* v_x_3001_){
_start:
{
size_t v_x_26286__boxed_3002_; size_t v_x_26287__boxed_3003_; lean_object* v_res_3004_; 
v_x_26286__boxed_3002_ = lean_unbox_usize(v_x_2998_);
lean_dec(v_x_2998_);
v_x_26287__boxed_3003_ = lean_unbox_usize(v_x_2999_);
lean_dec(v_x_2999_);
v_res_3004_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2(v___x_2995_, v_00_u03b2_2996_, v_x_2997_, v_x_26286__boxed_3002_, v_x_26287__boxed_3003_, v_x_3000_, v_x_3001_);
lean_dec_ref(v___x_2995_);
return v_res_3004_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3005_, lean_object* v___x_3006_, lean_object* v_keys_3007_, lean_object* v_vals_3008_, lean_object* v_heq_3009_, lean_object* v_k_3010_, lean_object* v_miss_3011_, size_t v_i_3012_){
_start:
{
lean_object* v___x_3013_; 
v___x_3013_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_3006_, v_keys_3007_, v_vals_3008_, v_k_3010_, v_miss_3011_, v_i_3012_);
return v___x_3013_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3014_, lean_object* v___x_3015_, lean_object* v_keys_3016_, lean_object* v_vals_3017_, lean_object* v_heq_3018_, lean_object* v_k_3019_, lean_object* v_miss_3020_, lean_object* v_i_3021_){
_start:
{
size_t v_i_boxed_3022_; lean_object* v_res_3023_; 
v_i_boxed_3022_ = lean_unbox_usize(v_i_3021_);
lean_dec(v_i_3021_);
v_res_3023_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1(v_00_u03b2_3014_, v___x_3015_, v_keys_3016_, v_vals_3017_, v_heq_3018_, v_k_3019_, v_miss_3020_, v_i_boxed_3022_);
lean_dec(v_miss_3020_);
lean_dec_ref(v_vals_3017_);
lean_dec_ref(v_keys_3016_);
lean_dec_ref(v___x_3015_);
return v_res_3023_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4(lean_object* v___x_3024_, lean_object* v_00_u03b2_3025_, lean_object* v_n_3026_, lean_object* v_k_3027_, lean_object* v_v_3028_){
_start:
{
lean_object* v___x_3029_; 
v___x_3029_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_3024_, v_n_3026_, v_k_3027_, v_v_3028_);
return v___x_3029_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___boxed(lean_object* v___x_3030_, lean_object* v_00_u03b2_3031_, lean_object* v_n_3032_, lean_object* v_k_3033_, lean_object* v_v_3034_){
_start:
{
lean_object* v_res_3035_; 
v_res_3035_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4(v___x_3030_, v_00_u03b2_3031_, v_n_3032_, v_k_3033_, v_v_3034_);
lean_dec_ref(v___x_3030_);
return v_res_3035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5(lean_object* v___x_3036_, lean_object* v_00_u03b2_3037_, size_t v_depth_3038_, lean_object* v_keys_3039_, lean_object* v_vals_3040_, lean_object* v_heq_3041_, lean_object* v_i_3042_, lean_object* v_entries_3043_){
_start:
{
lean_object* v___x_3044_; 
v___x_3044_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_3036_, v_depth_3038_, v_keys_3039_, v_vals_3040_, v_i_3042_, v_entries_3043_);
return v___x_3044_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___boxed(lean_object* v___x_3045_, lean_object* v_00_u03b2_3046_, lean_object* v_depth_3047_, lean_object* v_keys_3048_, lean_object* v_vals_3049_, lean_object* v_heq_3050_, lean_object* v_i_3051_, lean_object* v_entries_3052_){
_start:
{
size_t v_depth_boxed_3053_; lean_object* v_res_3054_; 
v_depth_boxed_3053_ = lean_unbox_usize(v_depth_3047_);
lean_dec(v_depth_3047_);
v_res_3054_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5(v___x_3045_, v_00_u03b2_3046_, v_depth_boxed_3053_, v_keys_3048_, v_vals_3049_, v_heq_3050_, v_i_3051_, v_entries_3052_);
lean_dec_ref(v_vals_3049_);
lean_dec_ref(v_keys_3048_);
lean_dec_ref(v___x_3045_);
return v_res_3054_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6(lean_object* v___x_3055_, lean_object* v_00_u03b2_3056_, lean_object* v_x_3057_, lean_object* v_x_3058_, lean_object* v_x_3059_, lean_object* v_x_3060_){
_start:
{
lean_object* v___x_3061_; 
v___x_3061_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_3055_, v_x_3057_, v_x_3058_, v_x_3059_, v_x_3060_);
return v___x_3061_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v___x_3062_, lean_object* v_00_u03b2_3063_, lean_object* v_x_3064_, lean_object* v_x_3065_, lean_object* v_x_3066_, lean_object* v_x_3067_){
_start:
{
lean_object* v_res_3068_; 
v_res_3068_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6(v___x_3062_, v_00_u03b2_3063_, v_x_3064_, v_x_3065_, v_x_3066_, v_x_3067_);
lean_dec_ref(v___x_3062_);
return v_res_3068_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(lean_object* v_as_x27_3069_, lean_object* v_b_3070_, lean_object* v___y_3071_, lean_object* v___y_3072_, lean_object* v___y_3073_, lean_object* v___y_3074_, lean_object* v___y_3075_, lean_object* v___y_3076_, lean_object* v___y_3077_, lean_object* v___y_3078_, lean_object* v___y_3079_, lean_object* v___y_3080_){
_start:
{
if (!lean_is_scalar(v_as_x27_3069_))
{
lean_object* v_head_3083_; lean_object* v_tail_3084_; lean_object* v___x_3085_; lean_object* v___y_3086_; uint8_t v___y_3087_; 
v_head_3083_ = lean_ctor_get(v_as_x27_3069_, 0);
v_tail_3084_ = lean_ctor_get(v_as_x27_3069_, 1);
v___x_3085_ = lean_box(0);
lean_inc(v_head_3083_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateUp(v_head_3083_, v___y_3071_, v___y_3072_, v___y_3073_, v___y_3074_, v___y_3075_, v___y_3076_, v___y_3077_, v___y_3078_, v___y_3079_, v___y_3080_);
v___y_3086_ = _res.v0;
v___y_3087_ = _res.v1;
}
if (v___y_3087_ == 0)
{
lean_dec(v___y_3086_);
v_as_x27_3069_ = v_tail_3084_;
v_b_3070_ = v___x_3085_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3086_, v___y_3087_};
return _res;
}
}
else
{
uint8_t v_tag_3082_; 
v_tag_3082_ = 0;
struct lean_results_1 _res = {v_b_3070_, v_tag_3082_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg___boxed(lean_object* v_as_x27_3090_, lean_object* v_b_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_, lean_object* v___y_3094_, lean_object* v___y_3095_, lean_object* v___y_3096_, lean_object* v___y_3097_, lean_object* v___y_3098_, lean_object* v___y_3099_, lean_object* v___y_3100_, lean_object* v___y_3101_, lean_object* v___y_3102_){
_start:
{
lean_object* v_res_3103_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v_as_x27_3090_, v_b_3091_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_, v___y_3096_, v___y_3097_, v___y_3098_, v___y_3099_, v___y_3100_, v___y_3101_);
v_res_3103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3103_, 0, _res.v0);
}
lean_dec(v___y_3101_);
lean_dec_ref(v___y_3100_);
lean_dec(v___y_3099_);
lean_dec_ref(v___y_3098_);
lean_dec(v___y_3097_);
lean_dec_ref(v___y_3096_);
lean_dec(v___y_3095_);
lean_dec_ref(v___y_3094_);
lean_dec(v___y_3093_);
lean_dec(v___y_3092_);
lean_dec(v_as_x27_3090_);
return v_res_3103_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(lean_object* v_as_x27_3104_, lean_object* v_b_3105_, lean_object* v___y_3106_, lean_object* v___y_3107_, lean_object* v___y_3108_, lean_object* v___y_3109_, lean_object* v___y_3110_, lean_object* v___y_3111_, lean_object* v___y_3112_, lean_object* v___y_3113_, lean_object* v___y_3114_, lean_object* v___y_3115_){
_start:
{
if (!lean_is_scalar(v_as_x27_3104_))
{
lean_object* v_head_3118_; lean_object* v_tail_3119_; lean_object* v___x_3120_; lean_object* v___y_3121_; uint8_t v___y_3122_; 
v_head_3118_ = lean_ctor_get(v_as_x27_3104_, 0);
v_tail_3119_ = lean_ctor_get(v_as_x27_3104_, 1);
v___x_3120_ = lean_box(0);
lean_inc(v_head_3118_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateDown(v_head_3118_, v___y_3106_, v___y_3107_, v___y_3108_, v___y_3109_, v___y_3110_, v___y_3111_, v___y_3112_, v___y_3113_, v___y_3114_, v___y_3115_);
v___y_3121_ = _res.v0;
v___y_3122_ = _res.v1;
}
if (v___y_3122_ == 0)
{
lean_dec(v___y_3121_);
v_as_x27_3104_ = v_tail_3119_;
v_b_3105_ = v___x_3120_;
goto _start;
}
else
{
struct lean_results_1 _res = {v___y_3121_, v___y_3122_};
return _res;
}
}
else
{
uint8_t v_tag_3117_; 
v_tag_3117_ = 0;
struct lean_results_1 _res = {v_b_3105_, v_tag_3117_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg___boxed(lean_object* v_as_x27_3125_, lean_object* v_b_3126_, lean_object* v___y_3127_, lean_object* v___y_3128_, lean_object* v___y_3129_, lean_object* v___y_3130_, lean_object* v___y_3131_, lean_object* v___y_3132_, lean_object* v___y_3133_, lean_object* v___y_3134_, lean_object* v___y_3135_, lean_object* v___y_3136_, lean_object* v___y_3137_){
_start:
{
lean_object* v_res_3138_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v_as_x27_3125_, v_b_3126_, v___y_3127_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_, v___y_3132_, v___y_3133_, v___y_3134_, v___y_3135_, v___y_3136_);
v_res_3138_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3138_, 0, _res.v0);
}
lean_dec(v___y_3136_);
lean_dec_ref(v___y_3135_);
lean_dec(v___y_3134_);
lean_dec_ref(v___y_3133_);
lean_dec(v___y_3132_);
lean_dec_ref(v___y_3131_);
lean_dec(v___y_3130_);
lean_dec_ref(v___y_3129_);
lean_dec(v___y_3128_);
lean_dec(v___y_3127_);
lean_dec(v_as_x27_3125_);
return v_res_3138_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1(void){
_start:
{
lean_object* v_cls_3142_; lean_object* v___x_3143_; lean_object* v___x_3144_; 
v_cls_3142_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_3143_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_3144_ = l_Lean_Name_append(v___x_3143_, v_cls_3142_);
return v___x_3144_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3(void){
_start:
{
lean_object* v___x_3146_; lean_object* v___x_3147_; 
v___x_3146_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__2));
v___x_3147_ = l_Lean_stringToMessageData(v___x_3146_);
return v___x_3147_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5(void){
_start:
{
lean_object* v___x_3149_; lean_object* v___x_3150_; 
v___x_3149_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__4));
v___x_3150_ = l_Lean_stringToMessageData(v___x_3149_);
return v___x_3150_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7(void){
_start:
{
lean_object* v___x_3152_; lean_object* v___x_3153_; 
v___x_3152_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__6));
v___x_3153_ = l_Lean_stringToMessageData(v___x_3152_);
return v___x_3153_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9(void){
_start:
{
lean_object* v___x_3155_; lean_object* v___x_3156_; 
v___x_3155_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__8));
v___x_3156_ = l_Lean_stringToMessageData(v___x_3155_);
return v___x_3156_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(lean_object* v_proof_3157_, uint8_t v_isHEq_3158_, lean_object* v_lhs_3159_, lean_object* v_rhs_3160_, lean_object* v_lhsNode_3161_, lean_object* v_rhsNode_3162_, lean_object* v_lhsRoot_3163_, lean_object* v_rhsRoot_3164_, uint8_t v_flipped_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_, lean_object* v_a_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_){
_start:
{
lean_object* v___y_3178_; lean_object* v___y_3179_; lean_object* v___y_3180_; lean_object* v___y_3181_; lean_object* v___y_3182_; lean_object* v___y_3183_; lean_object* v___y_3184_; lean_object* v___y_3185_; lean_object* v___y_3186_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; lean_object* v___y_3190_; lean_object* v___y_3191_; lean_object* v___y_3192_; lean_object* v___y_3193_; lean_object* v___y_3215_; lean_object* v___y_3216_; uint8_t v___y_3217_; lean_object* v___y_3218_; lean_object* v___y_3219_; lean_object* v___y_3220_; lean_object* v___y_3221_; lean_object* v___y_3222_; lean_object* v___y_3223_; lean_object* v___y_3224_; lean_object* v___y_3225_; lean_object* v___y_3226_; lean_object* v___y_3227_; lean_object* v___y_3228_; lean_object* v___y_3229_; lean_object* v___y_3230_; lean_object* v___y_3231_; lean_object* v___y_3232_; lean_object* v___y_3233_; lean_object* v___y_3234_; uint8_t v___y_3235_; uint8_t v___y_3236_; lean_object* v___y_3237_; lean_object* v___y_3238_; lean_object* v___y_3239_; lean_object* v___y_3240_; lean_object* v___y_3241_; uint8_t v___y_3242_; lean_object* v___y_3243_; lean_object* v___y_3244_; lean_object* v___y_3245_; lean_object* v___y_3246_; lean_object* v___y_3247_; lean_object* v___y_3248_; lean_object* v___y_3249_; uint8_t v___y_3250_; uint8_t v___y_3251_; lean_object* v___y_3273_; lean_object* v___y_3274_; lean_object* v___y_3275_; lean_object* v___y_3276_; lean_object* v___y_3277_; lean_object* v___y_3278_; lean_object* v___y_3279_; lean_object* v___y_3280_; lean_object* v___y_3281_; lean_object* v___y_3282_; lean_object* v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3286_; lean_object* v___y_3287_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; uint8_t v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; uint8_t v___y_3295_; lean_object* v___y_3318_; lean_object* v___y_3319_; lean_object* v___y_3320_; lean_object* v___y_3321_; lean_object* v___y_3322_; lean_object* v___y_3323_; uint8_t v___y_3324_; lean_object* v___y_3325_; lean_object* v___y_3326_; lean_object* v___y_3327_; uint8_t v___y_3328_; lean_object* v___y_3329_; lean_object* v___y_3330_; lean_object* v___y_3331_; lean_object* v___y_3332_; lean_object* v___y_3333_; lean_object* v___y_3334_; lean_object* v___y_3335_; lean_object* v___y_3336_; lean_object* v___y_3337_; lean_object* v___y_3338_; lean_object* v___y_3339_; lean_object* v_toCold_3388_; lean_object* v_options_3389_; lean_object* v_inheritedTraceOptions_3390_; uint8_t v_hasTrace_3391_; lean_object* v_cls_3392_; lean_object* v___y_3394_; lean_object* v___y_3395_; lean_object* v___y_3396_; lean_object* v___y_3397_; lean_object* v_fns_u2082_3398_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v___y_3402_; lean_object* v___y_3403_; lean_object* v___y_3404_; lean_object* v___y_3405_; lean_object* v___y_3406_; lean_object* v___y_3407_; lean_object* v___y_3408_; lean_object* v___y_3450_; lean_object* v___y_3451_; lean_object* v___y_3452_; lean_object* v_fns_u2081_3453_; lean_object* v___y_3454_; lean_object* v___y_3455_; lean_object* v___y_3456_; lean_object* v___y_3457_; lean_object* v___y_3458_; lean_object* v___y_3459_; lean_object* v___y_3460_; lean_object* v___y_3461_; lean_object* v___y_3462_; lean_object* v___y_3463_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3477_; lean_object* v___y_3478_; lean_object* v___y_3479_; lean_object* v___y_3480_; lean_object* v___y_3481_; lean_object* v___y_3482_; 
v_toCold_3388_ = lean_ctor_get(v_a_3174_, 0);
v_options_3389_ = lean_ctor_get(v_toCold_3388_, 2);
v_inheritedTraceOptions_3390_ = lean_ctor_get(v_toCold_3388_, 11);
v_hasTrace_3391_ = lean_ctor_get_uint8(v_options_3389_, sizeof(void*)*1);
v_cls_3392_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
if (v_hasTrace_3391_ == 0)
{
v___y_3473_ = v_a_3166_;
v___y_3474_ = v_a_3167_;
v___y_3475_ = v_a_3168_;
v___y_3476_ = v_a_3169_;
v___y_3477_ = v_a_3170_;
v___y_3478_ = v_a_3171_;
v___y_3479_ = v_a_3172_;
v___y_3480_ = v_a_3173_;
v___y_3481_ = v_a_3174_;
v___y_3482_ = v_a_3175_;
goto v___jp_3472_;
}
else
{
lean_object* v___x_3527_; uint8_t v___x_3528_; 
v___x_3527_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_3528_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3390_, v_options_3389_, v___x_3527_);
if (v___x_3528_ == 0)
{
v___y_3473_ = v_a_3166_;
v___y_3474_ = v_a_3167_;
v___y_3475_ = v_a_3168_;
v___y_3476_ = v_a_3169_;
v___y_3477_ = v_a_3170_;
v___y_3478_ = v_a_3171_;
v___y_3479_ = v_a_3172_;
v___y_3480_ = v_a_3173_;
v___y_3481_ = v_a_3174_;
v___y_3482_ = v_a_3175_;
goto v___jp_3472_;
}
else
{
lean_object* v___y_3529_; uint8_t v___y_3530_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_, v_a_3171_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
v___y_3529_ = _res.v0;
v___y_3530_ = _res.v1;
}
if (v___y_3530_ == 0)
{
lean_object* v___y_3531_; uint8_t v___y_3532_; 
lean_dec(v___y_3529_);
lean_inc_ref(v_lhs_3159_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_3159_, v_a_3166_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
v___y_3531_ = _res.v0;
v___y_3532_ = _res.v1;
}
if (v___y_3532_ == 0)
{
lean_object* v___y_3533_; uint8_t v___y_3534_; 
lean_inc_ref(v_rhs_3160_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef___redArg(v_rhs_3160_, v_a_3166_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
v___y_3533_ = _res.v0;
v___y_3534_ = _res.v1;
}
if (v___y_3534_ == 0)
{
lean_object* v___x_3535_; lean_object* v___x_3536_; lean_object* v___x_3537_; lean_object* v___x_3538_; lean_object* v___x_3539_; lean_object* v___y_3540_; uint8_t v___y_3541_; 
v___x_3535_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7);
v___x_3536_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3536_, 0, v___x_3535_);
lean_ctor_set(v___x_3536_, 1, v___y_3531_);
v___x_3537_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9);
v___x_3538_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3538_, 0, v___x_3536_);
lean_ctor_set(v___x_3538_, 1, v___x_3537_);
v___x_3539_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3539_, 0, v___x_3538_);
lean_ctor_set(v___x_3539_, 1, v___y_3533_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_3392_, v___x_3539_, v_a_3172_, v_a_3173_, v_a_3174_, v_a_3175_);
v___y_3540_ = _res.v0;
v___y_3541_ = _res.v1;
}
if (v___y_3541_ == 0)
{
lean_dec(v___y_3540_);
v___y_3473_ = v_a_3166_;
v___y_3474_ = v_a_3167_;
v___y_3475_ = v_a_3168_;
v___y_3476_ = v_a_3169_;
v___y_3477_ = v_a_3170_;
v___y_3478_ = v_a_3171_;
v___y_3479_ = v_a_3172_;
v___y_3480_ = v_a_3173_;
v___y_3481_ = v_a_3174_;
v___y_3482_ = v_a_3175_;
goto v___jp_3472_;
}
else
{
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhsNode_3161_);
lean_dec_ref(v_rhs_3160_);
lean_dec_ref(v_lhs_3159_);
lean_dec_ref(v_proof_3157_);
struct lean_results_1 _res = {v___y_3540_, v___y_3541_};
return _res;
}
}
else
{
uint8_t v_tag_3542_; 
lean_dec(v___y_3531_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhsNode_3161_);
lean_dec_ref(v_rhs_3160_);
lean_dec_ref(v_lhs_3159_);
lean_dec_ref(v_proof_3157_);
v_tag_3542_ = 1;
struct lean_results_1 _res = {v___y_3533_, v_tag_3542_};
return _res;
}
}
else
{
uint8_t v_tag_3543_; 
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhsNode_3161_);
lean_dec_ref(v_rhs_3160_);
lean_dec_ref(v_lhs_3159_);
lean_dec_ref(v_proof_3157_);
v_tag_3543_ = 1;
struct lean_results_1 _res = {v___y_3531_, v_tag_3543_};
return _res;
}
}
else
{
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhsNode_3161_);
lean_dec_ref(v_rhs_3160_);
lean_dec_ref(v_lhs_3159_);
lean_dec_ref(v_proof_3157_);
struct lean_results_1 _res = {v___y_3529_, v___y_3530_};
return _res;
}
}
}
v___jp_3177_:
{
lean_object* v___y_3194_; uint8_t v___y_3195_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_3184_);
v___y_3194_ = _res.v0;
v___y_3195_ = _res.v1;
}
if (v___y_3195_ == 0)
{
uint8_t v___x_3196_; 
v___x_3196_ = lean_unbox(v___y_3194_);
lean_dec(v___y_3194_);
if (v___x_3196_ == 0)
{
lean_object* v___x_3197_; lean_object* v___x_3198_; lean_object* v___y_3199_; uint8_t v___y_3200_; 
v___x_3197_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_3183_);
lean_dec_ref(v___y_3183_);
v___x_3198_ = lean_box(0);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v___x_3197_, v___x_3198_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_);
v___y_3199_ = _res.v0;
v___y_3200_ = _res.v1;
}
lean_dec(v___x_3197_);
if (v___y_3200_ == 0)
{
lean_object* v___y_3201_; uint8_t v___y_3202_; 
lean_dec(v___y_3199_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v___y_3180_, v___x_3198_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_);
v___y_3201_ = _res.v0;
v___y_3202_ = _res.v1;
}
if (v___y_3202_ == 0)
{
lean_object* v___y_3203_; uint8_t v___y_3204_; 
lean_dec(v___y_3201_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(v___y_3181_, v___y_3179_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_);
v___y_3203_ = _res.v0;
v___y_3204_ = _res.v1;
}
lean_dec_ref(v___y_3179_);
lean_dec_ref(v___y_3181_);
if (v___y_3204_ == 0)
{
lean_object* v___y_3205_; uint8_t v___y_3206_; 
lean_dec(v___y_3203_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_PendingSolverPropagations_propagate(v___y_3182_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_);
v___y_3205_ = _res.v0;
v___y_3206_ = _res.v1;
}
if (v___y_3206_ == 0)
{
uint8_t v___x_3207_; 
lean_dec(v___y_3205_);
v___x_3207_ = l_Lean_Expr_isTrue(v___y_3178_);
lean_dec_ref(v___y_3178_);
if (v___x_3207_ == 0)
{
uint8_t v_tag_3208_; 
lean_dec(v___y_3180_);
v_tag_3208_ = 0;
struct lean_results_1 _res = {v___x_3198_, v_tag_3208_};
return _res;
}
else
{
lean_object* v___y_3209_; uint8_t v___y_3210_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(v___y_3180_, v___y_3184_, v___y_3185_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_, v___y_3190_, v___y_3191_, v___y_3192_, v___y_3193_);
v___y_3209_ = _res.v0;
v___y_3210_ = _res.v1;
}
lean_dec(v___y_3180_);
struct lean_results_1 _res = {v___y_3209_, v___y_3210_};
return _res;
}
}
else
{
lean_dec(v___y_3180_);
lean_dec_ref(v___y_3178_);
struct lean_results_1 _res = {v___y_3205_, v___y_3206_};
return _res;
}
}
else
{
lean_dec(v___y_3182_);
lean_dec(v___y_3180_);
lean_dec_ref(v___y_3178_);
struct lean_results_1 _res = {v___y_3203_, v___y_3204_};
return _res;
}
}
else
{
lean_dec(v___y_3182_);
lean_dec_ref(v___y_3181_);
lean_dec(v___y_3180_);
lean_dec_ref(v___y_3179_);
lean_dec_ref(v___y_3178_);
struct lean_results_1 _res = {v___y_3201_, v___y_3202_};
return _res;
}
}
else
{
lean_dec(v___y_3182_);
lean_dec_ref(v___y_3181_);
lean_dec(v___y_3180_);
lean_dec_ref(v___y_3179_);
lean_dec_ref(v___y_3178_);
struct lean_results_1 _res = {v___y_3199_, v___y_3200_};
return _res;
}
}
else
{
lean_object* v___x_3211_; uint8_t v_tag_3212_; 
lean_dec_ref(v___y_3183_);
lean_dec(v___y_3182_);
lean_dec_ref(v___y_3181_);
lean_dec(v___y_3180_);
lean_dec_ref(v___y_3179_);
lean_dec_ref(v___y_3178_);
v___x_3211_ = lean_box(0);
v_tag_3212_ = 0;
struct lean_results_1 _res = {v___x_3211_, v_tag_3212_};
return _res;
}
}
else
{
uint8_t v_tag_3213_; 
lean_dec_ref(v___y_3183_);
lean_dec(v___y_3182_);
lean_dec_ref(v___y_3181_);
lean_dec(v___y_3180_);
lean_dec_ref(v___y_3179_);
lean_dec_ref(v___y_3178_);
v_tag_3213_ = 1;
struct lean_results_1 _res = {v___y_3194_, v_tag_3213_};
return _res;
}
}
v___jp_3214_:
{
lean_object* v___x_3252_; lean_object* v___y_3253_; uint8_t v___y_3254_; 
lean_inc_ref(v___y_3234_);
v___x_3252_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v___x_3252_, 0, v___y_3234_);
lean_ctor_set(v___x_3252_, 1, v___y_3224_);
lean_ctor_set(v___x_3252_, 2, v___y_3249_);
lean_ctor_set(v___x_3252_, 3, v___y_3223_);
lean_ctor_set(v___x_3252_, 4, v___y_3228_);
lean_ctor_set(v___x_3252_, 5, v___y_3230_);
lean_ctor_set(v___x_3252_, 6, v___y_3220_);
lean_ctor_set(v___x_3252_, 7, v___y_3227_);
lean_ctor_set(v___x_3252_, 8, v___y_3245_);
lean_ctor_set(v___x_3252_, 9, v___y_3244_);
lean_ctor_set(v___x_3252_, 10, v___y_3248_);
lean_ctor_set(v___x_3252_, 11, v___y_3221_);
lean_ctor_set_uint8(v___x_3252_, sizeof(void*)*12, v___y_3217_);
lean_ctor_set_uint8(v___x_3252_, sizeof(void*)*12 + 1, v___y_3242_);
lean_ctor_set_uint8(v___x_3252_, sizeof(void*)*12 + 2, v___y_3236_);
lean_ctor_set_uint8(v___x_3252_, sizeof(void*)*12 + 3, v___y_3251_);
lean_ctor_set_uint8(v___x_3252_, sizeof(void*)*12 + 4, v___y_3235_);
lean_ctor_set_uint8(v___x_3252_, sizeof(void*)*12 + 5, v___y_3250_);
lean_inc_ref(v___y_3225_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_setENode___redArg(v___y_3225_, v___x_3252_, v___y_3222_);
v___y_3253_ = _res.v0;
v___y_3254_ = _res.v1;
}
if (v___y_3254_ == 0)
{
lean_object* v___y_3255_; uint8_t v___y_3256_; 
lean_dec(v___y_3253_);
lean_inc_ref(v___y_3231_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBeta(v___y_3231_, v___y_3238_, v___y_3222_, v___y_3226_, v___y_3232_, v___y_3240_, v___y_3247_, v___y_3243_, v___y_3237_, v___y_3239_, v___y_3215_, v___y_3241_);
v___y_3255_ = _res.v0;
v___y_3256_ = _res.v1;
}
if (v___y_3256_ == 0)
{
lean_object* v___y_3257_; uint8_t v___y_3258_; 
lean_dec(v___y_3255_);
lean_inc_ref(v___y_3216_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateBeta(v___y_3216_, v___y_3246_, v___y_3222_, v___y_3226_, v___y_3232_, v___y_3240_, v___y_3247_, v___y_3243_, v___y_3237_, v___y_3239_, v___y_3215_, v___y_3241_);
v___y_3257_ = _res.v0;
v___y_3258_ = _res.v1;
}
if (v___y_3258_ == 0)
{
lean_object* v___y_3259_; uint8_t v___y_3260_; 
lean_dec(v___y_3257_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_mergeTerms___redArg(v___y_3218_, v_lhsRoot_3163_, v___y_3235_, v___y_3222_, v___y_3237_, v___y_3239_, v___y_3215_, v___y_3241_);
v___y_3259_ = _res.v0;
v___y_3260_ = _res.v1;
}
if (v___y_3260_ == 0)
{
lean_object* v___y_3261_; uint8_t v___y_3262_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_resetParentsOf___redArg(v___y_3219_, v___y_3222_);
v___y_3261_ = _res.v0;
v___y_3262_ = _res.v1;
}
lean_dec_ref(v___y_3219_);
if (v___y_3262_ == 0)
{
lean_object* v___y_3263_; uint8_t v___y_3264_; 
lean_dec(v___y_3261_);
lean_inc_ref(v___y_3225_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_copyParentsTo(v___y_3233_, v___y_3225_, v___y_3222_, v___y_3226_, v___y_3232_, v___y_3240_, v___y_3247_, v___y_3243_, v___y_3237_, v___y_3239_, v___y_3215_, v___y_3241_);
v___y_3263_ = _res.v0;
v___y_3264_ = _res.v1;
}
if (v___y_3264_ == 0)
{
lean_object* v___y_3265_; uint8_t v___y_3266_; 
lean_dec(v___y_3263_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_3222_);
v___y_3265_ = _res.v0;
v___y_3266_ = _res.v1;
}
if (v___y_3266_ == 0)
{
uint8_t v___x_3267_; 
v___x_3267_ = lean_unbox(v___y_3265_);
lean_dec(v___y_3265_);
if (v___x_3267_ == 0)
{
lean_object* v___y_3268_; uint8_t v___y_3269_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v___y_3234_, v___y_3222_, v___y_3226_, v___y_3232_, v___y_3240_, v___y_3247_, v___y_3243_, v___y_3237_, v___y_3239_, v___y_3215_, v___y_3241_);
v___y_3268_ = _res.v0;
v___y_3269_ = _res.v1;
}
lean_dec_ref(v___y_3234_);
if (v___y_3269_ == 0)
{
lean_dec(v___y_3268_);
v___y_3178_ = v___y_3225_;
v___y_3179_ = v___y_3216_;
v___y_3180_ = v___y_3229_;
v___y_3181_ = v___y_3231_;
v___y_3182_ = v___y_3259_;
v___y_3183_ = v___y_3233_;
v___y_3184_ = v___y_3222_;
v___y_3185_ = v___y_3226_;
v___y_3186_ = v___y_3232_;
v___y_3187_ = v___y_3240_;
v___y_3188_ = v___y_3247_;
v___y_3189_ = v___y_3243_;
v___y_3190_ = v___y_3237_;
v___y_3191_ = v___y_3239_;
v___y_3192_ = v___y_3215_;
v___y_3193_ = v___y_3241_;
goto v___jp_3177_;
}
else
{
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v___y_3216_);
struct lean_results_1 _res = {v___y_3268_, v___y_3269_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3234_);
v___y_3178_ = v___y_3225_;
v___y_3179_ = v___y_3216_;
v___y_3180_ = v___y_3229_;
v___y_3181_ = v___y_3231_;
v___y_3182_ = v___y_3259_;
v___y_3183_ = v___y_3233_;
v___y_3184_ = v___y_3222_;
v___y_3185_ = v___y_3226_;
v___y_3186_ = v___y_3232_;
v___y_3187_ = v___y_3240_;
v___y_3188_ = v___y_3247_;
v___y_3189_ = v___y_3243_;
v___y_3190_ = v___y_3237_;
v___y_3191_ = v___y_3239_;
v___y_3192_ = v___y_3215_;
v___y_3193_ = v___y_3241_;
goto v___jp_3177_;
}
}
else
{
uint8_t v_tag_3270_; 
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v___y_3216_);
v_tag_3270_ = 1;
struct lean_results_1 _res = {v___y_3265_, v_tag_3270_};
return _res;
}
}
else
{
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v___y_3216_);
struct lean_results_1 _res = {v___y_3263_, v___y_3264_};
return _res;
}
}
else
{
lean_dec(v___y_3259_);
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v___y_3216_);
struct lean_results_1 _res = {v___y_3261_, v___y_3262_};
return _res;
}
}
else
{
uint8_t v_tag_3271_; 
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v___y_3219_);
lean_dec_ref(v___y_3216_);
v_tag_3271_ = 1;
struct lean_results_1 _res = {v___y_3259_, v_tag_3271_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v___y_3219_);
lean_dec_ref(v___y_3218_);
lean_dec_ref(v___y_3216_);
lean_dec_ref(v_lhsRoot_3163_);
struct lean_results_1 _res = {v___y_3257_, v___y_3258_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3246_);
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v___y_3219_);
lean_dec_ref(v___y_3218_);
lean_dec_ref(v___y_3216_);
lean_dec_ref(v_lhsRoot_3163_);
struct lean_results_1 _res = {v___y_3255_, v___y_3256_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3246_);
lean_dec_ref(v___y_3238_);
lean_dec_ref(v___y_3234_);
lean_dec_ref(v___y_3233_);
lean_dec_ref(v___y_3231_);
lean_dec(v___y_3229_);
lean_dec_ref(v___y_3225_);
lean_dec_ref(v___y_3219_);
lean_dec_ref(v___y_3218_);
lean_dec_ref(v___y_3216_);
lean_dec_ref(v_lhsRoot_3163_);
struct lean_results_1 _res = {v___y_3253_, v___y_3254_};
return _res;
}
}
v___jp_3272_:
{
lean_object* v___x_3296_; lean_object* v___y_3297_; uint8_t v___y_3298_; 
v___x_3296_ = lean_st_ref_get(v___y_3281_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_3296_, v___y_3294_, v___y_3276_, v___y_3277_, v___y_3273_, v___y_3282_);
v___y_3297_ = _res.v0;
v___y_3298_ = _res.v1;
}
lean_dec(v___x_3296_);
if (v___y_3298_ == 0)
{
lean_object* v_self_3299_; lean_object* v_root_3300_; lean_object* v_congr_3301_; lean_object* v_target_x3f_3302_; lean_object* v_proof_x3f_3303_; uint8_t v_flipped_3304_; lean_object* v_size_3305_; uint8_t v_interpreted_3306_; uint8_t v_ctor_3307_; uint8_t v_hasLambdas_3308_; lean_object* v_idx_3309_; lean_object* v_generation_3310_; lean_object* v_mt_3311_; lean_object* v_sTerms_3312_; uint8_t v_funCC_3313_; lean_object* v_ematchDiagSource_3314_; lean_object* v___x_3315_; 
v_self_3299_ = lean_ctor_get(v___y_3297_, 0);
lean_inc_ref(v_self_3299_);
v_root_3300_ = lean_ctor_get(v___y_3297_, 2);
lean_inc_ref(v_root_3300_);
v_congr_3301_ = lean_ctor_get(v___y_3297_, 3);
lean_inc_ref(v_congr_3301_);
v_target_x3f_3302_ = lean_ctor_get(v___y_3297_, 4);
lean_inc(v_target_x3f_3302_);
v_proof_x3f_3303_ = lean_ctor_get(v___y_3297_, 5);
lean_inc(v_proof_x3f_3303_);
v_flipped_3304_ = lean_ctor_get_uint8(v___y_3297_, sizeof(void*)*12);
v_size_3305_ = lean_ctor_get(v___y_3297_, 6);
v_interpreted_3306_ = lean_ctor_get_uint8(v___y_3297_, sizeof(void*)*12 + 1);
v_ctor_3307_ = lean_ctor_get_uint8(v___y_3297_, sizeof(void*)*12 + 2);
v_hasLambdas_3308_ = lean_ctor_get_uint8(v___y_3297_, sizeof(void*)*12 + 3);
v_idx_3309_ = lean_ctor_get(v___y_3297_, 7);
lean_inc(v_idx_3309_);
v_generation_3310_ = lean_ctor_get(v___y_3297_, 8);
lean_inc(v_generation_3310_);
v_mt_3311_ = lean_ctor_get(v___y_3297_, 9);
lean_inc(v_mt_3311_);
v_sTerms_3312_ = lean_ctor_get(v___y_3297_, 10);
lean_inc(v_sTerms_3312_);
v_funCC_3313_ = lean_ctor_get_uint8(v___y_3297_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3314_ = lean_ctor_get(v___y_3297_, 11);
lean_inc(v_ematchDiagSource_3314_);
v___x_3315_ = lean_nat_add(v_size_3305_, v___y_3278_);
lean_dec(v___y_3278_);
if (v_hasLambdas_3308_ == 0)
{
v___y_3215_ = v___y_3273_;
v___y_3216_ = v___y_3274_;
v___y_3217_ = v_flipped_3304_;
v___y_3218_ = v___y_3297_;
v___y_3219_ = v___y_3279_;
v___y_3220_ = v___x_3315_;
v___y_3221_ = v_ematchDiagSource_3314_;
v___y_3222_ = v___y_3281_;
v___y_3223_ = v_congr_3301_;
v___y_3224_ = v___y_3283_;
v___y_3225_ = v___y_3284_;
v___y_3226_ = v___y_3285_;
v___y_3227_ = v_idx_3309_;
v___y_3228_ = v_target_x3f_3302_;
v___y_3229_ = v___y_3288_;
v___y_3230_ = v_proof_x3f_3303_;
v___y_3231_ = v___y_3290_;
v___y_3232_ = v___y_3291_;
v___y_3233_ = v___y_3293_;
v___y_3234_ = v_self_3299_;
v___y_3235_ = v___y_3295_;
v___y_3236_ = v_ctor_3307_;
v___y_3237_ = v___y_3276_;
v___y_3238_ = v___y_3275_;
v___y_3239_ = v___y_3277_;
v___y_3240_ = v___y_3280_;
v___y_3241_ = v___y_3282_;
v___y_3242_ = v_interpreted_3306_;
v___y_3243_ = v___y_3286_;
v___y_3244_ = v_mt_3311_;
v___y_3245_ = v_generation_3310_;
v___y_3246_ = v___y_3287_;
v___y_3247_ = v___y_3289_;
v___y_3248_ = v_sTerms_3312_;
v___y_3249_ = v_root_3300_;
v___y_3250_ = v_funCC_3313_;
v___y_3251_ = v___y_3292_;
goto v___jp_3214_;
}
else
{
v___y_3215_ = v___y_3273_;
v___y_3216_ = v___y_3274_;
v___y_3217_ = v_flipped_3304_;
v___y_3218_ = v___y_3297_;
v___y_3219_ = v___y_3279_;
v___y_3220_ = v___x_3315_;
v___y_3221_ = v_ematchDiagSource_3314_;
v___y_3222_ = v___y_3281_;
v___y_3223_ = v_congr_3301_;
v___y_3224_ = v___y_3283_;
v___y_3225_ = v___y_3284_;
v___y_3226_ = v___y_3285_;
v___y_3227_ = v_idx_3309_;
v___y_3228_ = v_target_x3f_3302_;
v___y_3229_ = v___y_3288_;
v___y_3230_ = v_proof_x3f_3303_;
v___y_3231_ = v___y_3290_;
v___y_3232_ = v___y_3291_;
v___y_3233_ = v___y_3293_;
v___y_3234_ = v_self_3299_;
v___y_3235_ = v___y_3295_;
v___y_3236_ = v_ctor_3307_;
v___y_3237_ = v___y_3276_;
v___y_3238_ = v___y_3275_;
v___y_3239_ = v___y_3277_;
v___y_3240_ = v___y_3280_;
v___y_3241_ = v___y_3282_;
v___y_3242_ = v_interpreted_3306_;
v___y_3243_ = v___y_3286_;
v___y_3244_ = v_mt_3311_;
v___y_3245_ = v_generation_3310_;
v___y_3246_ = v___y_3287_;
v___y_3247_ = v___y_3289_;
v___y_3248_ = v_sTerms_3312_;
v___y_3249_ = v_root_3300_;
v___y_3250_ = v_funCC_3313_;
v___y_3251_ = v_hasLambdas_3308_;
goto v___jp_3214_;
}
}
else
{
uint8_t v_tag_3316_; 
lean_dec_ref(v___y_3293_);
lean_dec_ref(v___y_3290_);
lean_dec(v___y_3288_);
lean_dec_ref(v___y_3287_);
lean_dec_ref(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec_ref(v___y_3279_);
lean_dec(v___y_3278_);
lean_dec_ref(v___y_3275_);
lean_dec_ref(v___y_3274_);
lean_dec_ref(v_lhsRoot_3163_);
v_tag_3316_ = 1;
struct lean_results_1 _res = {v___y_3297_, v_tag_3316_};
return _res;
}
}
v___jp_3317_:
{
lean_object* v___y_3340_; uint8_t v___y_3341_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(v___y_3329_, v___y_3330_, v___y_3331_, v___y_3332_, v___y_3333_, v___y_3334_, v___y_3335_, v___y_3336_, v___y_3337_, v___y_3338_, v___y_3339_);
v___y_3340_ = _res.v0;
v___y_3341_ = _res.v1;
}
if (v___y_3341_ == 0)
{
uint8_t v___x_3342_; lean_object* v___x_3343_; lean_object* v___x_3344_; lean_object* v___x_3345_; lean_object* v___y_3346_; uint8_t v___y_3347_; 
lean_dec(v___y_3340_);
v___x_3342_ = 0;
v___x_3343_ = lean_st_ref_get(v___y_3330_);
v___x_3344_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_3343_, v_lhs_3159_, v___x_3342_);
v___x_3345_ = lean_st_ref_get(v___y_3330_);
lean_inc_ref(v___y_3326_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_3345_, v___y_3326_, v___y_3336_, v___y_3337_, v___y_3338_, v___y_3339_);
v___y_3346_ = _res.v0;
v___y_3347_ = _res.v1;
}
lean_dec(v___x_3345_);
if (v___y_3347_ == 0)
{
lean_object* v_self_3348_; lean_object* v_root_3349_; lean_object* v_congr_3350_; lean_object* v_target_x3f_3351_; lean_object* v_proof_x3f_3352_; uint8_t v_flipped_3353_; lean_object* v_size_3354_; uint8_t v_interpreted_3355_; uint8_t v_ctor_3356_; uint8_t v_hasLambdas_3357_; uint8_t v_heqProofs_3358_; lean_object* v_idx_3359_; lean_object* v_generation_3360_; lean_object* v_mt_3361_; lean_object* v_sTerms_3362_; uint8_t v_funCC_3363_; lean_object* v_ematchDiagSource_3364_; lean_object* v_self_3365_; lean_object* v_next_3366_; uint8_t v_heqProofs_3367_; lean_object* v___x_3369_; uint8_t v_isShared_3370_; uint8_t v_isSharedCheck_3376_; 
v_self_3348_ = lean_ctor_get(v___y_3346_, 0);
lean_inc_ref(v_self_3348_);
v_root_3349_ = lean_ctor_get(v___y_3346_, 2);
lean_inc_ref(v_root_3349_);
v_congr_3350_ = lean_ctor_get(v___y_3346_, 3);
lean_inc_ref(v_congr_3350_);
v_target_x3f_3351_ = lean_ctor_get(v___y_3346_, 4);
lean_inc(v_target_x3f_3351_);
v_proof_x3f_3352_ = lean_ctor_get(v___y_3346_, 5);
lean_inc(v_proof_x3f_3352_);
v_flipped_3353_ = lean_ctor_get_uint8(v___y_3346_, sizeof(void*)*12);
v_size_3354_ = lean_ctor_get(v___y_3346_, 6);
lean_inc(v_size_3354_);
v_interpreted_3355_ = lean_ctor_get_uint8(v___y_3346_, sizeof(void*)*12 + 1);
v_ctor_3356_ = lean_ctor_get_uint8(v___y_3346_, sizeof(void*)*12 + 2);
v_hasLambdas_3357_ = lean_ctor_get_uint8(v___y_3346_, sizeof(void*)*12 + 3);
v_heqProofs_3358_ = lean_ctor_get_uint8(v___y_3346_, sizeof(void*)*12 + 4);
v_idx_3359_ = lean_ctor_get(v___y_3346_, 7);
lean_inc(v_idx_3359_);
v_generation_3360_ = lean_ctor_get(v___y_3346_, 8);
lean_inc(v_generation_3360_);
v_mt_3361_ = lean_ctor_get(v___y_3346_, 9);
lean_inc(v_mt_3361_);
v_sTerms_3362_ = lean_ctor_get(v___y_3346_, 10);
lean_inc(v_sTerms_3362_);
v_funCC_3363_ = lean_ctor_get_uint8(v___y_3346_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3364_ = lean_ctor_get(v___y_3346_, 11);
lean_inc(v_ematchDiagSource_3364_);
lean_dec(v___y_3346_);
v_self_3365_ = lean_ctor_get(v_rhsRoot_3164_, 0);
v_next_3366_ = lean_ctor_get(v_rhsRoot_3164_, 1);
v_heqProofs_3367_ = lean_ctor_get_uint8(v_rhsRoot_3164_, sizeof(void*)*12 + 4);
v_isSharedCheck_3376_ = !lean_is_exclusive(v_rhsRoot_3164_);
if (v_isSharedCheck_3376_ == 0)
{
lean_object* v_unused_3377_; lean_object* v_unused_3378_; lean_object* v_unused_3379_; lean_object* v_unused_3380_; lean_object* v_unused_3381_; lean_object* v_unused_3382_; lean_object* v_unused_3383_; lean_object* v_unused_3384_; lean_object* v_unused_3385_; lean_object* v_unused_3386_; 
v_unused_3377_ = lean_ctor_get(v_rhsRoot_3164_, 11);
lean_dec(v_unused_3377_);
v_unused_3378_ = lean_ctor_get(v_rhsRoot_3164_, 10);
lean_dec(v_unused_3378_);
v_unused_3379_ = lean_ctor_get(v_rhsRoot_3164_, 9);
lean_dec(v_unused_3379_);
v_unused_3380_ = lean_ctor_get(v_rhsRoot_3164_, 8);
lean_dec(v_unused_3380_);
v_unused_3381_ = lean_ctor_get(v_rhsRoot_3164_, 7);
lean_dec(v_unused_3381_);
v_unused_3382_ = lean_ctor_get(v_rhsRoot_3164_, 6);
lean_dec(v_unused_3382_);
v_unused_3383_ = lean_ctor_get(v_rhsRoot_3164_, 5);
lean_dec(v_unused_3383_);
v_unused_3384_ = lean_ctor_get(v_rhsRoot_3164_, 4);
lean_dec(v_unused_3384_);
v_unused_3385_ = lean_ctor_get(v_rhsRoot_3164_, 3);
lean_dec(v_unused_3385_);
v_unused_3386_ = lean_ctor_get(v_rhsRoot_3164_, 2);
lean_dec(v_unused_3386_);
v___x_3369_ = v_rhsRoot_3164_;
v_isShared_3370_ = v_isSharedCheck_3376_;
goto v_resetjp_3368_;
}
else
{
lean_inc(v_next_3366_);
lean_inc(v_self_3365_);
lean_dec(v_rhsRoot_3164_);
v___x_3369_ = lean_box(0);
v_isShared_3370_ = v_isSharedCheck_3376_;
goto v_resetjp_3368_;
}
v_resetjp_3368_:
{
lean_object* v___x_3372_; 
if (v_isShared_3370_ == 0)
{
lean_ctor_set(v___x_3369_, 11, v_ematchDiagSource_3364_);
lean_ctor_set(v___x_3369_, 10, v_sTerms_3362_);
lean_ctor_set(v___x_3369_, 9, v_mt_3361_);
lean_ctor_set(v___x_3369_, 8, v_generation_3360_);
lean_ctor_set(v___x_3369_, 7, v_idx_3359_);
lean_ctor_set(v___x_3369_, 6, v_size_3354_);
lean_ctor_set(v___x_3369_, 5, v_proof_x3f_3352_);
lean_ctor_set(v___x_3369_, 4, v_target_x3f_3351_);
lean_ctor_set(v___x_3369_, 3, v_congr_3350_);
lean_ctor_set(v___x_3369_, 2, v_root_3349_);
lean_ctor_set(v___x_3369_, 0, v_self_3348_);
v___x_3372_ = v___x_3369_;
goto v_reusejp_3371_;
}
else
{
lean_object* v_reuseFailAlloc_3375_; 
v_reuseFailAlloc_3375_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3375_, 0, v_self_3348_);
lean_ctor_set(v_reuseFailAlloc_3375_, 1, v_next_3366_);
lean_ctor_set(v_reuseFailAlloc_3375_, 2, v_root_3349_);
lean_ctor_set(v_reuseFailAlloc_3375_, 3, v_congr_3350_);
lean_ctor_set(v_reuseFailAlloc_3375_, 4, v_target_x3f_3351_);
lean_ctor_set(v_reuseFailAlloc_3375_, 5, v_proof_x3f_3352_);
lean_ctor_set(v_reuseFailAlloc_3375_, 6, v_size_3354_);
lean_ctor_set(v_reuseFailAlloc_3375_, 7, v_idx_3359_);
lean_ctor_set(v_reuseFailAlloc_3375_, 8, v_generation_3360_);
lean_ctor_set(v_reuseFailAlloc_3375_, 9, v_mt_3361_);
lean_ctor_set(v_reuseFailAlloc_3375_, 10, v_sTerms_3362_);
lean_ctor_set(v_reuseFailAlloc_3375_, 11, v_ematchDiagSource_3364_);
v___x_3372_ = v_reuseFailAlloc_3375_;
goto v_reusejp_3371_;
}
v_reusejp_3371_:
{
lean_object* v___y_3373_; uint8_t v___y_3374_; 
lean_ctor_set_uint8(v___x_3372_, sizeof(void*)*12, v_flipped_3353_);
lean_ctor_set_uint8(v___x_3372_, sizeof(void*)*12 + 1, v_interpreted_3355_);
lean_ctor_set_uint8(v___x_3372_, sizeof(void*)*12 + 2, v_ctor_3356_);
lean_ctor_set_uint8(v___x_3372_, sizeof(void*)*12 + 3, v_hasLambdas_3357_);
lean_ctor_set_uint8(v___x_3372_, sizeof(void*)*12 + 4, v_heqProofs_3358_);
lean_ctor_set_uint8(v___x_3372_, sizeof(void*)*12 + 5, v_funCC_3363_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_setENode___redArg(v___y_3322_, v___x_3372_, v___y_3330_);
v___y_3373_ = _res.v0;
v___y_3374_ = _res.v1;
}
if (v___y_3374_ == 0)
{
lean_dec(v___y_3373_);
if (v_isHEq_3158_ == 0)
{
if (v_heqProofs_3367_ == 0)
{
v___y_3273_ = v___y_3338_;
v___y_3274_ = v___y_3321_;
v___y_3275_ = v___y_3323_;
v___y_3276_ = v___y_3336_;
v___y_3277_ = v___y_3337_;
v___y_3278_ = v___y_3325_;
v___y_3279_ = v___y_3326_;
v___y_3280_ = v___y_3333_;
v___y_3281_ = v___y_3330_;
v___y_3282_ = v___y_3339_;
v___y_3283_ = v___y_3319_;
v___y_3284_ = v___y_3318_;
v___y_3285_ = v___y_3331_;
v___y_3286_ = v___y_3335_;
v___y_3287_ = v___y_3320_;
v___y_3288_ = v___x_3344_;
v___y_3289_ = v___y_3334_;
v___y_3290_ = v___y_3327_;
v___y_3291_ = v___y_3332_;
v___y_3292_ = v___y_3328_;
v___y_3293_ = v___y_3329_;
v___y_3294_ = v_self_3365_;
v___y_3295_ = v___y_3324_;
goto v___jp_3272_;
}
else
{
v___y_3273_ = v___y_3338_;
v___y_3274_ = v___y_3321_;
v___y_3275_ = v___y_3323_;
v___y_3276_ = v___y_3336_;
v___y_3277_ = v___y_3337_;
v___y_3278_ = v___y_3325_;
v___y_3279_ = v___y_3326_;
v___y_3280_ = v___y_3333_;
v___y_3281_ = v___y_3330_;
v___y_3282_ = v___y_3339_;
v___y_3283_ = v___y_3319_;
v___y_3284_ = v___y_3318_;
v___y_3285_ = v___y_3331_;
v___y_3286_ = v___y_3335_;
v___y_3287_ = v___y_3320_;
v___y_3288_ = v___x_3344_;
v___y_3289_ = v___y_3334_;
v___y_3290_ = v___y_3327_;
v___y_3291_ = v___y_3332_;
v___y_3292_ = v___y_3328_;
v___y_3293_ = v___y_3329_;
v___y_3294_ = v_self_3365_;
v___y_3295_ = v_heqProofs_3367_;
goto v___jp_3272_;
}
}
else
{
v___y_3273_ = v___y_3338_;
v___y_3274_ = v___y_3321_;
v___y_3275_ = v___y_3323_;
v___y_3276_ = v___y_3336_;
v___y_3277_ = v___y_3337_;
v___y_3278_ = v___y_3325_;
v___y_3279_ = v___y_3326_;
v___y_3280_ = v___y_3333_;
v___y_3281_ = v___y_3330_;
v___y_3282_ = v___y_3339_;
v___y_3283_ = v___y_3319_;
v___y_3284_ = v___y_3318_;
v___y_3285_ = v___y_3331_;
v___y_3286_ = v___y_3335_;
v___y_3287_ = v___y_3320_;
v___y_3288_ = v___x_3344_;
v___y_3289_ = v___y_3334_;
v___y_3290_ = v___y_3327_;
v___y_3291_ = v___y_3332_;
v___y_3292_ = v___y_3328_;
v___y_3293_ = v___y_3329_;
v___y_3294_ = v_self_3365_;
v___y_3295_ = v_isHEq_3158_;
goto v___jp_3272_;
}
}
else
{
lean_dec_ref(v_self_3365_);
lean_dec(v___x_3344_);
lean_dec_ref(v___y_3329_);
lean_dec_ref(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3323_);
lean_dec_ref(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec_ref(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec_ref(v_lhsRoot_3163_);
struct lean_results_1 _res = {v___y_3373_, v___y_3374_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3387_; 
lean_dec(v___x_3344_);
lean_dec_ref(v___y_3329_);
lean_dec_ref(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3323_);
lean_dec_ref(v___y_3322_);
lean_dec_ref(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec_ref(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
v_tag_3387_ = 1;
struct lean_results_1 _res = {v___y_3346_, v_tag_3387_};
return _res;
}
}
else
{
lean_dec_ref(v___y_3329_);
lean_dec_ref(v___y_3327_);
lean_dec_ref(v___y_3326_);
lean_dec(v___y_3325_);
lean_dec_ref(v___y_3323_);
lean_dec_ref(v___y_3322_);
lean_dec_ref(v___y_3321_);
lean_dec_ref(v___y_3320_);
lean_dec_ref(v___y_3319_);
lean_dec_ref(v___y_3318_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_lhs_3159_);
struct lean_results_1 _res = {v___y_3340_, v___y_3341_};
return _res;
}
}
v___jp_3393_:
{
lean_object* v_self_3409_; lean_object* v_next_3410_; lean_object* v_size_3411_; uint8_t v_hasLambdas_3412_; uint8_t v_heqProofs_3413_; lean_object* v___y_3414_; uint8_t v___y_3415_; 
v_self_3409_ = lean_ctor_get(v_lhsRoot_3163_, 0);
v_next_3410_ = lean_ctor_get(v_lhsRoot_3163_, 1);
v_size_3411_ = lean_ctor_get(v_lhsRoot_3163_, 6);
v_hasLambdas_3412_ = lean_ctor_get_uint8(v_lhsRoot_3163_, sizeof(void*)*12 + 3);
v_heqProofs_3413_ = lean_ctor_get_uint8(v_lhsRoot_3163_, sizeof(void*)*12 + 4);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(v_self_3409_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3414_ = _res.v0;
v___y_3415_ = _res.v1;
}
if (v___y_3415_ == 0)
{
lean_object* v_root_3416_; lean_object* v___y_3417_; uint8_t v___y_3418_; 
v_root_3416_ = lean_ctor_get(v_rhsNode_3162_, 2);
lean_inc_ref_n(v_root_3416_, 2);
lean_dec_ref(v_rhsNode_3162_);
lean_inc_ref(v_lhs_3159_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(v_lhs_3159_, v_root_3416_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3417_ = _res.v0;
v___y_3418_ = _res.v1;
}
if (v___y_3418_ == 0)
{
lean_object* v_toCold_3419_; lean_object* v_options_3420_; uint8_t v_hasTrace_3421_; 
lean_dec(v___y_3417_);
v_toCold_3419_ = lean_ctor_get(v___y_3407_, 0);
v_options_3420_ = lean_ctor_get(v_toCold_3419_, 2);
v_hasTrace_3421_ = lean_ctor_get_uint8(v_options_3420_, sizeof(void*)*1);
if (v_hasTrace_3421_ == 0)
{
lean_inc_ref(v_self_3409_);
lean_inc(v_size_3411_);
lean_inc_ref(v_next_3410_);
v___y_3318_ = v_root_3416_;
v___y_3319_ = v_next_3410_;
v___y_3320_ = v_fns_u2082_3398_;
v___y_3321_ = v___y_3395_;
v___y_3322_ = v___y_3394_;
v___y_3323_ = v___y_3396_;
v___y_3324_ = v_heqProofs_3413_;
v___y_3325_ = v_size_3411_;
v___y_3326_ = v_self_3409_;
v___y_3327_ = v___y_3397_;
v___y_3328_ = v_hasLambdas_3412_;
v___y_3329_ = v___y_3414_;
v___y_3330_ = v___y_3399_;
v___y_3331_ = v___y_3400_;
v___y_3332_ = v___y_3401_;
v___y_3333_ = v___y_3402_;
v___y_3334_ = v___y_3403_;
v___y_3335_ = v___y_3404_;
v___y_3336_ = v___y_3405_;
v___y_3337_ = v___y_3406_;
v___y_3338_ = v___y_3407_;
v___y_3339_ = v___y_3408_;
goto v___jp_3317_;
}
else
{
lean_object* v_inheritedTraceOptions_3422_; lean_object* v___x_3423_; uint8_t v___x_3424_; 
v_inheritedTraceOptions_3422_ = lean_ctor_get(v_toCold_3419_, 11);
v___x_3423_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_3424_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3422_, v_options_3420_, v___x_3423_);
if (v___x_3424_ == 0)
{
lean_inc_ref(v_self_3409_);
lean_inc(v_size_3411_);
lean_inc_ref(v_next_3410_);
v___y_3318_ = v_root_3416_;
v___y_3319_ = v_next_3410_;
v___y_3320_ = v_fns_u2082_3398_;
v___y_3321_ = v___y_3395_;
v___y_3322_ = v___y_3394_;
v___y_3323_ = v___y_3396_;
v___y_3324_ = v_heqProofs_3413_;
v___y_3325_ = v_size_3411_;
v___y_3326_ = v_self_3409_;
v___y_3327_ = v___y_3397_;
v___y_3328_ = v_hasLambdas_3412_;
v___y_3329_ = v___y_3414_;
v___y_3330_ = v___y_3399_;
v___y_3331_ = v___y_3400_;
v___y_3332_ = v___y_3401_;
v___y_3333_ = v___y_3402_;
v___y_3334_ = v___y_3403_;
v___y_3335_ = v___y_3404_;
v___y_3336_ = v___y_3405_;
v___y_3337_ = v___y_3406_;
v___y_3338_ = v___y_3407_;
v___y_3339_ = v___y_3408_;
goto v___jp_3317_;
}
else
{
lean_object* v___y_3425_; uint8_t v___y_3426_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3425_ = _res.v0;
v___y_3426_ = _res.v1;
}
if (v___y_3426_ == 0)
{
lean_object* v___y_3427_; uint8_t v___y_3428_; 
lean_dec(v___y_3425_);
lean_inc_ref(v_lhs_3159_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_3159_, v___y_3399_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3427_ = _res.v0;
v___y_3428_ = _res.v1;
}
if (v___y_3428_ == 0)
{
lean_object* v___y_3429_; uint8_t v___y_3430_; 
lean_inc_ref(v_root_3416_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef___redArg(v_root_3416_, v___y_3399_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3429_ = _res.v0;
v___y_3430_ = _res.v1;
}
if (v___y_3430_ == 0)
{
lean_object* v___x_3431_; lean_object* v___y_3432_; uint8_t v___y_3433_; 
v___x_3431_ = lean_st_ref_get(v___y_3399_);
lean_inc_ref(v_lhs_3159_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getRoot(v___x_3431_, v_lhs_3159_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3432_ = _res.v0;
v___y_3433_ = _res.v1;
}
lean_dec(v___x_3431_);
if (v___y_3433_ == 0)
{
lean_object* v___y_3434_; uint8_t v___y_3435_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef___redArg(v___y_3432_, v___y_3399_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3434_ = _res.v0;
v___y_3435_ = _res.v1;
}
if (v___y_3435_ == 0)
{
lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___x_3439_; lean_object* v___x_3440_; lean_object* v___x_3441_; lean_object* v___y_3442_; uint8_t v___y_3443_; 
v___x_3436_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3);
v___x_3437_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3437_, 0, v___y_3427_);
lean_ctor_set(v___x_3437_, 1, v___x_3436_);
v___x_3438_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3438_, 0, v___x_3437_);
lean_ctor_set(v___x_3438_, 1, v___y_3429_);
v___x_3439_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5);
v___x_3440_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3440_, 0, v___x_3438_);
lean_ctor_set(v___x_3440_, 1, v___x_3439_);
v___x_3441_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3441_, 0, v___x_3440_);
lean_ctor_set(v___x_3441_, 1, v___y_3434_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_3392_, v___x_3441_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_);
v___y_3442_ = _res.v0;
v___y_3443_ = _res.v1;
}
if (v___y_3443_ == 0)
{
lean_dec(v___y_3442_);
lean_inc_ref(v_self_3409_);
lean_inc(v_size_3411_);
lean_inc_ref(v_next_3410_);
v___y_3318_ = v_root_3416_;
v___y_3319_ = v_next_3410_;
v___y_3320_ = v_fns_u2082_3398_;
v___y_3321_ = v___y_3395_;
v___y_3322_ = v___y_3394_;
v___y_3323_ = v___y_3396_;
v___y_3324_ = v_heqProofs_3413_;
v___y_3325_ = v_size_3411_;
v___y_3326_ = v_self_3409_;
v___y_3327_ = v___y_3397_;
v___y_3328_ = v_hasLambdas_3412_;
v___y_3329_ = v___y_3414_;
v___y_3330_ = v___y_3399_;
v___y_3331_ = v___y_3400_;
v___y_3332_ = v___y_3401_;
v___y_3333_ = v___y_3402_;
v___y_3334_ = v___y_3403_;
v___y_3335_ = v___y_3404_;
v___y_3336_ = v___y_3405_;
v___y_3337_ = v___y_3406_;
v___y_3338_ = v___y_3407_;
v___y_3339_ = v___y_3408_;
goto v___jp_3317_;
}
else
{
lean_dec_ref(v_root_3416_);
lean_dec(v___y_3414_);
lean_dec_ref(v_fns_u2082_3398_);
lean_dec_ref(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_lhs_3159_);
struct lean_results_1 _res = {v___y_3442_, v___y_3443_};
return _res;
}
}
else
{
uint8_t v_tag_3444_; 
lean_dec(v___y_3429_);
lean_dec(v___y_3427_);
lean_dec_ref(v_root_3416_);
lean_dec(v___y_3414_);
lean_dec_ref(v_fns_u2082_3398_);
lean_dec_ref(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_lhs_3159_);
v_tag_3444_ = 1;
struct lean_results_1 _res = {v___y_3434_, v_tag_3444_};
return _res;
}
}
else
{
uint8_t v_tag_3445_; 
lean_dec(v___y_3429_);
lean_dec(v___y_3427_);
lean_dec_ref(v_root_3416_);
lean_dec(v___y_3414_);
lean_dec_ref(v_fns_u2082_3398_);
lean_dec_ref(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_lhs_3159_);
v_tag_3445_ = 1;
struct lean_results_1 _res = {v___y_3432_, v_tag_3445_};
return _res;
}
}
else
{
uint8_t v_tag_3446_; 
lean_dec(v___y_3427_);
lean_dec_ref(v_root_3416_);
lean_dec(v___y_3414_);
lean_dec_ref(v_fns_u2082_3398_);
lean_dec_ref(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_lhs_3159_);
v_tag_3446_ = 1;
struct lean_results_1 _res = {v___y_3429_, v_tag_3446_};
return _res;
}
}
else
{
uint8_t v_tag_3447_; 
lean_dec_ref(v_root_3416_);
lean_dec(v___y_3414_);
lean_dec_ref(v_fns_u2082_3398_);
lean_dec_ref(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_lhs_3159_);
v_tag_3447_ = 1;
struct lean_results_1 _res = {v___y_3427_, v_tag_3447_};
return _res;
}
}
else
{
lean_dec_ref(v_root_3416_);
lean_dec(v___y_3414_);
lean_dec_ref(v_fns_u2082_3398_);
lean_dec_ref(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_lhs_3159_);
struct lean_results_1 _res = {v___y_3425_, v___y_3426_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_root_3416_);
lean_dec(v___y_3414_);
lean_dec_ref(v_fns_u2082_3398_);
lean_dec_ref(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_lhs_3159_);
struct lean_results_1 _res = {v___y_3417_, v___y_3418_};
return _res;
}
}
else
{
uint8_t v_tag_3448_; 
lean_dec_ref(v_fns_u2082_3398_);
lean_dec_ref(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec_ref(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhs_3159_);
v_tag_3448_ = 1;
struct lean_results_1 _res = {v___y_3414_, v_tag_3448_};
return _res;
}
}
v___jp_3449_:
{
lean_object* v___x_3464_; lean_object* v___x_3465_; uint8_t v___x_3466_; 
v___x_3464_ = lean_array_get_size(v___y_3450_);
v___x_3465_ = lean_unsigned_to_nat(0u);
v___x_3466_ = lean_nat_dec_eq(v___x_3464_, v___x_3465_);
if (v___x_3466_ == 0)
{
lean_object* v_self_3467_; lean_object* v___y_3468_; uint8_t v___y_3469_; 
v_self_3467_ = lean_ctor_get(v_lhsRoot_3163_, 0);
lean_inc_ref(v_self_3467_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getFnRoots(v_self_3467_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_, v___y_3462_, v___y_3463_);
v___y_3468_ = _res.v0;
v___y_3469_ = _res.v1;
}
if (v___y_3469_ == 0)
{
v___y_3394_ = v___y_3451_;
v___y_3395_ = v___y_3450_;
v___y_3396_ = v_fns_u2081_3453_;
v___y_3397_ = v___y_3452_;
v_fns_u2082_3398_ = v___y_3468_;
v___y_3399_ = v___y_3454_;
v___y_3400_ = v___y_3455_;
v___y_3401_ = v___y_3456_;
v___y_3402_ = v___y_3457_;
v___y_3403_ = v___y_3458_;
v___y_3404_ = v___y_3459_;
v___y_3405_ = v___y_3460_;
v___y_3406_ = v___y_3461_;
v___y_3407_ = v___y_3462_;
v___y_3408_ = v___y_3463_;
goto v___jp_3393_;
}
else
{
uint8_t v_tag_3470_; 
lean_dec_ref(v_fns_u2081_3453_);
lean_dec_ref(v___y_3452_);
lean_dec_ref(v___y_3451_);
lean_dec_ref(v___y_3450_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhs_3159_);
v_tag_3470_ = 1;
struct lean_results_1 _res = {v___y_3468_, v_tag_3470_};
return _res;
}
}
else
{
lean_object* v___x_3471_; 
v___x_3471_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
v___y_3394_ = v___y_3451_;
v___y_3395_ = v___y_3450_;
v___y_3396_ = v_fns_u2081_3453_;
v___y_3397_ = v___y_3452_;
v_fns_u2082_3398_ = v___x_3471_;
v___y_3399_ = v___y_3454_;
v___y_3400_ = v___y_3455_;
v___y_3401_ = v___y_3456_;
v___y_3402_ = v___y_3457_;
v___y_3403_ = v___y_3458_;
v___y_3404_ = v___y_3459_;
v___y_3405_ = v___y_3460_;
v___y_3406_ = v___y_3461_;
v___y_3407_ = v___y_3462_;
v___y_3408_ = v___y_3463_;
goto v___jp_3393_;
}
}
v___jp_3472_:
{
lean_object* v___y_3483_; uint8_t v___y_3484_; 
lean_inc_ref(v_lhs_3159_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(v_lhs_3159_, v___y_3473_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_);
v___y_3483_ = _res.v0;
v___y_3484_ = _res.v1;
}
if (v___y_3484_ == 0)
{
lean_object* v_self_3485_; lean_object* v_next_3486_; lean_object* v_root_3487_; lean_object* v_congr_3488_; lean_object* v_size_3489_; uint8_t v_interpreted_3490_; uint8_t v_ctor_3491_; uint8_t v_hasLambdas_3492_; uint8_t v_heqProofs_3493_; lean_object* v_idx_3494_; lean_object* v_generation_3495_; lean_object* v_mt_3496_; lean_object* v_sTerms_3497_; uint8_t v_funCC_3498_; lean_object* v_ematchDiagSource_3499_; lean_object* v___x_3501_; uint8_t v_isShared_3502_; uint8_t v_isSharedCheck_3524_; 
lean_dec(v___y_3483_);
v_self_3485_ = lean_ctor_get(v_lhsNode_3161_, 0);
v_next_3486_ = lean_ctor_get(v_lhsNode_3161_, 1);
v_root_3487_ = lean_ctor_get(v_lhsNode_3161_, 2);
v_congr_3488_ = lean_ctor_get(v_lhsNode_3161_, 3);
v_size_3489_ = lean_ctor_get(v_lhsNode_3161_, 6);
v_interpreted_3490_ = lean_ctor_get_uint8(v_lhsNode_3161_, sizeof(void*)*12 + 1);
v_ctor_3491_ = lean_ctor_get_uint8(v_lhsNode_3161_, sizeof(void*)*12 + 2);
v_hasLambdas_3492_ = lean_ctor_get_uint8(v_lhsNode_3161_, sizeof(void*)*12 + 3);
v_heqProofs_3493_ = lean_ctor_get_uint8(v_lhsNode_3161_, sizeof(void*)*12 + 4);
v_idx_3494_ = lean_ctor_get(v_lhsNode_3161_, 7);
v_generation_3495_ = lean_ctor_get(v_lhsNode_3161_, 8);
v_mt_3496_ = lean_ctor_get(v_lhsNode_3161_, 9);
v_sTerms_3497_ = lean_ctor_get(v_lhsNode_3161_, 10);
v_funCC_3498_ = lean_ctor_get_uint8(v_lhsNode_3161_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3499_ = lean_ctor_get(v_lhsNode_3161_, 11);
v_isSharedCheck_3524_ = !lean_is_exclusive(v_lhsNode_3161_);
if (v_isSharedCheck_3524_ == 0)
{
lean_object* v_unused_3525_; lean_object* v_unused_3526_; 
v_unused_3525_ = lean_ctor_get(v_lhsNode_3161_, 5);
lean_dec(v_unused_3525_);
v_unused_3526_ = lean_ctor_get(v_lhsNode_3161_, 4);
lean_dec(v_unused_3526_);
v___x_3501_ = v_lhsNode_3161_;
v_isShared_3502_ = v_isSharedCheck_3524_;
goto v_resetjp_3500_;
}
else
{
lean_inc(v_ematchDiagSource_3499_);
lean_inc(v_sTerms_3497_);
lean_inc(v_mt_3496_);
lean_inc(v_generation_3495_);
lean_inc(v_idx_3494_);
lean_inc(v_size_3489_);
lean_inc(v_congr_3488_);
lean_inc(v_root_3487_);
lean_inc(v_next_3486_);
lean_inc(v_self_3485_);
lean_dec(v_lhsNode_3161_);
v___x_3501_ = lean_box(0);
v_isShared_3502_ = v_isSharedCheck_3524_;
goto v_resetjp_3500_;
}
v_resetjp_3500_:
{
lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3506_; 
v___x_3503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3503_, 0, v_rhs_3160_);
v___x_3504_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3504_, 0, v_proof_3157_);
lean_inc_ref(v_root_3487_);
if (v_isShared_3502_ == 0)
{
lean_ctor_set(v___x_3501_, 5, v___x_3504_);
lean_ctor_set(v___x_3501_, 4, v___x_3503_);
v___x_3506_ = v___x_3501_;
goto v_reusejp_3505_;
}
else
{
lean_object* v_reuseFailAlloc_3523_; 
v_reuseFailAlloc_3523_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3523_, 0, v_self_3485_);
lean_ctor_set(v_reuseFailAlloc_3523_, 1, v_next_3486_);
lean_ctor_set(v_reuseFailAlloc_3523_, 2, v_root_3487_);
lean_ctor_set(v_reuseFailAlloc_3523_, 3, v_congr_3488_);
lean_ctor_set(v_reuseFailAlloc_3523_, 4, v___x_3503_);
lean_ctor_set(v_reuseFailAlloc_3523_, 5, v___x_3504_);
lean_ctor_set(v_reuseFailAlloc_3523_, 6, v_size_3489_);
lean_ctor_set(v_reuseFailAlloc_3523_, 7, v_idx_3494_);
lean_ctor_set(v_reuseFailAlloc_3523_, 8, v_generation_3495_);
lean_ctor_set(v_reuseFailAlloc_3523_, 9, v_mt_3496_);
lean_ctor_set(v_reuseFailAlloc_3523_, 10, v_sTerms_3497_);
lean_ctor_set(v_reuseFailAlloc_3523_, 11, v_ematchDiagSource_3499_);
lean_ctor_set_uint8(v_reuseFailAlloc_3523_, sizeof(void*)*12 + 1, v_interpreted_3490_);
lean_ctor_set_uint8(v_reuseFailAlloc_3523_, sizeof(void*)*12 + 2, v_ctor_3491_);
lean_ctor_set_uint8(v_reuseFailAlloc_3523_, sizeof(void*)*12 + 3, v_hasLambdas_3492_);
lean_ctor_set_uint8(v_reuseFailAlloc_3523_, sizeof(void*)*12 + 4, v_heqProofs_3493_);
lean_ctor_set_uint8(v_reuseFailAlloc_3523_, sizeof(void*)*12 + 5, v_funCC_3498_);
v___x_3506_ = v_reuseFailAlloc_3523_;
goto v_reusejp_3505_;
}
v_reusejp_3505_:
{
lean_object* v___y_3507_; uint8_t v___y_3508_; 
lean_ctor_set_uint8(v___x_3506_, sizeof(void*)*12, v_flipped_3165_);
lean_inc_ref(v_lhs_3159_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_setENode___redArg(v_lhs_3159_, v___x_3506_, v___y_3473_);
v___y_3507_ = _res.v0;
v___y_3508_ = _res.v1;
}
if (v___y_3508_ == 0)
{
lean_object* v___y_3509_; uint8_t v___y_3510_; 
lean_dec(v___y_3507_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getEqcLambdas(v_lhsRoot_3163_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_);
v___y_3509_ = _res.v0;
v___y_3510_ = _res.v1;
}
if (v___y_3510_ == 0)
{
lean_object* v___y_3511_; uint8_t v___y_3512_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getEqcLambdas(v_rhsRoot_3164_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_);
v___y_3511_ = _res.v0;
v___y_3512_ = _res.v1;
}
if (v___y_3512_ == 0)
{
lean_object* v___x_3513_; lean_object* v___x_3514_; uint8_t v___x_3515_; 
v___x_3513_ = lean_array_get_size(v___y_3509_);
v___x_3514_ = lean_unsigned_to_nat(0u);
v___x_3515_ = lean_nat_dec_eq(v___x_3513_, v___x_3514_);
if (v___x_3515_ == 0)
{
lean_object* v_self_3516_; lean_object* v___y_3517_; uint8_t v___y_3518_; 
v_self_3516_ = lean_ctor_get(v_rhsRoot_3164_, 0);
lean_inc_ref(v_self_3516_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getFnRoots(v_self_3516_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_);
v___y_3517_ = _res.v0;
v___y_3518_ = _res.v1;
}
if (v___y_3518_ == 0)
{
v___y_3450_ = v___y_3511_;
v___y_3451_ = v_root_3487_;
v___y_3452_ = v___y_3509_;
v_fns_u2081_3453_ = v___y_3517_;
v___y_3454_ = v___y_3473_;
v___y_3455_ = v___y_3474_;
v___y_3456_ = v___y_3475_;
v___y_3457_ = v___y_3476_;
v___y_3458_ = v___y_3477_;
v___y_3459_ = v___y_3478_;
v___y_3460_ = v___y_3479_;
v___y_3461_ = v___y_3480_;
v___y_3462_ = v___y_3481_;
v___y_3463_ = v___y_3482_;
goto v___jp_3449_;
}
else
{
uint8_t v_tag_3519_; 
lean_dec(v___y_3511_);
lean_dec(v___y_3509_);
lean_dec_ref(v_root_3487_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhs_3159_);
v_tag_3519_ = 1;
struct lean_results_1 _res = {v___y_3517_, v_tag_3519_};
return _res;
}
}
else
{
lean_object* v___x_3520_; 
v___x_3520_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
v___y_3450_ = v___y_3511_;
v___y_3451_ = v_root_3487_;
v___y_3452_ = v___y_3509_;
v_fns_u2081_3453_ = v___x_3520_;
v___y_3454_ = v___y_3473_;
v___y_3455_ = v___y_3474_;
v___y_3456_ = v___y_3475_;
v___y_3457_ = v___y_3476_;
v___y_3458_ = v___y_3477_;
v___y_3459_ = v___y_3478_;
v___y_3460_ = v___y_3479_;
v___y_3461_ = v___y_3480_;
v___y_3462_ = v___y_3481_;
v___y_3463_ = v___y_3482_;
goto v___jp_3449_;
}
}
else
{
uint8_t v_tag_3521_; 
lean_dec(v___y_3509_);
lean_dec_ref(v_root_3487_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhs_3159_);
v_tag_3521_ = 1;
struct lean_results_1 _res = {v___y_3511_, v_tag_3521_};
return _res;
}
}
else
{
uint8_t v_tag_3522_; 
lean_dec_ref(v_root_3487_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhs_3159_);
v_tag_3522_ = 1;
struct lean_results_1 _res = {v___y_3509_, v_tag_3522_};
return _res;
}
}
else
{
lean_dec_ref(v_root_3487_);
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhs_3159_);
struct lean_results_1 _res = {v___y_3507_, v___y_3508_};
return _res;
}
}
}
}
else
{
lean_dec_ref(v_rhsRoot_3164_);
lean_dec_ref(v_lhsRoot_3163_);
lean_dec_ref(v_rhsNode_3162_);
lean_dec_ref(v_lhsNode_3161_);
lean_dec_ref(v_rhs_3160_);
lean_dec_ref(v_lhs_3159_);
lean_dec_ref(v_proof_3157_);
struct lean_results_1 _res = {v___y_3483_, v___y_3484_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___boxed(lean_object** _args){
lean_object* v_proof_3544_ = _args[0];
lean_object* v_isHEq_3545_ = _args[1];
lean_object* v_lhs_3546_ = _args[2];
lean_object* v_rhs_3547_ = _args[3];
lean_object* v_lhsNode_3548_ = _args[4];
lean_object* v_rhsNode_3549_ = _args[5];
lean_object* v_lhsRoot_3550_ = _args[6];
lean_object* v_rhsRoot_3551_ = _args[7];
lean_object* v_flipped_3552_ = _args[8];
lean_object* v_a_3553_ = _args[9];
lean_object* v_a_3554_ = _args[10];
lean_object* v_a_3555_ = _args[11];
lean_object* v_a_3556_ = _args[12];
lean_object* v_a_3557_ = _args[13];
lean_object* v_a_3558_ = _args[14];
lean_object* v_a_3559_ = _args[15];
lean_object* v_a_3560_ = _args[16];
lean_object* v_a_3561_ = _args[17];
lean_object* v_a_3562_ = _args[18];
lean_object* v_a_3563_ = _args[19];
_start:
{
uint8_t v_isHEq_boxed_3564_; uint8_t v_flipped_boxed_3565_; lean_object* v_res_3566_; 
v_isHEq_boxed_3564_ = lean_unbox(v_isHEq_3545_);
v_flipped_boxed_3565_ = lean_unbox(v_flipped_3552_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_3544_, v_isHEq_boxed_3564_, v_lhs_3546_, v_rhs_3547_, v_lhsNode_3548_, v_rhsNode_3549_, v_lhsRoot_3550_, v_rhsRoot_3551_, v_flipped_boxed_3565_, v_a_3553_, v_a_3554_, v_a_3555_, v_a_3556_, v_a_3557_, v_a_3558_, v_a_3559_, v_a_3560_, v_a_3561_, v_a_3562_);
v_res_3566_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3566_, 0, _res.v0);
}
lean_dec(v_a_3562_);
lean_dec_ref(v_a_3561_);
lean_dec(v_a_3560_);
lean_dec_ref(v_a_3559_);
lean_dec(v_a_3558_);
lean_dec_ref(v_a_3557_);
lean_dec(v_a_3556_);
lean_dec_ref(v_a_3555_);
lean_dec(v_a_3554_);
lean_dec(v_a_3553_);
return v_res_3566_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0(lean_object* v_as_3567_, lean_object* v_as_x27_3568_, lean_object* v_b_3569_, lean_object* v_a_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v_as_x27_3568_, v_b_3569_, v___y_3571_, v___y_3572_, v___y_3573_, v___y_3574_, v___y_3575_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___boxed(lean_object* v_as_3584_, lean_object* v_as_x27_3585_, lean_object* v_b_3586_, lean_object* v_a_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_, lean_object* v___y_3596_, lean_object* v___y_3597_, lean_object* v___y_3598_){
_start:
{
lean_object* v_res_3599_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0(v_as_3584_, v_as_x27_3585_, v_b_3586_, v_a_3587_, v___y_3588_, v___y_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_, v___y_3595_, v___y_3596_, v___y_3597_);
v_res_3599_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3599_, 0, _res.v0);
}
lean_dec(v___y_3597_);
lean_dec_ref(v___y_3596_);
lean_dec(v___y_3595_);
lean_dec_ref(v___y_3594_);
lean_dec(v___y_3593_);
lean_dec_ref(v___y_3592_);
lean_dec(v___y_3591_);
lean_dec_ref(v___y_3590_);
lean_dec(v___y_3589_);
lean_dec(v___y_3588_);
lean_dec(v_as_x27_3585_);
lean_dec(v_as_3584_);
return v_res_3599_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1(lean_object* v_as_3600_, lean_object* v_as_x27_3601_, lean_object* v_b_3602_, lean_object* v_a_3603_, lean_object* v___y_3604_, lean_object* v___y_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v_as_x27_3601_, v_b_3602_, v___y_3604_, v___y_3605_, v___y_3606_, v___y_3607_, v___y_3608_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___boxed(lean_object* v_as_3617_, lean_object* v_as_x27_3618_, lean_object* v_b_3619_, lean_object* v_a_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_, lean_object* v___y_3629_, lean_object* v___y_3630_, lean_object* v___y_3631_){
_start:
{
lean_object* v_res_3632_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1(v_as_3617_, v_as_x27_3618_, v_b_3619_, v_a_3620_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_, v___y_3629_, v___y_3630_);
v_res_3632_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3632_, 0, _res.v0);
}
lean_dec(v___y_3630_);
lean_dec_ref(v___y_3629_);
lean_dec(v___y_3628_);
lean_dec_ref(v___y_3627_);
lean_dec(v___y_3626_);
lean_dec_ref(v___y_3625_);
lean_dec(v___y_3624_);
lean_dec_ref(v___y_3623_);
lean_dec(v___y_3622_);
lean_dec(v___y_3621_);
lean_dec(v_as_x27_3618_);
lean_dec(v_as_3617_);
return v_res_3632_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1(void){
_start:
{
lean_object* v___x_3634_; lean_object* v___x_3635_; 
v___x_3634_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__0));
v___x_3635_ = l_Lean_stringToMessageData(v___x_3634_);
return v___x_3635_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4(void){
_start:
{
lean_object* v___x_3640_; lean_object* v___x_3641_; lean_object* v___x_3642_; 
v___x_3640_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3));
v___x_3641_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_3642_ = l_Lean_Name_append(v___x_3641_, v___x_3640_);
return v___x_3642_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6(void){
_start:
{
lean_object* v___x_3644_; lean_object* v___x_3645_; 
v___x_3644_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__5));
v___x_3645_ = l_Lean_stringToMessageData(v___x_3644_);
return v___x_3645_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8(void){
_start:
{
lean_object* v___x_3647_; lean_object* v___x_3648_; 
v___x_3647_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__7));
v___x_3648_ = l_Lean_stringToMessageData(v___x_3647_);
return v___x_3648_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(lean_object* v_lhs_3649_, lean_object* v_rhs_3650_, lean_object* v_proof_3651_, uint8_t v_isHEq_3652_, lean_object* v_a_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_, lean_object* v_a_3657_, lean_object* v_a_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_, lean_object* v_a_3661_, lean_object* v_a_3662_){
_start:
{
lean_object* v___x_3667_; lean_object* v___y_3668_; uint8_t v___y_3669_; 
v___x_3667_ = lean_st_ref_get(v_a_3653_);
lean_inc_ref(v_lhs_3649_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_3667_, v_lhs_3649_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3668_ = _res.v0;
v___y_3669_ = _res.v1;
}
lean_dec(v___x_3667_);
if (v___y_3669_ == 0)
{
lean_object* v___x_3670_; lean_object* v___y_3671_; uint8_t v___y_3672_; 
v___x_3670_ = lean_st_ref_get(v_a_3653_);
lean_inc_ref(v_rhs_3650_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_3670_, v_rhs_3650_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3671_ = _res.v0;
v___y_3672_ = _res.v1;
}
lean_dec(v___x_3670_);
if (v___y_3672_ == 0)
{
lean_object* v_root_3673_; lean_object* v_root_3674_; size_t v___x_3675_; size_t v___x_3676_; uint8_t v___x_3677_; 
v_root_3673_ = lean_ctor_get(v___y_3668_, 2);
v_root_3674_ = lean_ctor_get(v___y_3671_, 2);
v___x_3675_ = lean_ptr_addr(v_root_3673_);
v___x_3676_ = lean_ptr_addr(v_root_3674_);
v___x_3677_ = lean_usize_dec_eq(v___x_3675_, v___x_3676_);
if (v___x_3677_ == 0)
{
lean_object* v_toCold_3678_; lean_object* v_options_3679_; lean_object* v_inheritedTraceOptions_3680_; uint8_t v_hasTrace_3681_; uint8_t v___x_3682_; lean_object* v___y_3684_; lean_object* v___y_3685_; lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v___y_3688_; lean_object* v___y_3689_; lean_object* v___y_3690_; lean_object* v___y_3691_; lean_object* v___y_3692_; lean_object* v___y_3693_; uint8_t v___y_3718_; lean_object* v___y_3719_; lean_object* v___y_3720_; lean_object* v___y_3721_; lean_object* v___y_3722_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v___y_3725_; lean_object* v___y_3726_; lean_object* v___y_3727_; lean_object* v___y_3728_; lean_object* v___y_3729_; lean_object* v___y_3730_; uint8_t v___y_3740_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v___y_3745_; lean_object* v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3752_; uint8_t v___y_3764_; lean_object* v___y_3765_; uint8_t v___y_3766_; lean_object* v___y_3767_; lean_object* v___y_3768_; lean_object* v___y_3769_; lean_object* v___y_3770_; lean_object* v___y_3771_; lean_object* v___y_3772_; lean_object* v___y_3773_; lean_object* v___y_3774_; lean_object* v___y_3775_; lean_object* v___y_3776_; lean_object* v___y_3777_; lean_object* v___y_3781_; lean_object* v___y_3782_; lean_object* v___y_3783_; lean_object* v___y_3784_; uint8_t v___y_3785_; lean_object* v___y_3786_; lean_object* v___y_3787_; lean_object* v___y_3788_; lean_object* v___y_3789_; lean_object* v___y_3790_; uint8_t v___y_3791_; lean_object* v___y_3792_; lean_object* v___y_3793_; lean_object* v___y_3794_; lean_object* v___y_3798_; lean_object* v___y_3799_; lean_object* v___y_3800_; lean_object* v___y_3801_; uint8_t v___y_3802_; lean_object* v___y_3803_; lean_object* v___y_3804_; lean_object* v___y_3805_; lean_object* v___y_3806_; lean_object* v___y_3807_; uint8_t v___y_3808_; lean_object* v___y_3809_; lean_object* v___y_3810_; lean_object* v___y_3811_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3817_; lean_object* v___y_3818_; uint8_t v___y_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3823_; lean_object* v___y_3824_; lean_object* v___y_3825_; uint8_t v___y_3826_; lean_object* v___y_3827_; lean_object* v_size_3828_; uint8_t v_interpreted_3829_; uint8_t v_ctor_3830_; lean_object* v___y_3831_; lean_object* v___y_3835_; lean_object* v___y_3836_; lean_object* v___y_3837_; lean_object* v___y_3838_; uint8_t v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; uint8_t v_ctor_3844_; lean_object* v___y_3845_; lean_object* v___y_3846_; uint8_t v___y_3847_; lean_object* v___y_3848_; lean_object* v___y_3849_; lean_object* v___y_3857_; lean_object* v___y_3858_; uint8_t v_valueInconsistency_3859_; uint8_t v_trueEqFalse_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v___y_3866_; lean_object* v___y_3867_; lean_object* v___y_3868_; lean_object* v___y_3869_; lean_object* v___y_3870_; lean_object* v___y_3876_; lean_object* v___y_3877_; lean_object* v___y_3878_; lean_object* v___y_3879_; lean_object* v___y_3880_; lean_object* v___y_3881_; lean_object* v___y_3882_; lean_object* v___y_3883_; lean_object* v___y_3884_; lean_object* v___y_3885_; lean_object* v___y_3886_; lean_object* v___y_3887_; lean_object* v___y_3891_; lean_object* v___y_3892_; lean_object* v___y_3893_; lean_object* v___y_3894_; lean_object* v___y_3895_; lean_object* v___y_3896_; lean_object* v___y_3897_; lean_object* v___y_3898_; lean_object* v___y_3899_; lean_object* v___y_3900_; lean_object* v___y_3901_; lean_object* v___y_3902_; lean_object* v___y_3903_; lean_object* v___y_3904_; lean_object* v___y_3910_; lean_object* v___y_3911_; lean_object* v___y_3912_; lean_object* v___y_3913_; lean_object* v___y_3914_; lean_object* v___y_3915_; lean_object* v___y_3916_; lean_object* v___y_3917_; lean_object* v___y_3918_; lean_object* v___y_3919_; 
v_toCold_3678_ = lean_ctor_get(v_a_3661_, 0);
v_options_3679_ = lean_ctor_get(v_toCold_3678_, 2);
v_inheritedTraceOptions_3680_ = lean_ctor_get(v_toCold_3678_, 11);
v_hasTrace_3681_ = lean_ctor_get_uint8(v_options_3679_, sizeof(void*)*1);
v___x_3682_ = 1;
if (v_hasTrace_3681_ == 0)
{
v___y_3910_ = v_a_3653_;
v___y_3911_ = v_a_3654_;
v___y_3912_ = v_a_3655_;
v___y_3913_ = v_a_3656_;
v___y_3914_ = v_a_3657_;
v___y_3915_ = v_a_3658_;
v___y_3916_ = v_a_3659_;
v___y_3917_ = v_a_3660_;
v___y_3918_ = v_a_3661_;
v___y_3919_ = v_a_3662_;
goto v___jp_3909_;
}
else
{
lean_object* v___x_3938_; lean_object* v_____do__lift_3940_; lean_object* v___y_3941_; lean_object* v___y_3942_; lean_object* v___y_3943_; lean_object* v___y_3944_; lean_object* v___y_3945_; lean_object* v___y_3946_; lean_object* v___y_3947_; lean_object* v___y_3948_; lean_object* v___y_3949_; lean_object* v___y_3950_; lean_object* v___x_3954_; uint8_t v___x_3955_; 
v___x_3938_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3));
v___x_3954_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4);
v___x_3955_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3680_, v_options_3679_, v___x_3954_);
if (v___x_3955_ == 0)
{
v___y_3910_ = v_a_3653_;
v___y_3911_ = v_a_3654_;
v___y_3912_ = v_a_3655_;
v___y_3913_ = v_a_3656_;
v___y_3914_ = v_a_3657_;
v___y_3915_ = v_a_3658_;
v___y_3916_ = v_a_3659_;
v___y_3917_ = v_a_3660_;
v___y_3918_ = v_a_3661_;
v___y_3919_ = v_a_3662_;
goto v___jp_3909_;
}
else
{
lean_object* v___y_3956_; uint8_t v___y_3957_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_3653_, v_a_3654_, v_a_3655_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3956_ = _res.v0;
v___y_3957_ = _res.v1;
}
if (v___y_3957_ == 0)
{
lean_dec(v___y_3956_);
if (v_isHEq_3652_ == 0)
{
lean_object* v___y_3958_; uint8_t v___y_3959_; 
lean_inc_ref(v_rhs_3650_);
lean_inc_ref(v_lhs_3649_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_lhs_3649_, v_rhs_3650_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3958_ = _res.v0;
v___y_3959_ = _res.v1;
}
if (v___y_3959_ == 0)
{
v_____do__lift_3940_ = v___y_3958_;
v___y_3941_ = v_a_3653_;
v___y_3942_ = v_a_3654_;
v___y_3943_ = v_a_3655_;
v___y_3944_ = v_a_3656_;
v___y_3945_ = v_a_3657_;
v___y_3946_ = v_a_3658_;
v___y_3947_ = v_a_3659_;
v___y_3948_ = v_a_3660_;
v___y_3949_ = v_a_3661_;
v___y_3950_ = v_a_3662_;
goto v___jp_3939_;
}
else
{
uint8_t v_tag_3960_; 
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
v_tag_3960_ = 1;
struct lean_results_1 _res = {v___y_3958_, v_tag_3960_};
return _res;
}
}
else
{
lean_object* v___y_3961_; uint8_t v___y_3962_; 
lean_inc_ref(v_rhs_3650_);
lean_inc_ref(v_lhs_3649_);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEq(v_lhs_3649_, v_rhs_3650_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3961_ = _res.v0;
v___y_3962_ = _res.v1;
}
if (v___y_3962_ == 0)
{
v_____do__lift_3940_ = v___y_3961_;
v___y_3941_ = v_a_3653_;
v___y_3942_ = v_a_3654_;
v___y_3943_ = v_a_3655_;
v___y_3944_ = v_a_3656_;
v___y_3945_ = v_a_3657_;
v___y_3946_ = v_a_3658_;
v___y_3947_ = v_a_3659_;
v___y_3948_ = v_a_3660_;
v___y_3949_ = v_a_3661_;
v___y_3950_ = v_a_3662_;
goto v___jp_3939_;
}
else
{
uint8_t v_tag_3963_; 
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
v_tag_3963_ = 1;
struct lean_results_1 _res = {v___y_3961_, v_tag_3963_};
return _res;
}
}
}
else
{
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
struct lean_results_1 _res = {v___y_3956_, v___y_3957_};
return _res;
}
}
v___jp_3939_:
{
lean_object* v___x_3951_; lean_object* v___y_3952_; uint8_t v___y_3953_; 
v___x_3951_ = l_Lean_MessageData_ofExpr(v_____do__lift_3940_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_3938_, v___x_3951_, v___y_3947_, v___y_3948_, v___y_3949_, v___y_3950_);
v___y_3952_ = _res.v0;
v___y_3953_ = _res.v1;
}
if (v___y_3953_ == 0)
{
lean_dec(v___y_3952_);
v___y_3910_ = v___y_3941_;
v___y_3911_ = v___y_3942_;
v___y_3912_ = v___y_3943_;
v___y_3913_ = v___y_3944_;
v___y_3914_ = v___y_3945_;
v___y_3915_ = v___y_3946_;
v___y_3916_ = v___y_3947_;
v___y_3917_ = v___y_3948_;
v___y_3918_ = v___y_3949_;
v___y_3919_ = v___y_3950_;
goto v___jp_3909_;
}
else
{
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
struct lean_results_1 _res = {v___y_3952_, v___y_3953_};
return _res;
}
}
}
v___jp_3683_:
{
lean_object* v_toCold_3694_; lean_object* v_options_3695_; uint8_t v_hasTrace_3696_; 
v_toCold_3694_ = lean_ctor_get(v___y_3692_, 0);
v_options_3695_ = lean_ctor_get(v_toCold_3694_, 2);
v_hasTrace_3696_ = lean_ctor_get_uint8(v_options_3695_, sizeof(void*)*1);
if (v_hasTrace_3696_ == 0)
{
return l_Lean_Meta_Grind_checkInvariants(v___x_3677_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_);
}
else
{
lean_object* v_inheritedTraceOptions_3699_; lean_object* v___x_3700_; lean_object* v___x_3701_; uint8_t v___x_3702_; 
v_inheritedTraceOptions_3699_ = lean_ctor_get(v_toCold_3694_, 11);
v___x_3700_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_3701_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_3702_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3699_, v_options_3695_, v___x_3701_);
if (v___x_3702_ == 0)
{
return l_Lean_Meta_Grind_checkInvariants(v___x_3677_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_);
}
else
{
lean_object* v___y_3705_; uint8_t v___y_3706_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_);
v___y_3705_ = _res.v0;
v___y_3706_ = _res.v1;
}
if (v___y_3706_ == 0)
{
lean_object* v___x_3707_; lean_object* v___y_3708_; uint8_t v___y_3709_; 
lean_dec(v___y_3705_);
v___x_3707_ = lean_st_ref_get(v___y_3684_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_ppState(v___x_3707_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_);
v___y_3708_ = _res.v0;
v___y_3709_ = _res.v1;
}
if (v___y_3709_ == 0)
{
lean_object* v___x_3710_; lean_object* v___x_3711_; lean_object* v___y_3712_; uint8_t v___y_3713_; 
v___x_3710_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1);
v___x_3711_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3711_, 0, v___x_3710_);
lean_ctor_set(v___x_3711_, 1, v___y_3708_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_3700_, v___x_3711_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_);
v___y_3712_ = _res.v0;
v___y_3713_ = _res.v1;
}
if (v___y_3713_ == 0)
{
lean_dec(v___y_3712_);
return l_Lean_Meta_Grind_checkInvariants(v___x_3677_, v___y_3684_, v___y_3685_, v___y_3686_, v___y_3687_, v___y_3688_, v___y_3689_, v___y_3690_, v___y_3691_, v___y_3692_, v___y_3693_);
}
else
{
struct lean_results_1 _res = {v___y_3712_, v___y_3713_};
return _res;
}
}
else
{
uint8_t v_tag_3716_; 
v_tag_3716_ = 1;
struct lean_results_1 _res = {v___y_3708_, v_tag_3716_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3705_, v___y_3706_};
return _res;
}
}
}
}
v___jp_3717_:
{
lean_object* v___y_3731_; uint8_t v___y_3732_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_3721_);
v___y_3731_ = _res.v0;
v___y_3732_ = _res.v1;
}
if (v___y_3732_ == 0)
{
uint8_t v___x_3733_; 
v___x_3733_ = lean_unbox(v___y_3731_);
lean_dec(v___y_3731_);
if (v___x_3733_ == 0)
{
if (v___y_3718_ == 0)
{
lean_dec_ref(v___y_3720_);
lean_dec_ref(v___y_3719_);
v___y_3684_ = v___y_3721_;
v___y_3685_ = v___y_3722_;
v___y_3686_ = v___y_3723_;
v___y_3687_ = v___y_3724_;
v___y_3688_ = v___y_3725_;
v___y_3689_ = v___y_3726_;
v___y_3690_ = v___y_3727_;
v___y_3691_ = v___y_3728_;
v___y_3692_ = v___y_3729_;
v___y_3693_ = v___y_3730_;
goto v___jp_3683_;
}
else
{
lean_object* v_self_3734_; lean_object* v_self_3735_; lean_object* v___y_3736_; uint8_t v___y_3737_; 
v_self_3734_ = lean_ctor_get(v___y_3719_, 0);
lean_inc_ref(v_self_3734_);
lean_dec_ref(v___y_3719_);
v_self_3735_ = lean_ctor_get(v___y_3720_, 0);
lean_inc_ref(v_self_3735_);
lean_dec_ref(v___y_3720_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(v_self_3734_, v_self_3735_, v___y_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_);
v___y_3736_ = _res.v0;
v___y_3737_ = _res.v1;
}
if (v___y_3737_ == 0)
{
lean_dec(v___y_3736_);
v___y_3684_ = v___y_3721_;
v___y_3685_ = v___y_3722_;
v___y_3686_ = v___y_3723_;
v___y_3687_ = v___y_3724_;
v___y_3688_ = v___y_3725_;
v___y_3689_ = v___y_3726_;
v___y_3690_ = v___y_3727_;
v___y_3691_ = v___y_3728_;
v___y_3692_ = v___y_3729_;
v___y_3693_ = v___y_3730_;
goto v___jp_3683_;
}
else
{
struct lean_results_1 _res = {v___y_3736_, v___y_3737_};
return _res;
}
}
}
else
{
lean_dec_ref(v___y_3720_);
lean_dec_ref(v___y_3719_);
v___y_3684_ = v___y_3721_;
v___y_3685_ = v___y_3722_;
v___y_3686_ = v___y_3723_;
v___y_3687_ = v___y_3724_;
v___y_3688_ = v___y_3725_;
v___y_3689_ = v___y_3726_;
v___y_3690_ = v___y_3727_;
v___y_3691_ = v___y_3728_;
v___y_3692_ = v___y_3729_;
v___y_3693_ = v___y_3730_;
goto v___jp_3683_;
}
}
else
{
uint8_t v_tag_3738_; 
lean_dec_ref(v___y_3720_);
lean_dec_ref(v___y_3719_);
v_tag_3738_ = 1;
struct lean_results_1 _res = {v___y_3731_, v_tag_3738_};
return _res;
}
}
v___jp_3739_:
{
lean_object* v___y_3753_; uint8_t v___y_3754_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_3743_);
v___y_3753_ = _res.v0;
v___y_3754_ = _res.v1;
}
if (v___y_3754_ == 0)
{
uint8_t v___x_3755_; 
v___x_3755_ = lean_unbox(v___y_3753_);
lean_dec(v___y_3753_);
if (v___x_3755_ == 0)
{
uint8_t v_ctor_3756_; 
v_ctor_3756_ = lean_ctor_get_uint8(v___y_3741_, sizeof(void*)*12 + 2);
if (v_ctor_3756_ == 0)
{
v___y_3718_ = v___y_3740_;
v___y_3719_ = v___y_3741_;
v___y_3720_ = v___y_3742_;
v___y_3721_ = v___y_3743_;
v___y_3722_ = v___y_3744_;
v___y_3723_ = v___y_3745_;
v___y_3724_ = v___y_3746_;
v___y_3725_ = v___y_3747_;
v___y_3726_ = v___y_3748_;
v___y_3727_ = v___y_3749_;
v___y_3728_ = v___y_3750_;
v___y_3729_ = v___y_3751_;
v___y_3730_ = v___y_3752_;
goto v___jp_3717_;
}
else
{
uint8_t v_ctor_3757_; 
v_ctor_3757_ = lean_ctor_get_uint8(v___y_3742_, sizeof(void*)*12 + 2);
if (v_ctor_3757_ == 0)
{
v___y_3718_ = v___y_3740_;
v___y_3719_ = v___y_3741_;
v___y_3720_ = v___y_3742_;
v___y_3721_ = v___y_3743_;
v___y_3722_ = v___y_3744_;
v___y_3723_ = v___y_3745_;
v___y_3724_ = v___y_3746_;
v___y_3725_ = v___y_3747_;
v___y_3726_ = v___y_3748_;
v___y_3727_ = v___y_3749_;
v___y_3728_ = v___y_3750_;
v___y_3729_ = v___y_3751_;
v___y_3730_ = v___y_3752_;
goto v___jp_3717_;
}
else
{
lean_object* v_self_3758_; lean_object* v_self_3759_; lean_object* v___y_3760_; uint8_t v___y_3761_; 
v_self_3758_ = lean_ctor_get(v___y_3741_, 0);
v_self_3759_ = lean_ctor_get(v___y_3742_, 0);
lean_inc_ref(v_self_3759_);
lean_inc_ref(v_self_3758_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateCtor(v_self_3758_, v_self_3759_, v___y_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_);
v___y_3760_ = _res.v0;
v___y_3761_ = _res.v1;
}
if (v___y_3761_ == 0)
{
lean_dec(v___y_3760_);
v___y_3718_ = v___y_3740_;
v___y_3719_ = v___y_3741_;
v___y_3720_ = v___y_3742_;
v___y_3721_ = v___y_3743_;
v___y_3722_ = v___y_3744_;
v___y_3723_ = v___y_3745_;
v___y_3724_ = v___y_3746_;
v___y_3725_ = v___y_3747_;
v___y_3726_ = v___y_3748_;
v___y_3727_ = v___y_3749_;
v___y_3728_ = v___y_3750_;
v___y_3729_ = v___y_3751_;
v___y_3730_ = v___y_3752_;
goto v___jp_3717_;
}
else
{
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
struct lean_results_1 _res = {v___y_3760_, v___y_3761_};
return _res;
}
}
}
}
else
{
v___y_3718_ = v___y_3740_;
v___y_3719_ = v___y_3741_;
v___y_3720_ = v___y_3742_;
v___y_3721_ = v___y_3743_;
v___y_3722_ = v___y_3744_;
v___y_3723_ = v___y_3745_;
v___y_3724_ = v___y_3746_;
v___y_3725_ = v___y_3747_;
v___y_3726_ = v___y_3748_;
v___y_3727_ = v___y_3749_;
v___y_3728_ = v___y_3750_;
v___y_3729_ = v___y_3751_;
v___y_3730_ = v___y_3752_;
goto v___jp_3717_;
}
}
else
{
uint8_t v_tag_3762_; 
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
v_tag_3762_ = 1;
struct lean_results_1 _res = {v___y_3753_, v_tag_3762_};
return _res;
}
}
v___jp_3763_:
{
if (v___y_3766_ == 0)
{
v___y_3740_ = v___y_3764_;
v___y_3741_ = v___y_3765_;
v___y_3742_ = v___y_3767_;
v___y_3743_ = v___y_3768_;
v___y_3744_ = v___y_3769_;
v___y_3745_ = v___y_3770_;
v___y_3746_ = v___y_3771_;
v___y_3747_ = v___y_3772_;
v___y_3748_ = v___y_3773_;
v___y_3749_ = v___y_3774_;
v___y_3750_ = v___y_3775_;
v___y_3751_ = v___y_3776_;
v___y_3752_ = v___y_3777_;
goto v___jp_3739_;
}
else
{
lean_object* v___y_3778_; uint8_t v___y_3779_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(v___y_3768_, v___y_3769_, v___y_3770_, v___y_3771_, v___y_3772_, v___y_3773_, v___y_3774_, v___y_3775_, v___y_3776_, v___y_3777_);
v___y_3778_ = _res.v0;
v___y_3779_ = _res.v1;
}
if (v___y_3779_ == 0)
{
lean_dec(v___y_3778_);
v___y_3740_ = v___y_3764_;
v___y_3741_ = v___y_3765_;
v___y_3742_ = v___y_3767_;
v___y_3743_ = v___y_3768_;
v___y_3744_ = v___y_3769_;
v___y_3745_ = v___y_3770_;
v___y_3746_ = v___y_3771_;
v___y_3747_ = v___y_3772_;
v___y_3748_ = v___y_3773_;
v___y_3749_ = v___y_3774_;
v___y_3750_ = v___y_3775_;
v___y_3751_ = v___y_3776_;
v___y_3752_ = v___y_3777_;
goto v___jp_3739_;
}
else
{
lean_dec_ref(v___y_3767_);
lean_dec_ref(v___y_3765_);
struct lean_results_1 _res = {v___y_3778_, v___y_3779_};
return _res;
}
}
}
v___jp_3780_:
{
lean_object* v___y_3795_; uint8_t v___y_3796_; 
lean_inc_ref(v___y_3789_);
lean_inc_ref(v___y_3793_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_3651_, v_isHEq_3652_, v_rhs_3650_, v_lhs_3649_, v___y_3671_, v___y_3668_, v___y_3793_, v___y_3789_, v___x_3682_, v___y_3781_, v___y_3790_, v___y_3792_, v___y_3794_, v___y_3787_, v___y_3786_, v___y_3788_, v___y_3782_, v___y_3783_, v___y_3784_);
v___y_3795_ = _res.v0;
v___y_3796_ = _res.v1;
}
if (v___y_3796_ == 0)
{
lean_dec(v___y_3795_);
v___y_3764_ = v___y_3785_;
v___y_3765_ = v___y_3789_;
v___y_3766_ = v___y_3791_;
v___y_3767_ = v___y_3793_;
v___y_3768_ = v___y_3781_;
v___y_3769_ = v___y_3790_;
v___y_3770_ = v___y_3792_;
v___y_3771_ = v___y_3794_;
v___y_3772_ = v___y_3787_;
v___y_3773_ = v___y_3786_;
v___y_3774_ = v___y_3788_;
v___y_3775_ = v___y_3782_;
v___y_3776_ = v___y_3783_;
v___y_3777_ = v___y_3784_;
goto v___jp_3763_;
}
else
{
lean_dec_ref(v___y_3793_);
lean_dec_ref(v___y_3789_);
struct lean_results_1 _res = {v___y_3795_, v___y_3796_};
return _res;
}
}
v___jp_3797_:
{
lean_object* v___y_3812_; uint8_t v___y_3813_; 
lean_inc_ref(v___y_3810_);
lean_inc_ref(v___y_3806_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_3651_, v_isHEq_3652_, v_lhs_3649_, v_rhs_3650_, v___y_3668_, v___y_3671_, v___y_3806_, v___y_3810_, v___x_3677_, v___y_3798_, v___y_3807_, v___y_3809_, v___y_3811_, v___y_3804_, v___y_3803_, v___y_3805_, v___y_3799_, v___y_3800_, v___y_3801_);
v___y_3812_ = _res.v0;
v___y_3813_ = _res.v1;
}
if (v___y_3813_ == 0)
{
lean_dec(v___y_3812_);
v___y_3764_ = v___y_3802_;
v___y_3765_ = v___y_3806_;
v___y_3766_ = v___y_3808_;
v___y_3767_ = v___y_3810_;
v___y_3768_ = v___y_3798_;
v___y_3769_ = v___y_3807_;
v___y_3770_ = v___y_3809_;
v___y_3771_ = v___y_3811_;
v___y_3772_ = v___y_3804_;
v___y_3773_ = v___y_3803_;
v___y_3774_ = v___y_3805_;
v___y_3775_ = v___y_3799_;
v___y_3776_ = v___y_3800_;
v___y_3777_ = v___y_3801_;
goto v___jp_3763_;
}
else
{
lean_dec_ref(v___y_3810_);
lean_dec_ref(v___y_3806_);
struct lean_results_1 _res = {v___y_3812_, v___y_3813_};
return _res;
}
}
v___jp_3814_:
{
lean_object* v_size_3832_; uint8_t v___x_3833_; 
v_size_3832_ = lean_ctor_get(v___y_3823_, 6);
v___x_3833_ = lean_nat_dec_lt(v_size_3828_, v_size_3832_);
lean_dec(v_size_3828_);
if (v___x_3833_ == 0)
{
v___y_3798_ = v___y_3815_;
v___y_3799_ = v___y_3816_;
v___y_3800_ = v___y_3817_;
v___y_3801_ = v___y_3818_;
v___y_3802_ = v___y_3819_;
v___y_3803_ = v___y_3820_;
v___y_3804_ = v___y_3821_;
v___y_3805_ = v___y_3822_;
v___y_3806_ = v___y_3823_;
v___y_3807_ = v___y_3824_;
v___y_3808_ = v___y_3826_;
v___y_3809_ = v___y_3825_;
v___y_3810_ = v___y_3827_;
v___y_3811_ = v___y_3831_;
goto v___jp_3797_;
}
else
{
if (v_interpreted_3829_ == 0)
{
if (v_ctor_3830_ == 0)
{
v___y_3781_ = v___y_3815_;
v___y_3782_ = v___y_3816_;
v___y_3783_ = v___y_3817_;
v___y_3784_ = v___y_3818_;
v___y_3785_ = v___y_3819_;
v___y_3786_ = v___y_3820_;
v___y_3787_ = v___y_3821_;
v___y_3788_ = v___y_3822_;
v___y_3789_ = v___y_3823_;
v___y_3790_ = v___y_3824_;
v___y_3791_ = v___y_3826_;
v___y_3792_ = v___y_3825_;
v___y_3793_ = v___y_3827_;
v___y_3794_ = v___y_3831_;
goto v___jp_3780_;
}
else
{
v___y_3798_ = v___y_3815_;
v___y_3799_ = v___y_3816_;
v___y_3800_ = v___y_3817_;
v___y_3801_ = v___y_3818_;
v___y_3802_ = v___y_3819_;
v___y_3803_ = v___y_3820_;
v___y_3804_ = v___y_3821_;
v___y_3805_ = v___y_3822_;
v___y_3806_ = v___y_3823_;
v___y_3807_ = v___y_3824_;
v___y_3808_ = v___y_3826_;
v___y_3809_ = v___y_3825_;
v___y_3810_ = v___y_3827_;
v___y_3811_ = v___y_3831_;
goto v___jp_3797_;
}
}
else
{
v___y_3798_ = v___y_3815_;
v___y_3799_ = v___y_3816_;
v___y_3800_ = v___y_3817_;
v___y_3801_ = v___y_3818_;
v___y_3802_ = v___y_3819_;
v___y_3803_ = v___y_3820_;
v___y_3804_ = v___y_3821_;
v___y_3805_ = v___y_3822_;
v___y_3806_ = v___y_3823_;
v___y_3807_ = v___y_3824_;
v___y_3808_ = v___y_3826_;
v___y_3809_ = v___y_3825_;
v___y_3810_ = v___y_3827_;
v___y_3811_ = v___y_3831_;
goto v___jp_3797_;
}
}
}
v___jp_3834_:
{
if (v_ctor_3844_ == 0)
{
lean_object* v_size_3850_; uint8_t v_interpreted_3851_; uint8_t v_ctor_3852_; 
v_size_3850_ = lean_ctor_get(v___y_3848_, 6);
lean_inc(v_size_3850_);
v_interpreted_3851_ = lean_ctor_get_uint8(v___y_3848_, sizeof(void*)*12 + 1);
v_ctor_3852_ = lean_ctor_get_uint8(v___y_3848_, sizeof(void*)*12 + 2);
v___y_3815_ = v___y_3835_;
v___y_3816_ = v___y_3836_;
v___y_3817_ = v___y_3837_;
v___y_3818_ = v___y_3838_;
v___y_3819_ = v___y_3839_;
v___y_3820_ = v___y_3840_;
v___y_3821_ = v___y_3841_;
v___y_3822_ = v___y_3842_;
v___y_3823_ = v___y_3843_;
v___y_3824_ = v___y_3845_;
v___y_3825_ = v___y_3846_;
v___y_3826_ = v___y_3847_;
v___y_3827_ = v___y_3848_;
v_size_3828_ = v_size_3850_;
v_interpreted_3829_ = v_interpreted_3851_;
v_ctor_3830_ = v_ctor_3852_;
v___y_3831_ = v___y_3849_;
goto v___jp_3814_;
}
else
{
uint8_t v_ctor_3853_; 
v_ctor_3853_ = lean_ctor_get_uint8(v___y_3848_, sizeof(void*)*12 + 2);
if (v_ctor_3853_ == 0)
{
v___y_3781_ = v___y_3835_;
v___y_3782_ = v___y_3836_;
v___y_3783_ = v___y_3837_;
v___y_3784_ = v___y_3838_;
v___y_3785_ = v___y_3839_;
v___y_3786_ = v___y_3840_;
v___y_3787_ = v___y_3841_;
v___y_3788_ = v___y_3842_;
v___y_3789_ = v___y_3843_;
v___y_3790_ = v___y_3845_;
v___y_3791_ = v___y_3847_;
v___y_3792_ = v___y_3846_;
v___y_3793_ = v___y_3848_;
v___y_3794_ = v___y_3849_;
goto v___jp_3780_;
}
else
{
lean_object* v_size_3854_; uint8_t v_interpreted_3855_; 
v_size_3854_ = lean_ctor_get(v___y_3848_, 6);
lean_inc(v_size_3854_);
v_interpreted_3855_ = lean_ctor_get_uint8(v___y_3848_, sizeof(void*)*12 + 1);
v___y_3815_ = v___y_3835_;
v___y_3816_ = v___y_3836_;
v___y_3817_ = v___y_3837_;
v___y_3818_ = v___y_3838_;
v___y_3819_ = v___y_3839_;
v___y_3820_ = v___y_3840_;
v___y_3821_ = v___y_3841_;
v___y_3822_ = v___y_3842_;
v___y_3823_ = v___y_3843_;
v___y_3824_ = v___y_3845_;
v___y_3825_ = v___y_3846_;
v___y_3826_ = v___y_3847_;
v___y_3827_ = v___y_3848_;
v_size_3828_ = v_size_3854_;
v_interpreted_3829_ = v_interpreted_3855_;
v_ctor_3830_ = v_ctor_3853_;
v___y_3831_ = v___y_3849_;
goto v___jp_3814_;
}
}
}
v___jp_3856_:
{
uint8_t v_interpreted_3871_; 
v_interpreted_3871_ = lean_ctor_get_uint8(v___y_3857_, sizeof(void*)*12 + 1);
if (v_interpreted_3871_ == 0)
{
uint8_t v_ctor_3872_; 
v_ctor_3872_ = lean_ctor_get_uint8(v___y_3857_, sizeof(void*)*12 + 2);
v___y_3835_ = v___y_3861_;
v___y_3836_ = v___y_3868_;
v___y_3837_ = v___y_3869_;
v___y_3838_ = v___y_3870_;
v___y_3839_ = v_valueInconsistency_3859_;
v___y_3840_ = v___y_3866_;
v___y_3841_ = v___y_3865_;
v___y_3842_ = v___y_3867_;
v___y_3843_ = v___y_3857_;
v_ctor_3844_ = v_ctor_3872_;
v___y_3845_ = v___y_3862_;
v___y_3846_ = v___y_3863_;
v___y_3847_ = v_trueEqFalse_3860_;
v___y_3848_ = v___y_3858_;
v___y_3849_ = v___y_3864_;
goto v___jp_3834_;
}
else
{
uint8_t v_interpreted_3873_; 
v_interpreted_3873_ = lean_ctor_get_uint8(v___y_3858_, sizeof(void*)*12 + 1);
if (v_interpreted_3873_ == 0)
{
v___y_3781_ = v___y_3861_;
v___y_3782_ = v___y_3868_;
v___y_3783_ = v___y_3869_;
v___y_3784_ = v___y_3870_;
v___y_3785_ = v_valueInconsistency_3859_;
v___y_3786_ = v___y_3866_;
v___y_3787_ = v___y_3865_;
v___y_3788_ = v___y_3867_;
v___y_3789_ = v___y_3857_;
v___y_3790_ = v___y_3862_;
v___y_3791_ = v_trueEqFalse_3860_;
v___y_3792_ = v___y_3863_;
v___y_3793_ = v___y_3858_;
v___y_3794_ = v___y_3864_;
goto v___jp_3780_;
}
else
{
uint8_t v_ctor_3874_; 
v_ctor_3874_ = lean_ctor_get_uint8(v___y_3857_, sizeof(void*)*12 + 2);
v___y_3835_ = v___y_3861_;
v___y_3836_ = v___y_3868_;
v___y_3837_ = v___y_3869_;
v___y_3838_ = v___y_3870_;
v___y_3839_ = v_valueInconsistency_3859_;
v___y_3840_ = v___y_3866_;
v___y_3841_ = v___y_3865_;
v___y_3842_ = v___y_3867_;
v___y_3843_ = v___y_3857_;
v_ctor_3844_ = v_ctor_3874_;
v___y_3845_ = v___y_3862_;
v___y_3846_ = v___y_3863_;
v___y_3847_ = v_trueEqFalse_3860_;
v___y_3848_ = v___y_3858_;
v___y_3849_ = v___y_3864_;
goto v___jp_3834_;
}
}
}
v___jp_3875_:
{
lean_object* v___y_3888_; uint8_t v___y_3889_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_markAsInconsistent___redArg(v___y_3877_, v___y_3884_, v___y_3876_, v___y_3880_, v___y_3883_);
v___y_3888_ = _res.v0;
v___y_3889_ = _res.v1;
}
if (v___y_3889_ == 0)
{
lean_dec(v___y_3888_);
v___y_3857_ = v___y_3882_;
v___y_3858_ = v___y_3886_;
v_valueInconsistency_3859_ = v___x_3677_;
v_trueEqFalse_3860_ = v___x_3682_;
v___y_3861_ = v___y_3877_;
v___y_3862_ = v___y_3885_;
v___y_3863_ = v___y_3879_;
v___y_3864_ = v___y_3878_;
v___y_3865_ = v___y_3887_;
v___y_3866_ = v___y_3881_;
v___y_3867_ = v___y_3884_;
v___y_3868_ = v___y_3876_;
v___y_3869_ = v___y_3880_;
v___y_3870_ = v___y_3883_;
goto v___jp_3856_;
}
else
{
lean_dec_ref(v___y_3886_);
lean_dec_ref(v___y_3882_);
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
struct lean_results_1 _res = {v___y_3888_, v___y_3889_};
return _res;
}
}
v___jp_3890_:
{
lean_object* v___y_3905_; uint8_t v___y_3906_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v___y_3895_, v___y_3898_, v___y_3901_, v___y_3891_, v___y_3896_, v___y_3900_);
v___y_3905_ = _res.v0;
v___y_3906_ = _res.v1;
}
if (v___y_3906_ == 0)
{
uint8_t v___x_3907_; 
v___x_3907_ = lean_unbox(v___y_3905_);
lean_dec(v___y_3905_);
if (v___x_3907_ == 0)
{
v___y_3857_ = v___y_3899_;
v___y_3858_ = v___y_3903_;
v_valueInconsistency_3859_ = v___x_3677_;
v_trueEqFalse_3860_ = v___x_3677_;
v___y_3861_ = v___y_3892_;
v___y_3862_ = v___y_3902_;
v___y_3863_ = v___y_3894_;
v___y_3864_ = v___y_3893_;
v___y_3865_ = v___y_3904_;
v___y_3866_ = v___y_3897_;
v___y_3867_ = v___y_3901_;
v___y_3868_ = v___y_3891_;
v___y_3869_ = v___y_3896_;
v___y_3870_ = v___y_3900_;
goto v___jp_3856_;
}
else
{
v___y_3857_ = v___y_3899_;
v___y_3858_ = v___y_3903_;
v_valueInconsistency_3859_ = v___x_3682_;
v_trueEqFalse_3860_ = v___x_3677_;
v___y_3861_ = v___y_3892_;
v___y_3862_ = v___y_3902_;
v___y_3863_ = v___y_3894_;
v___y_3864_ = v___y_3893_;
v___y_3865_ = v___y_3904_;
v___y_3866_ = v___y_3897_;
v___y_3867_ = v___y_3901_;
v___y_3868_ = v___y_3891_;
v___y_3869_ = v___y_3896_;
v___y_3870_ = v___y_3900_;
goto v___jp_3856_;
}
}
else
{
uint8_t v_tag_3908_; 
lean_dec_ref(v___y_3903_);
lean_dec_ref(v___y_3899_);
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
v_tag_3908_ = 1;
struct lean_results_1 _res = {v___y_3905_, v_tag_3908_};
return _res;
}
}
v___jp_3909_:
{
lean_object* v___x_3920_; lean_object* v___y_3921_; uint8_t v___y_3922_; 
v___x_3920_ = lean_st_ref_get(v___y_3910_);
lean_inc_ref(v_root_3673_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_3920_, v_root_3673_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
v___y_3921_ = _res.v0;
v___y_3922_ = _res.v1;
}
lean_dec(v___x_3920_);
if (v___y_3922_ == 0)
{
lean_object* v___x_3923_; lean_object* v___y_3924_; uint8_t v___y_3925_; 
v___x_3923_ = lean_st_ref_get(v___y_3910_);
lean_inc_ref(v_root_3674_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_getENode(v___x_3923_, v_root_3674_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
v___y_3924_ = _res.v0;
v___y_3925_ = _res.v1;
}
lean_dec(v___x_3923_);
if (v___y_3925_ == 0)
{
uint8_t v_interpreted_3926_; 
v_interpreted_3926_ = lean_ctor_get_uint8(v___y_3921_, sizeof(void*)*12 + 1);
if (v_interpreted_3926_ == 0)
{
uint8_t v_ctor_3927_; 
v_ctor_3927_ = lean_ctor_get_uint8(v___y_3921_, sizeof(void*)*12 + 2);
v___y_3835_ = v___y_3910_;
v___y_3836_ = v___y_3917_;
v___y_3837_ = v___y_3918_;
v___y_3838_ = v___y_3919_;
v___y_3839_ = v___x_3677_;
v___y_3840_ = v___y_3915_;
v___y_3841_ = v___y_3914_;
v___y_3842_ = v___y_3916_;
v___y_3843_ = v___y_3921_;
v_ctor_3844_ = v_ctor_3927_;
v___y_3845_ = v___y_3911_;
v___y_3846_ = v___y_3912_;
v___y_3847_ = v___x_3677_;
v___y_3848_ = v___y_3924_;
v___y_3849_ = v___y_3913_;
goto v___jp_3834_;
}
else
{
uint8_t v_interpreted_3928_; 
v_interpreted_3928_ = lean_ctor_get_uint8(v___y_3924_, sizeof(void*)*12 + 1);
if (v_interpreted_3928_ == 0)
{
v___y_3781_ = v___y_3910_;
v___y_3782_ = v___y_3917_;
v___y_3783_ = v___y_3918_;
v___y_3784_ = v___y_3919_;
v___y_3785_ = v___x_3677_;
v___y_3786_ = v___y_3915_;
v___y_3787_ = v___y_3914_;
v___y_3788_ = v___y_3916_;
v___y_3789_ = v___y_3921_;
v___y_3790_ = v___y_3911_;
v___y_3791_ = v___x_3677_;
v___y_3792_ = v___y_3912_;
v___y_3793_ = v___y_3924_;
v___y_3794_ = v___y_3913_;
goto v___jp_3780_;
}
else
{
lean_object* v_self_3929_; uint8_t v_ctor_3930_; uint8_t v_heqProofs_3931_; lean_object* v_self_3932_; uint8_t v_heqProofs_3933_; uint8_t v___x_3934_; 
v_self_3929_ = lean_ctor_get(v___y_3921_, 0);
v_ctor_3930_ = lean_ctor_get_uint8(v___y_3921_, sizeof(void*)*12 + 2);
v_heqProofs_3931_ = lean_ctor_get_uint8(v___y_3921_, sizeof(void*)*12 + 4);
v_self_3932_ = lean_ctor_get(v___y_3924_, 0);
v_heqProofs_3933_ = lean_ctor_get_uint8(v___y_3924_, sizeof(void*)*12 + 4);
v___x_3934_ = l_Lean_Expr_isTrue(v_root_3673_);
if (v___x_3934_ == 0)
{
uint8_t v___x_3935_; 
v___x_3935_ = l_Lean_Expr_isTrue(v_root_3674_);
if (v___x_3935_ == 0)
{
if (v_isHEq_3652_ == 0)
{
if (v_heqProofs_3931_ == 0)
{
if (v_heqProofs_3933_ == 0)
{
v___y_3835_ = v___y_3910_;
v___y_3836_ = v___y_3917_;
v___y_3837_ = v___y_3918_;
v___y_3838_ = v___y_3919_;
v___y_3839_ = v___x_3682_;
v___y_3840_ = v___y_3915_;
v___y_3841_ = v___y_3914_;
v___y_3842_ = v___y_3916_;
v___y_3843_ = v___y_3921_;
v_ctor_3844_ = v_ctor_3930_;
v___y_3845_ = v___y_3911_;
v___y_3846_ = v___y_3912_;
v___y_3847_ = v___x_3677_;
v___y_3848_ = v___y_3924_;
v___y_3849_ = v___y_3913_;
goto v___jp_3834_;
}
else
{
lean_inc_ref(v_self_3932_);
lean_inc_ref(v_self_3929_);
v___y_3891_ = v___y_3917_;
v___y_3892_ = v___y_3910_;
v___y_3893_ = v___y_3913_;
v___y_3894_ = v___y_3912_;
v___y_3895_ = v_self_3929_;
v___y_3896_ = v___y_3918_;
v___y_3897_ = v___y_3915_;
v___y_3898_ = v_self_3932_;
v___y_3899_ = v___y_3921_;
v___y_3900_ = v___y_3919_;
v___y_3901_ = v___y_3916_;
v___y_3902_ = v___y_3911_;
v___y_3903_ = v___y_3924_;
v___y_3904_ = v___y_3914_;
goto v___jp_3890_;
}
}
else
{
lean_inc_ref(v_self_3932_);
lean_inc_ref(v_self_3929_);
v___y_3891_ = v___y_3917_;
v___y_3892_ = v___y_3910_;
v___y_3893_ = v___y_3913_;
v___y_3894_ = v___y_3912_;
v___y_3895_ = v_self_3929_;
v___y_3896_ = v___y_3918_;
v___y_3897_ = v___y_3915_;
v___y_3898_ = v_self_3932_;
v___y_3899_ = v___y_3921_;
v___y_3900_ = v___y_3919_;
v___y_3901_ = v___y_3916_;
v___y_3902_ = v___y_3911_;
v___y_3903_ = v___y_3924_;
v___y_3904_ = v___y_3914_;
goto v___jp_3890_;
}
}
else
{
lean_inc_ref(v_self_3932_);
lean_inc_ref(v_self_3929_);
v___y_3891_ = v___y_3917_;
v___y_3892_ = v___y_3910_;
v___y_3893_ = v___y_3913_;
v___y_3894_ = v___y_3912_;
v___y_3895_ = v_self_3929_;
v___y_3896_ = v___y_3918_;
v___y_3897_ = v___y_3915_;
v___y_3898_ = v_self_3932_;
v___y_3899_ = v___y_3921_;
v___y_3900_ = v___y_3919_;
v___y_3901_ = v___y_3916_;
v___y_3902_ = v___y_3911_;
v___y_3903_ = v___y_3924_;
v___y_3904_ = v___y_3914_;
goto v___jp_3890_;
}
}
else
{
v___y_3876_ = v___y_3917_;
v___y_3877_ = v___y_3910_;
v___y_3878_ = v___y_3913_;
v___y_3879_ = v___y_3912_;
v___y_3880_ = v___y_3918_;
v___y_3881_ = v___y_3915_;
v___y_3882_ = v___y_3921_;
v___y_3883_ = v___y_3919_;
v___y_3884_ = v___y_3916_;
v___y_3885_ = v___y_3911_;
v___y_3886_ = v___y_3924_;
v___y_3887_ = v___y_3914_;
goto v___jp_3875_;
}
}
else
{
v___y_3876_ = v___y_3917_;
v___y_3877_ = v___y_3910_;
v___y_3878_ = v___y_3913_;
v___y_3879_ = v___y_3912_;
v___y_3880_ = v___y_3918_;
v___y_3881_ = v___y_3915_;
v___y_3882_ = v___y_3921_;
v___y_3883_ = v___y_3919_;
v___y_3884_ = v___y_3916_;
v___y_3885_ = v___y_3911_;
v___y_3886_ = v___y_3924_;
v___y_3887_ = v___y_3914_;
goto v___jp_3875_;
}
}
}
}
else
{
uint8_t v_tag_3936_; 
lean_dec(v___y_3921_);
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
v_tag_3936_ = 1;
struct lean_results_1 _res = {v___y_3924_, v_tag_3936_};
return _res;
}
}
else
{
uint8_t v_tag_3937_; 
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
v_tag_3937_ = 1;
struct lean_results_1 _res = {v___y_3921_, v_tag_3937_};
return _res;
}
}
}
else
{
lean_object* v_toCold_3964_; lean_object* v_options_3965_; uint8_t v_hasTrace_3966_; 
lean_dec(v___y_3671_);
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
v_toCold_3964_ = lean_ctor_get(v_a_3661_, 0);
v_options_3965_ = lean_ctor_get(v_toCold_3964_, 2);
v_hasTrace_3966_ = lean_ctor_get_uint8(v_options_3965_, sizeof(void*)*1);
if (v_hasTrace_3966_ == 0)
{
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
goto v___jp_3664_;
}
else
{
lean_object* v_inheritedTraceOptions_3967_; lean_object* v___x_3968_; lean_object* v___x_3969_; uint8_t v___x_3970_; 
v_inheritedTraceOptions_3967_ = lean_ctor_get(v_toCold_3964_, 11);
v___x_3968_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_3969_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_3970_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3967_, v_options_3965_, v___x_3969_);
if (v___x_3970_ == 0)
{
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
goto v___jp_3664_;
}
else
{
lean_object* v___y_3971_; uint8_t v___y_3972_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_3653_, v_a_3654_, v_a_3655_, v_a_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3971_ = _res.v0;
v___y_3972_ = _res.v1;
}
if (v___y_3972_ == 0)
{
lean_object* v___y_3973_; uint8_t v___y_3974_; 
lean_dec(v___y_3971_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_3649_, v_a_3653_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3973_ = _res.v0;
v___y_3974_ = _res.v1;
}
if (v___y_3974_ == 0)
{
lean_object* v___y_3975_; uint8_t v___y_3976_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_ppENodeRef___redArg(v_rhs_3650_, v_a_3653_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3975_ = _res.v0;
v___y_3976_ = _res.v1;
}
if (v___y_3976_ == 0)
{
lean_object* v___x_3977_; lean_object* v___x_3978_; lean_object* v___x_3979_; lean_object* v___x_3980_; lean_object* v___x_3981_; lean_object* v___y_3982_; uint8_t v___y_3983_; 
v___x_3977_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6);
v___x_3978_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3978_, 0, v___y_3973_);
lean_ctor_set(v___x_3978_, 1, v___x_3977_);
v___x_3979_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3979_, 0, v___x_3978_);
lean_ctor_set(v___x_3979_, 1, v___y_3975_);
v___x_3980_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8);
v___x_3981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3981_, 0, v___x_3979_);
lean_ctor_set(v___x_3981_, 1, v___x_3980_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_3968_, v___x_3981_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_);
v___y_3982_ = _res.v0;
v___y_3983_ = _res.v1;
}
if (v___y_3983_ == 0)
{
lean_dec(v___y_3982_);
goto v___jp_3664_;
}
else
{
struct lean_results_1 _res = {v___y_3982_, v___y_3983_};
return _res;
}
}
else
{
uint8_t v_tag_3984_; 
lean_dec(v___y_3973_);
v_tag_3984_ = 1;
struct lean_results_1 _res = {v___y_3975_, v_tag_3984_};
return _res;
}
}
else
{
uint8_t v_tag_3985_; 
lean_dec_ref(v_rhs_3650_);
v_tag_3985_ = 1;
struct lean_results_1 _res = {v___y_3973_, v_tag_3985_};
return _res;
}
}
else
{
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
struct lean_results_1 _res = {v___y_3971_, v___y_3972_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3986_; 
lean_dec(v___y_3668_);
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
v_tag_3986_ = 1;
struct lean_results_1 _res = {v___y_3671_, v_tag_3986_};
return _res;
}
}
else
{
uint8_t v_tag_3987_; 
lean_dec_ref(v_proof_3651_);
lean_dec_ref(v_rhs_3650_);
lean_dec_ref(v_lhs_3649_);
v_tag_3987_ = 1;
struct lean_results_1 _res = {v___y_3668_, v_tag_3987_};
return _res;
}
v___jp_3664_:
{
lean_object* v___x_3665_; uint8_t v_tag_3666_; 
v___x_3665_ = lean_box(0);
v_tag_3666_ = 0;
struct lean_results_1 _res = {v___x_3665_, v_tag_3666_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___boxed(lean_object* v_lhs_3988_, lean_object* v_rhs_3989_, lean_object* v_proof_3990_, lean_object* v_isHEq_3991_, lean_object* v_a_3992_, lean_object* v_a_3993_, lean_object* v_a_3994_, lean_object* v_a_3995_, lean_object* v_a_3996_, lean_object* v_a_3997_, lean_object* v_a_3998_, lean_object* v_a_3999_, lean_object* v_a_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_){
_start:
{
uint8_t v_isHEq_boxed_4003_; lean_object* v_res_4004_; 
v_isHEq_boxed_4003_ = lean_unbox(v_isHEq_3991_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_3988_, v_rhs_3989_, v_proof_3990_, v_isHEq_boxed_4003_, v_a_3992_, v_a_3993_, v_a_3994_, v_a_3995_, v_a_3996_, v_a_3997_, v_a_3998_, v_a_3999_, v_a_4000_, v_a_4001_);
v_res_4004_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4004_, 0, _res.v0);
}
lean_dec(v_a_4001_);
lean_dec_ref(v_a_4000_);
lean_dec(v_a_3999_);
lean_dec_ref(v_a_3998_);
lean_dec(v_a_3997_);
lean_dec_ref(v_a_3996_);
lean_dec(v_a_3995_);
lean_dec_ref(v_a_3994_);
lean_dec(v_a_3993_);
lean_dec(v_a_3992_);
return v_res_4004_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(lean_object* v_a_4007_){
_start:
{
lean_object* v___x_4009_; lean_object* v_toGoalState_4010_; lean_object* v_mvarId_4011_; lean_object* v___x_4013_; uint8_t v_isShared_4014_; uint8_t v_isSharedCheck_4053_; 
v___x_4009_ = lean_st_ref_take(v_a_4007_);
v_toGoalState_4010_ = lean_ctor_get(v___x_4009_, 0);
v_mvarId_4011_ = lean_ctor_get(v___x_4009_, 1);
v_isSharedCheck_4053_ = !lean_is_exclusive(v___x_4009_);
if (v_isSharedCheck_4053_ == 0)
{
v___x_4013_ = v___x_4009_;
v_isShared_4014_ = v_isSharedCheck_4053_;
goto v_resetjp_4012_;
}
else
{
lean_inc(v_mvarId_4011_);
lean_inc(v_toGoalState_4010_);
lean_dec(v___x_4009_);
v___x_4013_ = lean_box(0);
v_isShared_4014_ = v_isSharedCheck_4053_;
goto v_resetjp_4012_;
}
v_resetjp_4012_:
{
lean_object* v_nextDeclIdx_4015_; lean_object* v_enodeMap_4016_; lean_object* v_exprs_4017_; lean_object* v_parents_4018_; lean_object* v_congrTable_4019_; lean_object* v_appMap_4020_; lean_object* v_indicesFound_4021_; lean_object* v_internalizing_4022_; uint8_t v_inconsistent_4023_; lean_object* v_nextIdx_4024_; lean_object* v_newRawFacts_4025_; lean_object* v_facts_4026_; lean_object* v_extThms_4027_; lean_object* v_numExtInstances_4028_; lean_object* v_ematch_4029_; lean_object* v_inj_4030_; lean_object* v_split_4031_; lean_object* v_clean_4032_; lean_object* v_sstates_4033_; lean_object* v_goalStack_4034_; uint64_t v_introBase_4035_; lean_object* v_numIntros_4036_; lean_object* v_relevance_4037_; lean_object* v___x_4039_; uint8_t v_isShared_4040_; uint8_t v_isSharedCheck_4051_; 
v_nextDeclIdx_4015_ = lean_ctor_get(v_toGoalState_4010_, 0);
v_enodeMap_4016_ = lean_ctor_get(v_toGoalState_4010_, 1);
v_exprs_4017_ = lean_ctor_get(v_toGoalState_4010_, 2);
v_parents_4018_ = lean_ctor_get(v_toGoalState_4010_, 3);
v_congrTable_4019_ = lean_ctor_get(v_toGoalState_4010_, 4);
v_appMap_4020_ = lean_ctor_get(v_toGoalState_4010_, 5);
v_indicesFound_4021_ = lean_ctor_get(v_toGoalState_4010_, 6);
v_internalizing_4022_ = lean_ctor_get(v_toGoalState_4010_, 8);
v_inconsistent_4023_ = lean_ctor_get_uint8(v_toGoalState_4010_, sizeof(void*)*22 + 8);
v_nextIdx_4024_ = lean_ctor_get(v_toGoalState_4010_, 9);
v_newRawFacts_4025_ = lean_ctor_get(v_toGoalState_4010_, 10);
v_facts_4026_ = lean_ctor_get(v_toGoalState_4010_, 11);
v_extThms_4027_ = lean_ctor_get(v_toGoalState_4010_, 12);
v_numExtInstances_4028_ = lean_ctor_get(v_toGoalState_4010_, 13);
v_ematch_4029_ = lean_ctor_get(v_toGoalState_4010_, 14);
v_inj_4030_ = lean_ctor_get(v_toGoalState_4010_, 15);
v_split_4031_ = lean_ctor_get(v_toGoalState_4010_, 16);
v_clean_4032_ = lean_ctor_get(v_toGoalState_4010_, 17);
v_sstates_4033_ = lean_ctor_get(v_toGoalState_4010_, 18);
v_goalStack_4034_ = lean_ctor_get(v_toGoalState_4010_, 19);
v_introBase_4035_ = lean_ctor_get_uint64(v_toGoalState_4010_, sizeof(void*)*22);
v_numIntros_4036_ = lean_ctor_get(v_toGoalState_4010_, 20);
v_relevance_4037_ = lean_ctor_get(v_toGoalState_4010_, 21);
v_isSharedCheck_4051_ = !lean_is_exclusive(v_toGoalState_4010_);
if (v_isSharedCheck_4051_ == 0)
{
lean_object* v_unused_4052_; 
v_unused_4052_ = lean_ctor_get(v_toGoalState_4010_, 7);
lean_dec(v_unused_4052_);
v___x_4039_ = v_toGoalState_4010_;
v_isShared_4040_ = v_isSharedCheck_4051_;
goto v_resetjp_4038_;
}
else
{
lean_inc(v_relevance_4037_);
lean_inc(v_numIntros_4036_);
lean_inc(v_goalStack_4034_);
lean_inc(v_sstates_4033_);
lean_inc(v_clean_4032_);
lean_inc(v_split_4031_);
lean_inc(v_inj_4030_);
lean_inc(v_ematch_4029_);
lean_inc(v_numExtInstances_4028_);
lean_inc(v_extThms_4027_);
lean_inc(v_facts_4026_);
lean_inc(v_newRawFacts_4025_);
lean_inc(v_nextIdx_4024_);
lean_inc(v_internalizing_4022_);
lean_inc(v_indicesFound_4021_);
lean_inc(v_appMap_4020_);
lean_inc(v_congrTable_4019_);
lean_inc(v_parents_4018_);
lean_inc(v_exprs_4017_);
lean_inc(v_enodeMap_4016_);
lean_inc(v_nextDeclIdx_4015_);
lean_dec(v_toGoalState_4010_);
v___x_4039_ = lean_box(0);
v_isShared_4040_ = v_isSharedCheck_4051_;
goto v_resetjp_4038_;
}
v_resetjp_4038_:
{
lean_object* v___x_4041_; lean_object* v___x_4042_; lean_object* v___x_4044_; 
v___x_4041_ = lean_box(0);
v___x_4042_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0));
if (v_isShared_4040_ == 0)
{
lean_ctor_set(v___x_4039_, 7, v___x_4042_);
v___x_4044_ = v___x_4039_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4050_; 
v_reuseFailAlloc_4050_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4050_, 0, v_nextDeclIdx_4015_);
lean_ctor_set(v_reuseFailAlloc_4050_, 1, v_enodeMap_4016_);
lean_ctor_set(v_reuseFailAlloc_4050_, 2, v_exprs_4017_);
lean_ctor_set(v_reuseFailAlloc_4050_, 3, v_parents_4018_);
lean_ctor_set(v_reuseFailAlloc_4050_, 4, v_congrTable_4019_);
lean_ctor_set(v_reuseFailAlloc_4050_, 5, v_appMap_4020_);
lean_ctor_set(v_reuseFailAlloc_4050_, 6, v_indicesFound_4021_);
lean_ctor_set(v_reuseFailAlloc_4050_, 7, v___x_4042_);
lean_ctor_set(v_reuseFailAlloc_4050_, 8, v_internalizing_4022_);
lean_ctor_set(v_reuseFailAlloc_4050_, 9, v_nextIdx_4024_);
lean_ctor_set(v_reuseFailAlloc_4050_, 10, v_newRawFacts_4025_);
lean_ctor_set(v_reuseFailAlloc_4050_, 11, v_facts_4026_);
lean_ctor_set(v_reuseFailAlloc_4050_, 12, v_extThms_4027_);
lean_ctor_set(v_reuseFailAlloc_4050_, 13, v_numExtInstances_4028_);
lean_ctor_set(v_reuseFailAlloc_4050_, 14, v_ematch_4029_);
lean_ctor_set(v_reuseFailAlloc_4050_, 15, v_inj_4030_);
lean_ctor_set(v_reuseFailAlloc_4050_, 16, v_split_4031_);
lean_ctor_set(v_reuseFailAlloc_4050_, 17, v_clean_4032_);
lean_ctor_set(v_reuseFailAlloc_4050_, 18, v_sstates_4033_);
lean_ctor_set(v_reuseFailAlloc_4050_, 19, v_goalStack_4034_);
lean_ctor_set(v_reuseFailAlloc_4050_, 20, v_numIntros_4036_);
lean_ctor_set(v_reuseFailAlloc_4050_, 21, v_relevance_4037_);
lean_ctor_set_uint8(v_reuseFailAlloc_4050_, sizeof(void*)*22 + 8, v_inconsistent_4023_);
lean_ctor_set_uint64(v_reuseFailAlloc_4050_, sizeof(void*)*22, v_introBase_4035_);
v___x_4044_ = v_reuseFailAlloc_4050_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
lean_object* v___x_4046_; 
if (v_isShared_4014_ == 0)
{
lean_ctor_set(v___x_4013_, 0, v___x_4044_);
v___x_4046_ = v___x_4013_;
goto v_reusejp_4045_;
}
else
{
lean_object* v_reuseFailAlloc_4049_; 
v_reuseFailAlloc_4049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4049_, 0, v___x_4044_);
lean_ctor_set(v_reuseFailAlloc_4049_, 1, v_mvarId_4011_);
v___x_4046_ = v_reuseFailAlloc_4049_;
goto v_reusejp_4045_;
}
v_reusejp_4045_:
{
lean_object* v___x_4047_; uint8_t v_tag_4048_; 
v___x_4047_ = lean_st_ref_put(v_a_4007_, v___x_4046_);
v_tag_4048_ = 0;
struct lean_results_1 _res = {v___x_4041_, v_tag_4048_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___boxed(lean_object* v_a_4054_, lean_object* v_a_4055_){
_start:
{
lean_object* v_res_4056_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v_a_4054_);
v_res_4056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4056_, 0, _res.v0);
}
lean_dec(v_a_4054_);
return v_res_4056_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess(lean_object* v_a_4057_, lean_object* v_a_4058_, lean_object* v_a_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_, lean_object* v_a_4065_, lean_object* v_a_4066_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v_a_4057_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___boxed(lean_object* v_a_4070_, lean_object* v_a_4071_, lean_object* v_a_4072_, lean_object* v_a_4073_, lean_object* v_a_4074_, lean_object* v_a_4075_, lean_object* v_a_4076_, lean_object* v_a_4077_, lean_object* v_a_4078_, lean_object* v_a_4079_, lean_object* v_a_4080_){
_start:
{
lean_object* v_res_4081_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess(v_a_4070_, v_a_4071_, v_a_4072_, v_a_4073_, v_a_4074_, v_a_4075_, v_a_4076_, v_a_4077_, v_a_4078_, v_a_4079_);
v_res_4081_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4081_, 0, _res.v0);
}
lean_dec(v_a_4079_);
lean_dec_ref(v_a_4078_);
lean_dec(v_a_4077_);
lean_dec_ref(v_a_4076_);
lean_dec(v_a_4075_);
lean_dec_ref(v_a_4074_);
lean_dec(v_a_4073_);
lean_dec_ref(v_a_4072_);
lean_dec(v_a_4071_);
lean_dec(v_a_4070_);
return v_res_4081_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(lean_object* v_a_4082_){
_start:
{
lean_object* v___x_4084_; lean_object* v_toGoalState_4085_; lean_object* v_toProcess_4086_; lean_object* v___x_4087_; lean_object* v___x_4088_; lean_object* v___x_4089_; uint8_t v___x_4090_; 
v___x_4084_ = lean_st_ref_get(v_a_4082_);
v_toGoalState_4085_ = lean_ctor_get(v___x_4084_, 0);
lean_inc_ref(v_toGoalState_4085_);
lean_dec(v___x_4084_);
v_toProcess_4086_ = lean_ctor_get(v_toGoalState_4085_, 7);
lean_inc_ref(v_toProcess_4086_);
lean_dec_ref(v_toGoalState_4085_);
v___x_4087_ = lean_array_get_size(v_toProcess_4086_);
v___x_4088_ = lean_unsigned_to_nat(1u);
v___x_4089_ = lean_nat_sub(v___x_4087_, v___x_4088_);
v___x_4090_ = lean_nat_dec_lt(v___x_4089_, v___x_4087_);
if (v___x_4090_ == 0)
{
lean_object* v___x_4091_; uint8_t v_tag_4092_; 
lean_dec(v___x_4089_);
lean_dec_ref(v_toProcess_4086_);
v___x_4091_ = lean_box(0);
v_tag_4092_ = 0;
struct lean_results_1 _res = {v___x_4091_, v_tag_4092_};
return _res;
}
else
{
lean_object* v___x_4093_; lean_object* v___x_4094_; lean_object* v___x_4095_; lean_object* v_toGoalState_4096_; lean_object* v_mvarId_4097_; lean_object* v___x_4099_; uint8_t v_isShared_4100_; uint8_t v_isSharedCheck_4138_; 
v___x_4093_ = lean_array_fget(v_toProcess_4086_, v___x_4089_);
lean_dec(v___x_4089_);
lean_dec_ref(v_toProcess_4086_);
v___x_4094_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4094_, 0, v___x_4093_);
v___x_4095_ = lean_st_ref_take(v_a_4082_);
v_toGoalState_4096_ = lean_ctor_get(v___x_4095_, 0);
v_mvarId_4097_ = lean_ctor_get(v___x_4095_, 1);
v_isSharedCheck_4138_ = !lean_is_exclusive(v___x_4095_);
if (v_isSharedCheck_4138_ == 0)
{
v___x_4099_ = v___x_4095_;
v_isShared_4100_ = v_isSharedCheck_4138_;
goto v_resetjp_4098_;
}
else
{
lean_inc(v_mvarId_4097_);
lean_inc(v_toGoalState_4096_);
lean_dec(v___x_4095_);
v___x_4099_ = lean_box(0);
v_isShared_4100_ = v_isSharedCheck_4138_;
goto v_resetjp_4098_;
}
v_resetjp_4098_:
{
lean_object* v_nextDeclIdx_4101_; lean_object* v_enodeMap_4102_; lean_object* v_exprs_4103_; lean_object* v_parents_4104_; lean_object* v_congrTable_4105_; lean_object* v_appMap_4106_; lean_object* v_indicesFound_4107_; lean_object* v_toProcess_4108_; lean_object* v_internalizing_4109_; uint8_t v_inconsistent_4110_; lean_object* v_nextIdx_4111_; lean_object* v_newRawFacts_4112_; lean_object* v_facts_4113_; lean_object* v_extThms_4114_; lean_object* v_numExtInstances_4115_; lean_object* v_ematch_4116_; lean_object* v_inj_4117_; lean_object* v_split_4118_; lean_object* v_clean_4119_; lean_object* v_sstates_4120_; lean_object* v_goalStack_4121_; uint64_t v_introBase_4122_; lean_object* v_numIntros_4123_; lean_object* v_relevance_4124_; lean_object* v___x_4126_; uint8_t v_isShared_4127_; uint8_t v_isSharedCheck_4137_; 
v_nextDeclIdx_4101_ = lean_ctor_get(v_toGoalState_4096_, 0);
v_enodeMap_4102_ = lean_ctor_get(v_toGoalState_4096_, 1);
v_exprs_4103_ = lean_ctor_get(v_toGoalState_4096_, 2);
v_parents_4104_ = lean_ctor_get(v_toGoalState_4096_, 3);
v_congrTable_4105_ = lean_ctor_get(v_toGoalState_4096_, 4);
v_appMap_4106_ = lean_ctor_get(v_toGoalState_4096_, 5);
v_indicesFound_4107_ = lean_ctor_get(v_toGoalState_4096_, 6);
v_toProcess_4108_ = lean_ctor_get(v_toGoalState_4096_, 7);
v_internalizing_4109_ = lean_ctor_get(v_toGoalState_4096_, 8);
v_inconsistent_4110_ = lean_ctor_get_uint8(v_toGoalState_4096_, sizeof(void*)*22 + 8);
v_nextIdx_4111_ = lean_ctor_get(v_toGoalState_4096_, 9);
v_newRawFacts_4112_ = lean_ctor_get(v_toGoalState_4096_, 10);
v_facts_4113_ = lean_ctor_get(v_toGoalState_4096_, 11);
v_extThms_4114_ = lean_ctor_get(v_toGoalState_4096_, 12);
v_numExtInstances_4115_ = lean_ctor_get(v_toGoalState_4096_, 13);
v_ematch_4116_ = lean_ctor_get(v_toGoalState_4096_, 14);
v_inj_4117_ = lean_ctor_get(v_toGoalState_4096_, 15);
v_split_4118_ = lean_ctor_get(v_toGoalState_4096_, 16);
v_clean_4119_ = lean_ctor_get(v_toGoalState_4096_, 17);
v_sstates_4120_ = lean_ctor_get(v_toGoalState_4096_, 18);
v_goalStack_4121_ = lean_ctor_get(v_toGoalState_4096_, 19);
v_introBase_4122_ = lean_ctor_get_uint64(v_toGoalState_4096_, sizeof(void*)*22);
v_numIntros_4123_ = lean_ctor_get(v_toGoalState_4096_, 20);
v_relevance_4124_ = lean_ctor_get(v_toGoalState_4096_, 21);
v_isSharedCheck_4137_ = !lean_is_exclusive(v_toGoalState_4096_);
if (v_isSharedCheck_4137_ == 0)
{
v___x_4126_ = v_toGoalState_4096_;
v_isShared_4127_ = v_isSharedCheck_4137_;
goto v_resetjp_4125_;
}
else
{
lean_inc(v_relevance_4124_);
lean_inc(v_numIntros_4123_);
lean_inc(v_goalStack_4121_);
lean_inc(v_sstates_4120_);
lean_inc(v_clean_4119_);
lean_inc(v_split_4118_);
lean_inc(v_inj_4117_);
lean_inc(v_ematch_4116_);
lean_inc(v_numExtInstances_4115_);
lean_inc(v_extThms_4114_);
lean_inc(v_facts_4113_);
lean_inc(v_newRawFacts_4112_);
lean_inc(v_nextIdx_4111_);
lean_inc(v_internalizing_4109_);
lean_inc(v_toProcess_4108_);
lean_inc(v_indicesFound_4107_);
lean_inc(v_appMap_4106_);
lean_inc(v_congrTable_4105_);
lean_inc(v_parents_4104_);
lean_inc(v_exprs_4103_);
lean_inc(v_enodeMap_4102_);
lean_inc(v_nextDeclIdx_4101_);
lean_dec(v_toGoalState_4096_);
v___x_4126_ = lean_box(0);
v_isShared_4127_ = v_isSharedCheck_4137_;
goto v_resetjp_4125_;
}
v_resetjp_4125_:
{
lean_object* v___x_4128_; lean_object* v___x_4130_; 
v___x_4128_ = lean_array_pop(v_toProcess_4108_);
if (v_isShared_4127_ == 0)
{
lean_ctor_set(v___x_4126_, 7, v___x_4128_);
v___x_4130_ = v___x_4126_;
goto v_reusejp_4129_;
}
else
{
lean_object* v_reuseFailAlloc_4136_; 
v_reuseFailAlloc_4136_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4136_, 0, v_nextDeclIdx_4101_);
lean_ctor_set(v_reuseFailAlloc_4136_, 1, v_enodeMap_4102_);
lean_ctor_set(v_reuseFailAlloc_4136_, 2, v_exprs_4103_);
lean_ctor_set(v_reuseFailAlloc_4136_, 3, v_parents_4104_);
lean_ctor_set(v_reuseFailAlloc_4136_, 4, v_congrTable_4105_);
lean_ctor_set(v_reuseFailAlloc_4136_, 5, v_appMap_4106_);
lean_ctor_set(v_reuseFailAlloc_4136_, 6, v_indicesFound_4107_);
lean_ctor_set(v_reuseFailAlloc_4136_, 7, v___x_4128_);
lean_ctor_set(v_reuseFailAlloc_4136_, 8, v_internalizing_4109_);
lean_ctor_set(v_reuseFailAlloc_4136_, 9, v_nextIdx_4111_);
lean_ctor_set(v_reuseFailAlloc_4136_, 10, v_newRawFacts_4112_);
lean_ctor_set(v_reuseFailAlloc_4136_, 11, v_facts_4113_);
lean_ctor_set(v_reuseFailAlloc_4136_, 12, v_extThms_4114_);
lean_ctor_set(v_reuseFailAlloc_4136_, 13, v_numExtInstances_4115_);
lean_ctor_set(v_reuseFailAlloc_4136_, 14, v_ematch_4116_);
lean_ctor_set(v_reuseFailAlloc_4136_, 15, v_inj_4117_);
lean_ctor_set(v_reuseFailAlloc_4136_, 16, v_split_4118_);
lean_ctor_set(v_reuseFailAlloc_4136_, 17, v_clean_4119_);
lean_ctor_set(v_reuseFailAlloc_4136_, 18, v_sstates_4120_);
lean_ctor_set(v_reuseFailAlloc_4136_, 19, v_goalStack_4121_);
lean_ctor_set(v_reuseFailAlloc_4136_, 20, v_numIntros_4123_);
lean_ctor_set(v_reuseFailAlloc_4136_, 21, v_relevance_4124_);
lean_ctor_set_uint8(v_reuseFailAlloc_4136_, sizeof(void*)*22 + 8, v_inconsistent_4110_);
lean_ctor_set_uint64(v_reuseFailAlloc_4136_, sizeof(void*)*22, v_introBase_4122_);
v___x_4130_ = v_reuseFailAlloc_4136_;
goto v_reusejp_4129_;
}
v_reusejp_4129_:
{
lean_object* v___x_4132_; 
if (v_isShared_4100_ == 0)
{
lean_ctor_set(v___x_4099_, 0, v___x_4130_);
v___x_4132_ = v___x_4099_;
goto v_reusejp_4131_;
}
else
{
lean_object* v_reuseFailAlloc_4135_; 
v_reuseFailAlloc_4135_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4135_, 0, v___x_4130_);
lean_ctor_set(v_reuseFailAlloc_4135_, 1, v_mvarId_4097_);
v___x_4132_ = v_reuseFailAlloc_4135_;
goto v_reusejp_4131_;
}
v_reusejp_4131_:
{
lean_object* v___x_4133_; uint8_t v_tag_4134_; 
v___x_4133_ = lean_st_ref_put(v_a_4082_, v___x_4132_);
v_tag_4134_ = 0;
struct lean_results_1 _res = {v___x_4094_, v_tag_4134_};
return _res;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg___boxed(lean_object* v_a_4139_, lean_object* v_a_4140_){
_start:
{
lean_object* v_res_4141_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v_a_4139_);
v_res_4141_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4141_, 0, _res.v0);
}
lean_dec(v_a_4139_);
return v_res_4141_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f(lean_object* v_a_4142_, lean_object* v_a_4143_, lean_object* v_a_4144_, lean_object* v_a_4145_, lean_object* v_a_4146_, lean_object* v_a_4147_, lean_object* v_a_4148_, lean_object* v_a_4149_, lean_object* v_a_4150_, lean_object* v_a_4151_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v_a_4142_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___boxed(lean_object* v_a_4155_, lean_object* v_a_4156_, lean_object* v_a_4157_, lean_object* v_a_4158_, lean_object* v_a_4159_, lean_object* v_a_4160_, lean_object* v_a_4161_, lean_object* v_a_4162_, lean_object* v_a_4163_, lean_object* v_a_4164_, lean_object* v_a_4165_){
_start:
{
lean_object* v_res_4166_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f(v_a_4155_, v_a_4156_, v_a_4157_, v_a_4158_, v_a_4159_, v_a_4160_, v_a_4161_, v_a_4162_, v_a_4163_, v_a_4164_);
v_res_4166_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4166_, 0, _res.v0);
}
lean_dec(v_a_4164_);
lean_dec_ref(v_a_4163_);
lean_dec(v_a_4162_);
lean_dec_ref(v_a_4161_);
lean_dec(v_a_4160_);
lean_dec_ref(v_a_4159_);
lean_dec(v_a_4158_);
lean_dec_ref(v_a_4157_);
lean_dec(v_a_4156_);
lean_dec(v_a_4155_);
return v_res_4166_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(lean_object* v_lhs_4167_, lean_object* v_rhs_4168_, lean_object* v_proof_4169_, uint8_t v_isHEq_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_, lean_object* v_a_4174_, lean_object* v_a_4175_, lean_object* v_a_4176_, lean_object* v_a_4177_, lean_object* v_a_4178_, lean_object* v_a_4179_, lean_object* v_a_4180_){
_start:
{
lean_object* v___y_4182_; uint8_t v___y_4183_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_4167_, v_rhs_4168_, v_proof_4169_, v_isHEq_4170_, v_a_4171_, v_a_4172_, v_a_4173_, v_a_4174_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_);
v___y_4182_ = _res.v0;
v___y_4183_ = _res.v1;
}
if (v___y_4183_ == 0)
{
lean_object* v___x_4184_; 
lean_dec(v___y_4182_);
v___x_4184_ = lean_grind_process_to_do(v_a_4171_, v_a_4172_, v_a_4173_, v_a_4174_, v_a_4175_, v_a_4176_, v_a_4177_, v_a_4178_, v_a_4179_, v_a_4180_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4184_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4184_);
lean_dec_ref(v___x_4184_);
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4182_, v___y_4183_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore___boxed(lean_object* v_lhs_4185_, lean_object* v_rhs_4186_, lean_object* v_proof_4187_, lean_object* v_isHEq_4188_, lean_object* v_a_4189_, lean_object* v_a_4190_, lean_object* v_a_4191_, lean_object* v_a_4192_, lean_object* v_a_4193_, lean_object* v_a_4194_, lean_object* v_a_4195_, lean_object* v_a_4196_, lean_object* v_a_4197_, lean_object* v_a_4198_, lean_object* v_a_4199_){
_start:
{
uint8_t v_isHEq_boxed_4200_; lean_object* v_res_4201_; 
v_isHEq_boxed_4200_ = lean_unbox(v_isHEq_4188_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4185_, v_rhs_4186_, v_proof_4187_, v_isHEq_boxed_4200_, v_a_4189_, v_a_4190_, v_a_4191_, v_a_4192_, v_a_4193_, v_a_4194_, v_a_4195_, v_a_4196_, v_a_4197_, v_a_4198_);
v_res_4201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4201_, 0, _res.v0);
}
lean_dec(v_a_4198_);
lean_dec_ref(v_a_4197_);
lean_dec(v_a_4196_);
lean_dec_ref(v_a_4195_);
lean_dec(v_a_4194_);
lean_dec_ref(v_a_4193_);
lean_dec(v_a_4192_);
lean_dec_ref(v_a_4191_);
lean_dec(v_a_4190_);
lean_dec(v_a_4189_);
return v_res_4201_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(lean_object* v_lhs_4202_, lean_object* v_rhs_4203_, lean_object* v_proof_4204_, lean_object* v_a_4205_, lean_object* v_a_4206_, lean_object* v_a_4207_, lean_object* v_a_4208_, lean_object* v_a_4209_, lean_object* v_a_4210_, lean_object* v_a_4211_, lean_object* v_a_4212_, lean_object* v_a_4213_, lean_object* v_a_4214_){
_start:
{
uint8_t v___x_4216_; 
v___x_4216_ = 0;
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4202_, v_rhs_4203_, v_proof_4204_, v___x_4216_, v_a_4205_, v_a_4206_, v_a_4207_, v_a_4208_, v_a_4209_, v_a_4210_, v_a_4211_, v_a_4212_, v_a_4213_, v_a_4214_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq___boxed(lean_object* v_lhs_4219_, lean_object* v_rhs_4220_, lean_object* v_proof_4221_, lean_object* v_a_4222_, lean_object* v_a_4223_, lean_object* v_a_4224_, lean_object* v_a_4225_, lean_object* v_a_4226_, lean_object* v_a_4227_, lean_object* v_a_4228_, lean_object* v_a_4229_, lean_object* v_a_4230_, lean_object* v_a_4231_, lean_object* v_a_4232_){
_start:
{
lean_object* v_res_4233_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_lhs_4219_, v_rhs_4220_, v_proof_4221_, v_a_4222_, v_a_4223_, v_a_4224_, v_a_4225_, v_a_4226_, v_a_4227_, v_a_4228_, v_a_4229_, v_a_4230_, v_a_4231_);
v_res_4233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4233_, 0, _res.v0);
}
lean_dec(v_a_4231_);
lean_dec_ref(v_a_4230_);
lean_dec(v_a_4229_);
lean_dec_ref(v_a_4228_);
lean_dec(v_a_4227_);
lean_dec_ref(v_a_4226_);
lean_dec(v_a_4225_);
lean_dec_ref(v_a_4224_);
lean_dec(v_a_4223_);
lean_dec(v_a_4222_);
return v_res_4233_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq(lean_object* v_lhs_4234_, lean_object* v_rhs_4235_, lean_object* v_proof_4236_, lean_object* v_a_4237_, lean_object* v_a_4238_, lean_object* v_a_4239_, lean_object* v_a_4240_, lean_object* v_a_4241_, lean_object* v_a_4242_, lean_object* v_a_4243_, lean_object* v_a_4244_, lean_object* v_a_4245_, lean_object* v_a_4246_){
_start:
{
uint8_t v___x_4248_; 
v___x_4248_ = 1;
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4234_, v_rhs_4235_, v_proof_4236_, v___x_4248_, v_a_4237_, v_a_4238_, v_a_4239_, v_a_4240_, v_a_4241_, v_a_4242_, v_a_4243_, v_a_4244_, v_a_4245_, v_a_4246_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq___boxed(lean_object* v_lhs_4251_, lean_object* v_rhs_4252_, lean_object* v_proof_4253_, lean_object* v_a_4254_, lean_object* v_a_4255_, lean_object* v_a_4256_, lean_object* v_a_4257_, lean_object* v_a_4258_, lean_object* v_a_4259_, lean_object* v_a_4260_, lean_object* v_a_4261_, lean_object* v_a_4262_, lean_object* v_a_4263_, lean_object* v_a_4264_){
_start:
{
lean_object* v_res_4265_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq(v_lhs_4251_, v_rhs_4252_, v_proof_4253_, v_a_4254_, v_a_4255_, v_a_4256_, v_a_4257_, v_a_4258_, v_a_4259_, v_a_4260_, v_a_4261_, v_a_4262_, v_a_4263_);
v_res_4265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4265_, 0, _res.v0);
}
lean_dec(v_a_4263_);
lean_dec_ref(v_a_4262_);
lean_dec(v_a_4261_);
lean_dec_ref(v_a_4260_);
lean_dec(v_a_4259_);
lean_dec_ref(v_a_4258_);
lean_dec(v_a_4257_);
lean_dec_ref(v_a_4256_);
lean_dec(v_a_4255_);
lean_dec(v_a_4254_);
return v_res_4265_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(lean_object* v_fact_4266_, lean_object* v_a_4267_){
_start:
{
lean_object* v___x_4269_; lean_object* v_toGoalState_4270_; lean_object* v_mvarId_4271_; lean_object* v___x_4273_; uint8_t v_isShared_4274_; uint8_t v_isSharedCheck_4313_; 
v___x_4269_ = lean_st_ref_take(v_a_4267_);
v_toGoalState_4270_ = lean_ctor_get(v___x_4269_, 0);
v_mvarId_4271_ = lean_ctor_get(v___x_4269_, 1);
v_isSharedCheck_4313_ = !lean_is_exclusive(v___x_4269_);
if (v_isSharedCheck_4313_ == 0)
{
v___x_4273_ = v___x_4269_;
v_isShared_4274_ = v_isSharedCheck_4313_;
goto v_resetjp_4272_;
}
else
{
lean_inc(v_mvarId_4271_);
lean_inc(v_toGoalState_4270_);
lean_dec(v___x_4269_);
v___x_4273_ = lean_box(0);
v_isShared_4274_ = v_isSharedCheck_4313_;
goto v_resetjp_4272_;
}
v_resetjp_4272_:
{
lean_object* v_nextDeclIdx_4275_; lean_object* v_enodeMap_4276_; lean_object* v_exprs_4277_; lean_object* v_parents_4278_; lean_object* v_congrTable_4279_; lean_object* v_appMap_4280_; lean_object* v_indicesFound_4281_; lean_object* v_toProcess_4282_; lean_object* v_internalizing_4283_; uint8_t v_inconsistent_4284_; lean_object* v_nextIdx_4285_; lean_object* v_newRawFacts_4286_; lean_object* v_facts_4287_; lean_object* v_extThms_4288_; lean_object* v_numExtInstances_4289_; lean_object* v_ematch_4290_; lean_object* v_inj_4291_; lean_object* v_split_4292_; lean_object* v_clean_4293_; lean_object* v_sstates_4294_; lean_object* v_goalStack_4295_; uint64_t v_introBase_4296_; lean_object* v_numIntros_4297_; lean_object* v_relevance_4298_; lean_object* v___x_4300_; uint8_t v_isShared_4301_; uint8_t v_isSharedCheck_4312_; 
v_nextDeclIdx_4275_ = lean_ctor_get(v_toGoalState_4270_, 0);
v_enodeMap_4276_ = lean_ctor_get(v_toGoalState_4270_, 1);
v_exprs_4277_ = lean_ctor_get(v_toGoalState_4270_, 2);
v_parents_4278_ = lean_ctor_get(v_toGoalState_4270_, 3);
v_congrTable_4279_ = lean_ctor_get(v_toGoalState_4270_, 4);
v_appMap_4280_ = lean_ctor_get(v_toGoalState_4270_, 5);
v_indicesFound_4281_ = lean_ctor_get(v_toGoalState_4270_, 6);
v_toProcess_4282_ = lean_ctor_get(v_toGoalState_4270_, 7);
v_internalizing_4283_ = lean_ctor_get(v_toGoalState_4270_, 8);
v_inconsistent_4284_ = lean_ctor_get_uint8(v_toGoalState_4270_, sizeof(void*)*22 + 8);
v_nextIdx_4285_ = lean_ctor_get(v_toGoalState_4270_, 9);
v_newRawFacts_4286_ = lean_ctor_get(v_toGoalState_4270_, 10);
v_facts_4287_ = lean_ctor_get(v_toGoalState_4270_, 11);
v_extThms_4288_ = lean_ctor_get(v_toGoalState_4270_, 12);
v_numExtInstances_4289_ = lean_ctor_get(v_toGoalState_4270_, 13);
v_ematch_4290_ = lean_ctor_get(v_toGoalState_4270_, 14);
v_inj_4291_ = lean_ctor_get(v_toGoalState_4270_, 15);
v_split_4292_ = lean_ctor_get(v_toGoalState_4270_, 16);
v_clean_4293_ = lean_ctor_get(v_toGoalState_4270_, 17);
v_sstates_4294_ = lean_ctor_get(v_toGoalState_4270_, 18);
v_goalStack_4295_ = lean_ctor_get(v_toGoalState_4270_, 19);
v_introBase_4296_ = lean_ctor_get_uint64(v_toGoalState_4270_, sizeof(void*)*22);
v_numIntros_4297_ = lean_ctor_get(v_toGoalState_4270_, 20);
v_relevance_4298_ = lean_ctor_get(v_toGoalState_4270_, 21);
v_isSharedCheck_4312_ = !lean_is_exclusive(v_toGoalState_4270_);
if (v_isSharedCheck_4312_ == 0)
{
v___x_4300_ = v_toGoalState_4270_;
v_isShared_4301_ = v_isSharedCheck_4312_;
goto v_resetjp_4299_;
}
else
{
lean_inc(v_relevance_4298_);
lean_inc(v_numIntros_4297_);
lean_inc(v_goalStack_4295_);
lean_inc(v_sstates_4294_);
lean_inc(v_clean_4293_);
lean_inc(v_split_4292_);
lean_inc(v_inj_4291_);
lean_inc(v_ematch_4290_);
lean_inc(v_numExtInstances_4289_);
lean_inc(v_extThms_4288_);
lean_inc(v_facts_4287_);
lean_inc(v_newRawFacts_4286_);
lean_inc(v_nextIdx_4285_);
lean_inc(v_internalizing_4283_);
lean_inc(v_toProcess_4282_);
lean_inc(v_indicesFound_4281_);
lean_inc(v_appMap_4280_);
lean_inc(v_congrTable_4279_);
lean_inc(v_parents_4278_);
lean_inc(v_exprs_4277_);
lean_inc(v_enodeMap_4276_);
lean_inc(v_nextDeclIdx_4275_);
lean_dec(v_toGoalState_4270_);
v___x_4300_ = lean_box(0);
v_isShared_4301_ = v_isSharedCheck_4312_;
goto v_resetjp_4299_;
}
v_resetjp_4299_:
{
lean_object* v___x_4302_; lean_object* v___x_4303_; lean_object* v___x_4305_; 
v___x_4302_ = lean_box(0);
v___x_4303_ = l_Lean_PersistentArray_push___redArg(v_facts_4287_, v_fact_4266_);
if (v_isShared_4301_ == 0)
{
lean_ctor_set(v___x_4300_, 11, v___x_4303_);
v___x_4305_ = v___x_4300_;
goto v_reusejp_4304_;
}
else
{
lean_object* v_reuseFailAlloc_4311_; 
v_reuseFailAlloc_4311_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4311_, 0, v_nextDeclIdx_4275_);
lean_ctor_set(v_reuseFailAlloc_4311_, 1, v_enodeMap_4276_);
lean_ctor_set(v_reuseFailAlloc_4311_, 2, v_exprs_4277_);
lean_ctor_set(v_reuseFailAlloc_4311_, 3, v_parents_4278_);
lean_ctor_set(v_reuseFailAlloc_4311_, 4, v_congrTable_4279_);
lean_ctor_set(v_reuseFailAlloc_4311_, 5, v_appMap_4280_);
lean_ctor_set(v_reuseFailAlloc_4311_, 6, v_indicesFound_4281_);
lean_ctor_set(v_reuseFailAlloc_4311_, 7, v_toProcess_4282_);
lean_ctor_set(v_reuseFailAlloc_4311_, 8, v_internalizing_4283_);
lean_ctor_set(v_reuseFailAlloc_4311_, 9, v_nextIdx_4285_);
lean_ctor_set(v_reuseFailAlloc_4311_, 10, v_newRawFacts_4286_);
lean_ctor_set(v_reuseFailAlloc_4311_, 11, v___x_4303_);
lean_ctor_set(v_reuseFailAlloc_4311_, 12, v_extThms_4288_);
lean_ctor_set(v_reuseFailAlloc_4311_, 13, v_numExtInstances_4289_);
lean_ctor_set(v_reuseFailAlloc_4311_, 14, v_ematch_4290_);
lean_ctor_set(v_reuseFailAlloc_4311_, 15, v_inj_4291_);
lean_ctor_set(v_reuseFailAlloc_4311_, 16, v_split_4292_);
lean_ctor_set(v_reuseFailAlloc_4311_, 17, v_clean_4293_);
lean_ctor_set(v_reuseFailAlloc_4311_, 18, v_sstates_4294_);
lean_ctor_set(v_reuseFailAlloc_4311_, 19, v_goalStack_4295_);
lean_ctor_set(v_reuseFailAlloc_4311_, 20, v_numIntros_4297_);
lean_ctor_set(v_reuseFailAlloc_4311_, 21, v_relevance_4298_);
lean_ctor_set_uint8(v_reuseFailAlloc_4311_, sizeof(void*)*22 + 8, v_inconsistent_4284_);
lean_ctor_set_uint64(v_reuseFailAlloc_4311_, sizeof(void*)*22, v_introBase_4296_);
v___x_4305_ = v_reuseFailAlloc_4311_;
goto v_reusejp_4304_;
}
v_reusejp_4304_:
{
lean_object* v___x_4307_; 
if (v_isShared_4274_ == 0)
{
lean_ctor_set(v___x_4273_, 0, v___x_4305_);
v___x_4307_ = v___x_4273_;
goto v_reusejp_4306_;
}
else
{
lean_object* v_reuseFailAlloc_4310_; 
v_reuseFailAlloc_4310_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4310_, 0, v___x_4305_);
lean_ctor_set(v_reuseFailAlloc_4310_, 1, v_mvarId_4271_);
v___x_4307_ = v_reuseFailAlloc_4310_;
goto v_reusejp_4306_;
}
v_reusejp_4306_:
{
lean_object* v___x_4308_; uint8_t v_tag_4309_; 
v___x_4308_ = lean_st_ref_put(v_a_4267_, v___x_4307_);
v_tag_4309_ = 0;
struct lean_results_1 _res = {v___x_4302_, v_tag_4309_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg___boxed(lean_object* v_fact_4314_, lean_object* v_a_4315_, lean_object* v_a_4316_){
_start:
{
lean_object* v_res_4317_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_4314_, v_a_4315_);
v_res_4317_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4317_, 0, _res.v0);
}
lean_dec(v_a_4315_);
return v_res_4317_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact(lean_object* v_fact_4318_, lean_object* v_a_4319_, lean_object* v_a_4320_, lean_object* v_a_4321_, lean_object* v_a_4322_, lean_object* v_a_4323_, lean_object* v_a_4324_, lean_object* v_a_4325_, lean_object* v_a_4326_, lean_object* v_a_4327_, lean_object* v_a_4328_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_4318_, v_a_4319_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___boxed(lean_object* v_fact_4332_, lean_object* v_a_4333_, lean_object* v_a_4334_, lean_object* v_a_4335_, lean_object* v_a_4336_, lean_object* v_a_4337_, lean_object* v_a_4338_, lean_object* v_a_4339_, lean_object* v_a_4340_, lean_object* v_a_4341_, lean_object* v_a_4342_, lean_object* v_a_4343_){
_start:
{
lean_object* v_res_4344_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact(v_fact_4332_, v_a_4333_, v_a_4334_, v_a_4335_, v_a_4336_, v_a_4337_, v_a_4338_, v_a_4339_, v_a_4340_, v_a_4341_, v_a_4342_);
v_res_4344_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4344_, 0, _res.v0);
}
lean_dec(v_a_4342_);
lean_dec_ref(v_a_4341_);
lean_dec(v_a_4340_);
lean_dec_ref(v_a_4339_);
lean_dec(v_a_4338_);
lean_dec_ref(v_a_4337_);
lean_dec(v_a_4336_);
lean_dec_ref(v_a_4335_);
lean_dec(v_a_4334_);
lean_dec(v_a_4333_);
return v_res_4344_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addNewEq(lean_object* v_lhs_4345_, lean_object* v_rhs_4346_, lean_object* v_proof_4347_, lean_object* v_generation_4348_, lean_object* v_a_4349_, lean_object* v_a_4350_, lean_object* v_a_4351_, lean_object* v_a_4352_, lean_object* v_a_4353_, lean_object* v_a_4354_, lean_object* v_a_4355_, lean_object* v_a_4356_, lean_object* v_a_4357_, lean_object* v_a_4358_){
_start:
{
lean_object* v___y_4360_; uint8_t v___y_4361_; 
lean_inc_ref(v_rhs_4346_);
lean_inc_ref(v_lhs_4345_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_lhs_4345_, v_rhs_4346_, v_a_4355_, v_a_4356_, v_a_4357_, v_a_4358_);
v___y_4360_ = _res.v0;
v___y_4361_ = _res.v1;
}
if (v___y_4361_ == 0)
{
lean_object* v___y_4362_; uint8_t v___y_4363_; lean_object* v___x_4364_; lean_object* v___x_4365_; 
lean_inc(v___y_4360_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v___y_4360_, v_a_4349_);
v___y_4362_ = _res.v0;
v___y_4363_ = _res.v1;
}
lean_dec(v___y_4362_);
v___x_4364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4364_, 0, v___y_4360_);
lean_inc_ref(v___x_4364_);
lean_inc(v_generation_4348_);
lean_inc_ref(v_lhs_4345_);
v___x_4365_ = lean_grind_internalize(v_lhs_4345_, v_generation_4348_, v___x_4364_, v_a_4349_, v_a_4350_, v_a_4351_, v_a_4352_, v_a_4353_, v_a_4354_, v_a_4355_, v_a_4356_, v_a_4357_, v_a_4358_);
if (lean_ptr_tag(v___x_4365_) == 0)
{
lean_object* v___x_4366_; 
lean_dec_ref_known(v___x_4365_, 1);
lean_inc_ref(v_rhs_4346_);
v___x_4366_ = lean_grind_internalize(v_rhs_4346_, v_generation_4348_, v___x_4364_, v_a_4349_, v_a_4350_, v_a_4351_, v_a_4352_, v_a_4353_, v_a_4354_, v_a_4355_, v_a_4356_, v_a_4357_, v_a_4358_);
if (lean_ptr_tag(v___x_4366_) == 0)
{
lean_dec_ref_known(v___x_4366_, 1);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_lhs_4345_, v_rhs_4346_, v_proof_4347_, v_a_4349_, v_a_4350_, v_a_4351_, v_a_4352_, v_a_4353_, v_a_4354_, v_a_4355_, v_a_4356_, v_a_4357_, v_a_4358_);
}
else
{
lean_dec_ref(v_proof_4347_);
lean_dec_ref(v_rhs_4346_);
lean_dec_ref(v_lhs_4345_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4366_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4366_);
lean_dec_ref(v___x_4366_);
return _res;
}
}
else
{
lean_dec_ref_known(v___x_4364_, 1);
lean_dec(v_generation_4348_);
lean_dec_ref(v_proof_4347_);
lean_dec_ref(v_rhs_4346_);
lean_dec_ref(v_lhs_4345_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4365_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4365_);
lean_dec_ref(v___x_4365_);
return _res;
}
}
else
{
uint8_t v_tag_4369_; 
lean_dec(v_generation_4348_);
lean_dec_ref(v_proof_4347_);
lean_dec_ref(v_rhs_4346_);
lean_dec_ref(v_lhs_4345_);
v_tag_4369_ = 1;
struct lean_results_1 _res = {v___y_4360_, v_tag_4369_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNewEq___boxed(lean_object* v_lhs_4370_, lean_object* v_rhs_4371_, lean_object* v_proof_4372_, lean_object* v_generation_4373_, lean_object* v_a_4374_, lean_object* v_a_4375_, lean_object* v_a_4376_, lean_object* v_a_4377_, lean_object* v_a_4378_, lean_object* v_a_4379_, lean_object* v_a_4380_, lean_object* v_a_4381_, lean_object* v_a_4382_, lean_object* v_a_4383_, lean_object* v_a_4384_){
_start:
{
lean_object* v_res_4385_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNewEq(v_lhs_4370_, v_rhs_4371_, v_proof_4372_, v_generation_4373_, v_a_4374_, v_a_4375_, v_a_4376_, v_a_4377_, v_a_4378_, v_a_4379_, v_a_4380_, v_a_4381_, v_a_4382_, v_a_4383_);
v_res_4385_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4385_, 0, _res.v0);
}
lean_dec(v_a_4383_);
lean_dec_ref(v_a_4382_);
lean_dec(v_a_4381_);
lean_dec_ref(v_a_4380_);
lean_dec(v_a_4379_);
lean_dec_ref(v_a_4378_);
lean_dec(v_a_4377_);
lean_dec_ref(v_a_4376_);
lean_dec(v_a_4375_);
lean_dec(v_a_4374_);
return v_res_4385_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(lean_object* v_proof_4386_, lean_object* v_generation_4387_, lean_object* v_p_4388_, uint8_t v_isNeg_4389_, lean_object* v_a_4390_, lean_object* v_a_4391_, lean_object* v_a_4392_, lean_object* v_a_4393_, lean_object* v_a_4394_, lean_object* v_a_4395_, lean_object* v_a_4396_, lean_object* v_a_4397_, lean_object* v_a_4398_, lean_object* v_a_4399_){
_start:
{
lean_object* v___x_4401_; lean_object* v___x_4402_; 
v___x_4401_ = lean_box(0);
lean_inc_ref(v_p_4388_);
v___x_4402_ = lean_grind_internalize(v_p_4388_, v_generation_4387_, v___x_4401_, v_a_4390_, v_a_4391_, v_a_4392_, v_a_4393_, v_a_4394_, v_a_4395_, v_a_4396_, v_a_4397_, v_a_4398_, v_a_4399_);
if (lean_ptr_tag(v___x_4402_) == 0)
{
lean_dec_ref_known(v___x_4402_, 1);
if (v_isNeg_4389_ == 0)
{
lean_object* v___y_4403_; uint8_t v___y_4404_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_4394_);
v___y_4403_ = _res.v0;
v___y_4404_ = _res.v1;
}
if (v___y_4404_ == 0)
{
lean_object* v___y_4405_; uint8_t v___y_4406_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrue(v_proof_4386_, v_a_4396_, v_a_4397_, v_a_4398_, v_a_4399_);
v___y_4405_ = _res.v0;
v___y_4406_ = _res.v1;
}
if (v___y_4406_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4388_, v___y_4403_, v___y_4405_, v_a_4390_, v_a_4391_, v_a_4392_, v_a_4393_, v_a_4394_, v_a_4395_, v_a_4396_, v_a_4397_, v_a_4398_, v_a_4399_);
}
else
{
uint8_t v_tag_4409_; 
lean_dec(v___y_4403_);
lean_dec_ref(v_p_4388_);
v_tag_4409_ = 1;
struct lean_results_1 _res = {v___y_4405_, v_tag_4409_};
return _res;
}
}
else
{
uint8_t v_tag_4410_; 
lean_dec_ref(v_p_4388_);
lean_dec_ref(v_proof_4386_);
v_tag_4410_ = 1;
struct lean_results_1 _res = {v___y_4403_, v_tag_4410_};
return _res;
}
}
else
{
lean_object* v___y_4411_; uint8_t v___y_4412_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_4394_);
v___y_4411_ = _res.v0;
v___y_4412_ = _res.v1;
}
if (v___y_4412_ == 0)
{
lean_object* v___y_4413_; uint8_t v___y_4414_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqFalse(v_proof_4386_, v_a_4396_, v_a_4397_, v_a_4398_, v_a_4399_);
v___y_4413_ = _res.v0;
v___y_4414_ = _res.v1;
}
if (v___y_4414_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4388_, v___y_4411_, v___y_4413_, v_a_4390_, v_a_4391_, v_a_4392_, v_a_4393_, v_a_4394_, v_a_4395_, v_a_4396_, v_a_4397_, v_a_4398_, v_a_4399_);
}
else
{
uint8_t v_tag_4417_; 
lean_dec(v___y_4411_);
lean_dec_ref(v_p_4388_);
v_tag_4417_ = 1;
struct lean_results_1 _res = {v___y_4413_, v_tag_4417_};
return _res;
}
}
else
{
uint8_t v_tag_4418_; 
lean_dec_ref(v_p_4388_);
lean_dec_ref(v_proof_4386_);
v_tag_4418_ = 1;
struct lean_results_1 _res = {v___y_4411_, v_tag_4418_};
return _res;
}
}
}
else
{
lean_dec_ref(v_p_4388_);
lean_dec_ref(v_proof_4386_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4402_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4402_);
lean_dec_ref(v___x_4402_);
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact___boxed(lean_object* v_proof_4419_, lean_object* v_generation_4420_, lean_object* v_p_4421_, lean_object* v_isNeg_4422_, lean_object* v_a_4423_, lean_object* v_a_4424_, lean_object* v_a_4425_, lean_object* v_a_4426_, lean_object* v_a_4427_, lean_object* v_a_4428_, lean_object* v_a_4429_, lean_object* v_a_4430_, lean_object* v_a_4431_, lean_object* v_a_4432_, lean_object* v_a_4433_){
_start:
{
uint8_t v_isNeg_boxed_4434_; lean_object* v_res_4435_; 
v_isNeg_boxed_4434_ = lean_unbox(v_isNeg_4422_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4419_, v_generation_4420_, v_p_4421_, v_isNeg_boxed_4434_, v_a_4423_, v_a_4424_, v_a_4425_, v_a_4426_, v_a_4427_, v_a_4428_, v_a_4429_, v_a_4430_, v_a_4431_, v_a_4432_);
v_res_4435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4435_, 0, _res.v0);
}
lean_dec(v_a_4432_);
lean_dec_ref(v_a_4431_);
lean_dec(v_a_4430_);
lean_dec_ref(v_a_4429_);
lean_dec(v_a_4428_);
lean_dec_ref(v_a_4427_);
lean_dec(v_a_4426_);
lean_dec_ref(v_a_4425_);
lean_dec(v_a_4424_);
lean_dec(v_a_4423_);
return v_res_4435_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(lean_object* v_proof_4436_, lean_object* v_generation_4437_, lean_object* v_p_4438_, lean_object* v_lhs_4439_, lean_object* v_rhs_4440_, uint8_t v_isNeg_4441_, uint8_t v_isHEq_4442_, lean_object* v_a_4443_, lean_object* v_a_4444_, lean_object* v_a_4445_, lean_object* v_a_4446_, lean_object* v_a_4447_, lean_object* v_a_4448_, lean_object* v_a_4449_, lean_object* v_a_4450_, lean_object* v_a_4451_, lean_object* v_a_4452_){
_start:
{
if (v_isNeg_4441_ == 0)
{
lean_object* v___x_4454_; lean_object* v___x_4455_; 
lean_inc_ref(v_p_4438_);
v___x_4454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4454_, 0, v_p_4438_);
lean_inc_ref(v___x_4454_);
lean_inc(v_generation_4437_);
lean_inc_ref(v_lhs_4439_);
v___x_4455_ = lean_grind_internalize(v_lhs_4439_, v_generation_4437_, v___x_4454_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
if (lean_ptr_tag(v___x_4455_) == 0)
{
lean_object* v___x_4456_; 
lean_dec_ref_known(v___x_4455_, 1);
lean_inc_ref(v_rhs_4440_);
v___x_4456_ = lean_grind_internalize(v_rhs_4440_, v_generation_4437_, v___x_4454_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
if (lean_ptr_tag(v___x_4456_) == 0)
{
lean_object* v___x_4457_; lean_object* v___y_4458_; uint8_t v___y_4459_; 
lean_dec_ref_known(v___x_4456_, 1);
v___x_4457_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_internalize(v_p_4438_, v___x_4457_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
v___y_4458_ = _res.v0;
v___y_4459_ = _res.v1;
}
if (v___y_4459_ == 0)
{
lean_dec(v___y_4458_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4439_, v_rhs_4440_, v_proof_4436_, v_isHEq_4442_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
}
else
{
lean_dec_ref(v_rhs_4440_);
lean_dec_ref(v_lhs_4439_);
lean_dec_ref(v_proof_4436_);
struct lean_results_1 _res = {v___y_4458_, v___y_4459_};
return _res;
}
}
else
{
lean_dec_ref(v_rhs_4440_);
lean_dec_ref(v_lhs_4439_);
lean_dec_ref(v_p_4438_);
lean_dec_ref(v_proof_4436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4456_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4456_);
lean_dec_ref(v___x_4456_);
return _res;
}
}
else
{
lean_dec_ref_known(v___x_4454_, 1);
lean_dec_ref(v_rhs_4440_);
lean_dec_ref(v_lhs_4439_);
lean_dec_ref(v_p_4438_);
lean_dec(v_generation_4437_);
lean_dec_ref(v_proof_4436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4455_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4455_);
lean_dec_ref(v___x_4455_);
return _res;
}
}
else
{
lean_object* v___x_4462_; lean_object* v___x_4463_; 
lean_dec_ref(v_rhs_4440_);
lean_dec_ref(v_lhs_4439_);
v___x_4462_ = lean_box(0);
lean_inc_ref(v_p_4438_);
v___x_4463_ = lean_grind_internalize(v_p_4438_, v_generation_4437_, v___x_4462_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
if (lean_ptr_tag(v___x_4463_) == 0)
{
lean_object* v___y_4464_; uint8_t v___y_4465_; 
lean_dec_ref_known(v___x_4463_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_4447_);
v___y_4464_ = _res.v0;
v___y_4465_ = _res.v1;
}
if (v___y_4465_ == 0)
{
lean_object* v___y_4466_; uint8_t v___y_4467_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqFalse(v_proof_4436_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
v___y_4466_ = _res.v0;
v___y_4467_ = _res.v1;
}
if (v___y_4467_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4438_, v___y_4464_, v___y_4466_, v_a_4443_, v_a_4444_, v_a_4445_, v_a_4446_, v_a_4447_, v_a_4448_, v_a_4449_, v_a_4450_, v_a_4451_, v_a_4452_);
}
else
{
uint8_t v_tag_4470_; 
lean_dec(v___y_4464_);
lean_dec_ref(v_p_4438_);
v_tag_4470_ = 1;
struct lean_results_1 _res = {v___y_4466_, v_tag_4470_};
return _res;
}
}
else
{
uint8_t v_tag_4471_; 
lean_dec_ref(v_p_4438_);
lean_dec_ref(v_proof_4436_);
v_tag_4471_ = 1;
struct lean_results_1 _res = {v___y_4464_, v_tag_4471_};
return _res;
}
}
else
{
lean_dec_ref(v_p_4438_);
lean_dec_ref(v_proof_4436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4463_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4463_);
lean_dec_ref(v___x_4463_);
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq___boxed(lean_object** _args){
lean_object* v_proof_4472_ = _args[0];
lean_object* v_generation_4473_ = _args[1];
lean_object* v_p_4474_ = _args[2];
lean_object* v_lhs_4475_ = _args[3];
lean_object* v_rhs_4476_ = _args[4];
lean_object* v_isNeg_4477_ = _args[5];
lean_object* v_isHEq_4478_ = _args[6];
lean_object* v_a_4479_ = _args[7];
lean_object* v_a_4480_ = _args[8];
lean_object* v_a_4481_ = _args[9];
lean_object* v_a_4482_ = _args[10];
lean_object* v_a_4483_ = _args[11];
lean_object* v_a_4484_ = _args[12];
lean_object* v_a_4485_ = _args[13];
lean_object* v_a_4486_ = _args[14];
lean_object* v_a_4487_ = _args[15];
lean_object* v_a_4488_ = _args[16];
lean_object* v_a_4489_ = _args[17];
_start:
{
uint8_t v_isNeg_boxed_4490_; uint8_t v_isHEq_boxed_4491_; lean_object* v_res_4492_; 
v_isNeg_boxed_4490_ = lean_unbox(v_isNeg_4477_);
v_isHEq_boxed_4491_ = lean_unbox(v_isHEq_4478_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_4472_, v_generation_4473_, v_p_4474_, v_lhs_4475_, v_rhs_4476_, v_isNeg_boxed_4490_, v_isHEq_boxed_4491_, v_a_4479_, v_a_4480_, v_a_4481_, v_a_4482_, v_a_4483_, v_a_4484_, v_a_4485_, v_a_4486_, v_a_4487_, v_a_4488_);
v_res_4492_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4492_, 0, _res.v0);
}
lean_dec(v_a_4488_);
lean_dec_ref(v_a_4487_);
lean_dec(v_a_4486_);
lean_dec_ref(v_a_4485_);
lean_dec(v_a_4484_);
lean_dec_ref(v_a_4483_);
lean_dec(v_a_4482_);
lean_dec_ref(v_a_4481_);
lean_dec(v_a_4480_);
lean_dec(v_a_4479_);
return v_res_4492_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(lean_object* v_proof_4496_, lean_object* v_generation_4497_, lean_object* v_p_4498_, uint8_t v_isNeg_4499_, lean_object* v_a_4500_, lean_object* v_a_4501_, lean_object* v_a_4502_, lean_object* v_a_4503_, lean_object* v_a_4504_, lean_object* v_a_4505_, lean_object* v_a_4506_, lean_object* v_a_4507_, lean_object* v_a_4508_, lean_object* v_a_4509_){
_start:
{
lean_object* v___y_4511_; uint8_t v___y_4512_; 
lean_inc_ref(v_p_4498_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_p_4498_, v_a_4507_);
v___y_4511_ = _res.v0;
v___y_4512_ = _res.v1;
}
if (v___y_4512_ == 0)
{
lean_object* v___x_4513_; uint8_t v___x_4514_; 
v___x_4513_ = l_Lean_Expr_cleanupAnnotations(v___y_4511_);
lean_dec(v___y_4511_);
v___x_4514_ = l_Lean_Expr_isApp(v___x_4513_);
if (v___x_4514_ == 0)
{
lean_dec_ref(v___x_4513_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4496_, v_generation_4497_, v_p_4498_, v_isNeg_4499_, v_a_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
}
else
{
lean_object* v___x_4517_; uint8_t v___x_4518_; 
v___x_4517_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4513_);
v___x_4518_ = l_Lean_Expr_isApp(v___x_4517_);
if (v___x_4518_ == 0)
{
lean_dec_ref(v___x_4517_);
lean_dec_ref(v___x_4513_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4496_, v_generation_4497_, v_p_4498_, v_isNeg_4499_, v_a_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
}
else
{
lean_object* v___x_4521_; uint8_t v___x_4522_; 
v___x_4521_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4517_);
v___x_4522_ = l_Lean_Expr_isApp(v___x_4521_);
if (v___x_4522_ == 0)
{
lean_dec_ref(v___x_4521_);
lean_dec_ref(v___x_4517_);
lean_dec_ref(v___x_4513_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4496_, v_generation_4497_, v_p_4498_, v_isNeg_4499_, v_a_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
}
else
{
lean_object* v_arg_4525_; lean_object* v_arg_4526_; lean_object* v___x_4527_; lean_object* v___x_4528_; uint8_t v___x_4529_; 
v_arg_4525_ = lean_ctor_get(v___x_4513_, 1);
lean_inc_ref(v_arg_4525_);
lean_dec_ref(v___x_4513_);
v_arg_4526_ = lean_ctor_get(v___x_4521_, 1);
lean_inc_ref(v_arg_4526_);
v___x_4527_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4521_);
lean_dec_ref(v___x_4521_);
v___x_4528_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1));
v___x_4529_ = l_Lean_Expr_isConstOf(v___x_4527_, v___x_4528_);
if (v___x_4529_ == 0)
{
uint8_t v___x_4530_; 
lean_dec_ref(v___x_4517_);
v___x_4530_ = l_Lean_Expr_isApp(v___x_4527_);
if (v___x_4530_ == 0)
{
lean_dec_ref(v___x_4527_);
lean_dec_ref(v_arg_4526_);
lean_dec_ref(v_arg_4525_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4496_, v_generation_4497_, v_p_4498_, v_isNeg_4499_, v_a_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
}
else
{
lean_object* v___x_4533_; lean_object* v___x_4534_; uint8_t v___x_4535_; 
v___x_4533_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4527_);
lean_dec_ref(v___x_4527_);
v___x_4534_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1));
v___x_4535_ = l_Lean_Expr_isConstOf(v___x_4533_, v___x_4534_);
lean_dec_ref(v___x_4533_);
if (v___x_4535_ == 0)
{
lean_dec_ref(v_arg_4526_);
lean_dec_ref(v_arg_4525_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4496_, v_generation_4497_, v_p_4498_, v_isNeg_4499_, v_a_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_4496_, v_generation_4497_, v_p_4498_, v_arg_4526_, v_arg_4525_, v_isNeg_4499_, v___x_4535_, v_a_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
}
}
}
else
{
uint8_t v___x_4540_; 
lean_dec_ref(v___x_4527_);
v___x_4540_ = l_Lean_Expr_isProp(v_arg_4526_);
lean_dec_ref(v_arg_4526_);
if (v___x_4540_ == 0)
{
lean_object* v_arg_4541_; 
v_arg_4541_ = lean_ctor_get(v___x_4517_, 1);
lean_inc_ref(v_arg_4541_);
lean_dec_ref(v___x_4517_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_4496_, v_generation_4497_, v_p_4498_, v_arg_4541_, v_arg_4525_, v_isNeg_4499_, v___x_4540_, v_a_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
}
else
{
lean_dec_ref(v_arg_4525_);
lean_dec_ref(v___x_4517_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4496_, v_generation_4497_, v_p_4498_, v_isNeg_4499_, v_a_4500_, v_a_4501_, v_a_4502_, v_a_4503_, v_a_4504_, v_a_4505_, v_a_4506_, v_a_4507_, v_a_4508_, v_a_4509_);
}
}
}
}
}
}
else
{
uint8_t v_tag_4546_; 
lean_dec_ref(v_p_4498_);
lean_dec(v_generation_4497_);
lean_dec_ref(v_proof_4496_);
v_tag_4546_ = 1;
struct lean_results_1 _res = {v___y_4511_, v_tag_4546_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___boxed(lean_object* v_proof_4547_, lean_object* v_generation_4548_, lean_object* v_p_4549_, lean_object* v_isNeg_4550_, lean_object* v_a_4551_, lean_object* v_a_4552_, lean_object* v_a_4553_, lean_object* v_a_4554_, lean_object* v_a_4555_, lean_object* v_a_4556_, lean_object* v_a_4557_, lean_object* v_a_4558_, lean_object* v_a_4559_, lean_object* v_a_4560_, lean_object* v_a_4561_){
_start:
{
uint8_t v_isNeg_boxed_4562_; lean_object* v_res_4563_; 
v_isNeg_boxed_4562_ = lean_unbox(v_isNeg_4550_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_4547_, v_generation_4548_, v_p_4549_, v_isNeg_boxed_4562_, v_a_4551_, v_a_4552_, v_a_4553_, v_a_4554_, v_a_4555_, v_a_4556_, v_a_4557_, v_a_4558_, v_a_4559_, v_a_4560_);
v_res_4563_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4563_, 0, _res.v0);
}
lean_dec(v_a_4560_);
lean_dec_ref(v_a_4559_);
lean_dec(v_a_4558_);
lean_dec_ref(v_a_4557_);
lean_dec(v_a_4556_);
lean_dec_ref(v_a_4555_);
lean_dec(v_a_4554_);
lean_dec_ref(v_a_4553_);
lean_dec(v_a_4552_);
lean_dec(v_a_4551_);
return v_res_4563_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4(void){
_start:
{
lean_object* v___x_4571_; lean_object* v___x_4572_; lean_object* v___x_4573_; 
v___x_4571_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3));
v___x_4572_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_4573_ = l_Lean_Name_append(v___x_4572_, v___x_4571_);
return v___x_4573_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(lean_object* v_fact_4574_, lean_object* v_proof_4575_, lean_object* v_generation_4576_, lean_object* v_a_4577_, lean_object* v_a_4578_, lean_object* v_a_4579_, lean_object* v_a_4580_, lean_object* v_a_4581_, lean_object* v_a_4582_, lean_object* v_a_4583_, lean_object* v_a_4584_, lean_object* v_a_4585_, lean_object* v_a_4586_){
_start:
{
lean_object* v___y_4589_; lean_object* v___y_4590_; lean_object* v___y_4591_; lean_object* v___y_4592_; lean_object* v___y_4593_; lean_object* v___y_4594_; lean_object* v___y_4595_; lean_object* v___y_4596_; lean_object* v___y_4597_; lean_object* v___y_4598_; lean_object* v___y_4603_; lean_object* v___y_4604_; lean_object* v___y_4605_; lean_object* v___y_4606_; lean_object* v___y_4607_; lean_object* v___y_4608_; lean_object* v___y_4609_; lean_object* v___y_4610_; lean_object* v___y_4611_; lean_object* v___y_4612_; lean_object* v___y_4621_; uint8_t v___y_4622_; lean_object* v_toCold_4623_; lean_object* v_options_4624_; uint8_t v_hasTrace_4625_; 
lean_inc_ref(v_fact_4574_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_4574_, v_a_4577_);
v___y_4621_ = _res.v0;
v___y_4622_ = _res.v1;
}
lean_dec(v___y_4621_);
v_toCold_4623_ = lean_ctor_get(v_a_4585_, 0);
v_options_4624_ = lean_ctor_get(v_toCold_4623_, 2);
v_hasTrace_4625_ = lean_ctor_get_uint8(v_options_4624_, sizeof(void*)*1);
if (v_hasTrace_4625_ == 0)
{
v___y_4603_ = v_a_4577_;
v___y_4604_ = v_a_4578_;
v___y_4605_ = v_a_4579_;
v___y_4606_ = v_a_4580_;
v___y_4607_ = v_a_4581_;
v___y_4608_ = v_a_4582_;
v___y_4609_ = v_a_4583_;
v___y_4610_ = v_a_4584_;
v___y_4611_ = v_a_4585_;
v___y_4612_ = v_a_4586_;
goto v___jp_4602_;
}
else
{
lean_object* v_inheritedTraceOptions_4626_; lean_object* v___x_4627_; lean_object* v___x_4628_; uint8_t v___x_4629_; 
v_inheritedTraceOptions_4626_ = lean_ctor_get(v_toCold_4623_, 11);
v___x_4627_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3));
v___x_4628_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4);
v___x_4629_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4626_, v_options_4624_, v___x_4628_);
if (v___x_4629_ == 0)
{
v___y_4603_ = v_a_4577_;
v___y_4604_ = v_a_4578_;
v___y_4605_ = v_a_4579_;
v___y_4606_ = v_a_4580_;
v___y_4607_ = v_a_4581_;
v___y_4608_ = v_a_4582_;
v___y_4609_ = v_a_4583_;
v___y_4610_ = v_a_4584_;
v___y_4611_ = v_a_4585_;
v___y_4612_ = v_a_4586_;
goto v___jp_4602_;
}
else
{
lean_object* v___y_4630_; uint8_t v___y_4631_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_4577_, v_a_4578_, v_a_4579_, v_a_4580_, v_a_4581_, v_a_4582_, v_a_4583_, v_a_4584_, v_a_4585_, v_a_4586_);
v___y_4630_ = _res.v0;
v___y_4631_ = _res.v1;
}
if (v___y_4631_ == 0)
{
lean_object* v___x_4632_; lean_object* v___y_4633_; uint8_t v___y_4634_; 
lean_dec(v___y_4630_);
lean_inc_ref(v_fact_4574_);
v___x_4632_ = l_Lean_MessageData_ofExpr(v_fact_4574_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_4627_, v___x_4632_, v_a_4583_, v_a_4584_, v_a_4585_, v_a_4586_);
v___y_4633_ = _res.v0;
v___y_4634_ = _res.v1;
}
if (v___y_4634_ == 0)
{
lean_dec(v___y_4633_);
v___y_4603_ = v_a_4577_;
v___y_4604_ = v_a_4578_;
v___y_4605_ = v_a_4579_;
v___y_4606_ = v_a_4580_;
v___y_4607_ = v_a_4581_;
v___y_4608_ = v_a_4582_;
v___y_4609_ = v_a_4583_;
v___y_4610_ = v_a_4584_;
v___y_4611_ = v_a_4585_;
v___y_4612_ = v_a_4586_;
goto v___jp_4602_;
}
else
{
lean_dec(v_generation_4576_);
lean_dec_ref(v_proof_4575_);
lean_dec_ref(v_fact_4574_);
struct lean_results_1 _res = {v___y_4633_, v___y_4634_};
return _res;
}
}
else
{
lean_dec(v_generation_4576_);
lean_dec_ref(v_proof_4575_);
lean_dec_ref(v_fact_4574_);
struct lean_results_1 _res = {v___y_4630_, v___y_4631_};
return _res;
}
}
}
v___jp_4588_:
{
uint8_t v___x_4599_; 
v___x_4599_ = 0;
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_4575_, v_generation_4576_, v_fact_4574_, v___x_4599_, v___y_4589_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_, v___y_4594_, v___y_4595_, v___y_4596_, v___y_4597_, v___y_4598_);
}
v___jp_4602_:
{
lean_object* v___x_4613_; uint8_t v___x_4614_; 
v___x_4613_ = l_Lean_Expr_cleanupAnnotations(v_fact_4574_);
v___x_4614_ = l_Lean_Expr_isApp(v___x_4613_);
if (v___x_4614_ == 0)
{
lean_dec_ref(v___x_4613_);
v___y_4589_ = v___y_4603_;
v___y_4590_ = v___y_4604_;
v___y_4591_ = v___y_4605_;
v___y_4592_ = v___y_4606_;
v___y_4593_ = v___y_4607_;
v___y_4594_ = v___y_4608_;
v___y_4595_ = v___y_4609_;
v___y_4596_ = v___y_4610_;
v___y_4597_ = v___y_4611_;
v___y_4598_ = v___y_4612_;
goto v___jp_4588_;
}
else
{
lean_object* v___x_4615_; lean_object* v___x_4616_; uint8_t v___x_4617_; 
v___x_4615_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4613_);
v___x_4616_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__1));
v___x_4617_ = l_Lean_Expr_isConstOf(v___x_4615_, v___x_4616_);
lean_dec_ref(v___x_4615_);
if (v___x_4617_ == 0)
{
lean_dec_ref(v___x_4613_);
v___y_4589_ = v___y_4603_;
v___y_4590_ = v___y_4604_;
v___y_4591_ = v___y_4605_;
v___y_4592_ = v___y_4606_;
v___y_4593_ = v___y_4607_;
v___y_4594_ = v___y_4608_;
v___y_4595_ = v___y_4609_;
v___y_4596_ = v___y_4610_;
v___y_4597_ = v___y_4611_;
v___y_4598_ = v___y_4612_;
goto v___jp_4588_;
}
else
{
lean_object* v_arg_4618_; 
lean_dec_ref(v_fact_4574_);
v_arg_4618_ = lean_ctor_get(v___x_4613_, 1);
lean_inc_ref(v_arg_4618_);
lean_dec_ref(v___x_4613_);
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_4575_, v_generation_4576_, v_arg_4618_, v___x_4617_, v___y_4603_, v___y_4604_, v___y_4605_, v___y_4606_, v___y_4607_, v___y_4608_, v___y_4609_, v___y_4610_, v___y_4611_, v___y_4612_);
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___boxed(lean_object* v_fact_4635_, lean_object* v_proof_4636_, lean_object* v_generation_4637_, lean_object* v_a_4638_, lean_object* v_a_4639_, lean_object* v_a_4640_, lean_object* v_a_4641_, lean_object* v_a_4642_, lean_object* v_a_4643_, lean_object* v_a_4644_, lean_object* v_a_4645_, lean_object* v_a_4646_, lean_object* v_a_4647_, lean_object* v_a_4648_){
_start:
{
lean_object* v_res_4649_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_fact_4635_, v_proof_4636_, v_generation_4637_, v_a_4638_, v_a_4639_, v_a_4640_, v_a_4641_, v_a_4642_, v_a_4643_, v_a_4644_, v_a_4645_, v_a_4646_, v_a_4647_);
v_res_4649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4649_, 0, _res.v0);
}
lean_dec(v_a_4647_);
lean_dec_ref(v_a_4646_);
lean_dec(v_a_4645_);
lean_dec_ref(v_a_4644_);
lean_dec(v_a_4643_);
lean_dec_ref(v_a_4642_);
lean_dec(v_a_4641_);
lean_dec_ref(v_a_4640_);
lean_dec(v_a_4639_);
lean_dec(v_a_4638_);
return v_res_4649_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(lean_object* v___y_4653_, lean_object* v___y_4654_, lean_object* v___y_4655_, lean_object* v___y_4656_, lean_object* v___y_4657_, lean_object* v___y_4658_, lean_object* v___y_4659_, lean_object* v___y_4660_, lean_object* v___y_4661_, lean_object* v___y_4662_){
_start:
{
lean_object* v___y_4664_; uint8_t v___y_4665_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_4653_);
v___y_4664_ = _res.v0;
v___y_4665_ = _res.v1;
}
if (v___y_4665_ == 0)
{
uint8_t v___x_4666_; 
v___x_4666_ = lean_unbox(v___y_4664_);
if (v___x_4666_ == 0)
{
lean_object* v___x_4667_; lean_object* v___y_4668_; uint8_t v___y_4669_; 
v___x_4667_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0));
{
struct lean_results_1 _res = l_Lean_Core_checkSystem(v___x_4667_, v___y_4661_, v___y_4662_);
v___y_4668_ = _res.v0;
v___y_4669_ = _res.v1;
}
if (v___y_4669_ == 0)
{
lean_object* v___y_4670_; uint8_t v___y_4671_; 
lean_dec(v___y_4668_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v___y_4653_);
v___y_4670_ = _res.v0;
v___y_4671_ = _res.v1;
}
if (v___y_4671_ == 0)
{
if (lean_obj_tag(v___y_4670_) == 1)
{
lean_object* v_val_4672_; 
v_val_4672_ = lean_ctor_get(v___y_4670_, 0);
lean_inc(v_val_4672_);
lean_dec_ref_known(v___y_4670_, 1);
switch(lean_obj_tag(v_val_4672_))
{
case 0:
{
lean_object* v_lhs_4673_; lean_object* v_rhs_4674_; lean_object* v_proof_4675_; uint8_t v_isHEq_4676_; lean_object* v___y_4677_; uint8_t v___y_4678_; 
lean_dec(v___y_4664_);
v_lhs_4673_ = lean_ctor_get(v_val_4672_, 0);
lean_inc_ref(v_lhs_4673_);
v_rhs_4674_ = lean_ctor_get(v_val_4672_, 1);
lean_inc_ref(v_rhs_4674_);
v_proof_4675_ = lean_ctor_get(v_val_4672_, 2);
lean_inc_ref(v_proof_4675_);
v_isHEq_4676_ = lean_ctor_get_uint8(v_val_4672_, sizeof(void*)*3);
lean_dec_ref_known(v_val_4672_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_4673_, v_rhs_4674_, v_proof_4675_, v_isHEq_4676_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
v___y_4677_ = _res.v0;
v___y_4678_ = _res.v1;
}
if (v___y_4678_ == 0)
{
lean_dec(v___y_4677_);
goto _start;
}
else
{
uint8_t v_tag_4681_; 
v_tag_4681_ = 1;
struct lean_results_1 _res = {v___y_4677_, v_tag_4681_};
return _res;
}
}
case 1:
{
lean_object* v_prop_4682_; lean_object* v_proof_4683_; lean_object* v_generation_4684_; lean_object* v___y_4685_; uint8_t v___y_4686_; 
lean_dec(v___y_4664_);
v_prop_4682_ = lean_ctor_get(v_val_4672_, 0);
lean_inc_ref(v_prop_4682_);
v_proof_4683_ = lean_ctor_get(v_val_4672_, 1);
lean_inc_ref(v_proof_4683_);
v_generation_4684_ = lean_ctor_get(v_val_4672_, 2);
lean_inc(v_generation_4684_);
lean_dec_ref_known(v_val_4672_, 3);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_prop_4682_, v_proof_4683_, v_generation_4684_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
v___y_4685_ = _res.v0;
v___y_4686_ = _res.v1;
}
if (v___y_4686_ == 0)
{
lean_dec(v___y_4685_);
goto _start;
}
else
{
uint8_t v_tag_4689_; 
v_tag_4689_ = 1;
struct lean_results_1 _res = {v___y_4685_, v_tag_4689_};
return _res;
}
}
case 2:
{
lean_object* v_e_4690_; lean_object* v___y_4691_; uint8_t v___y_4692_; 
lean_dec(v___y_4664_);
v_e_4690_ = lean_ctor_get(v_val_4672_, 0);
lean_inc_ref(v_e_4690_);
lean_dec_ref_known(v_val_4672_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateUp(v_e_4690_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
v___y_4691_ = _res.v0;
v___y_4692_ = _res.v1;
}
if (v___y_4692_ == 0)
{
lean_dec(v___y_4691_);
goto _start;
}
else
{
uint8_t v_tag_4695_; 
v_tag_4695_ = 1;
struct lean_results_1 _res = {v___y_4691_, v_tag_4695_};
return _res;
}
}
case 3:
{
lean_object* v_lhs_4696_; lean_object* v_rhs_4697_; lean_object* v_proof_4698_; lean_object* v_generation_4699_; lean_object* v___x_4700_; lean_object* v___x_4701_; 
v_lhs_4696_ = lean_ctor_get(v_val_4672_, 0);
lean_inc_ref(v_lhs_4696_);
v_rhs_4697_ = lean_ctor_get(v_val_4672_, 1);
lean_inc_ref_n(v_rhs_4697_, 2);
v_proof_4698_ = lean_ctor_get(v_val_4672_, 2);
lean_inc_ref(v_proof_4698_);
v_generation_4699_ = lean_ctor_get(v_val_4672_, 3);
lean_inc(v_generation_4699_);
lean_dec_ref_known(v_val_4672_, 4);
v___x_4700_ = lean_box(0);
v___x_4701_ = lean_grind_internalize(v_rhs_4697_, v_generation_4699_, v___x_4700_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
if (lean_ptr_tag(v___x_4701_) == 0)
{
uint8_t v___x_4702_; lean_object* v___y_4703_; uint8_t v___y_4704_; 
lean_dec_ref_known(v___x_4701_, 1);
v___x_4702_ = lean_unbox(v___y_4664_);
lean_dec(v___y_4664_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_4696_, v_rhs_4697_, v_proof_4698_, v___x_4702_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
v___y_4703_ = _res.v0;
v___y_4704_ = _res.v1;
}
if (v___y_4704_ == 0)
{
lean_dec(v___y_4703_);
goto _start;
}
else
{
uint8_t v_tag_4707_; 
v_tag_4707_ = 1;
struct lean_results_1 _res = {v___y_4703_, v_tag_4707_};
return _res;
}
}
else
{
lean_object* v_a_4708_; uint8_t v_tag_4709_; 
lean_dec_ref(v_proof_4698_);
lean_dec_ref(v_rhs_4697_);
lean_dec_ref(v_lhs_4696_);
lean_dec(v___y_4664_);
v_a_4708_ = lean_ctor_get(v___x_4701_, 0);
lean_inc(v_a_4708_);
lean_dec_ref_known(v___x_4701_, 1);
v_tag_4709_ = 1;
struct lean_results_1 _res = {v_a_4708_, v_tag_4709_};
return _res;
}
}
case 4:
{
lean_object* v_solverId_4710_; lean_object* v_lhs_4711_; lean_object* v_rhs_4712_; lean_object* v___y_4713_; uint8_t v___y_4714_; 
lean_dec(v___y_4664_);
v_solverId_4710_ = lean_ctor_get(v_val_4672_, 0);
lean_inc(v_solverId_4710_);
v_lhs_4711_ = lean_ctor_get(v_val_4672_, 1);
lean_inc_ref(v_lhs_4711_);
v_rhs_4712_ = lean_ctor_get(v_val_4672_, 2);
lean_inc_ref(v_rhs_4712_);
lean_dec_ref_known(v_val_4672_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_newEq(v_solverId_4710_, v_lhs_4711_, v_rhs_4712_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
v___y_4713_ = _res.v0;
v___y_4714_ = _res.v1;
}
lean_dec(v_solverId_4710_);
if (v___y_4714_ == 0)
{
lean_dec(v___y_4713_);
goto _start;
}
else
{
uint8_t v_tag_4717_; 
v_tag_4717_ = 1;
struct lean_results_1 _res = {v___y_4713_, v_tag_4717_};
return _res;
}
}
case 5:
{
lean_object* v_solverId_4718_; lean_object* v_lhs_4719_; lean_object* v_rhs_4720_; lean_object* v___y_4721_; uint8_t v___y_4722_; 
lean_dec(v___y_4664_);
v_solverId_4718_ = lean_ctor_get(v_val_4672_, 0);
lean_inc(v_solverId_4718_);
v_lhs_4719_ = lean_ctor_get(v_val_4672_, 1);
lean_inc_ref(v_lhs_4719_);
v_rhs_4720_ = lean_ctor_get(v_val_4672_, 2);
lean_inc_ref(v_rhs_4720_);
lean_dec_ref_known(v_val_4672_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_newDiseq(v_solverId_4718_, v_lhs_4719_, v_rhs_4720_, v___y_4653_, v___y_4654_, v___y_4655_, v___y_4656_, v___y_4657_, v___y_4658_, v___y_4659_, v___y_4660_, v___y_4661_, v___y_4662_);
v___y_4721_ = _res.v0;
v___y_4722_ = _res.v1;
}
lean_dec(v_solverId_4718_);
if (v___y_4722_ == 0)
{
lean_dec(v___y_4721_);
goto _start;
}
else
{
uint8_t v_tag_4725_; 
v_tag_4725_ = 1;
struct lean_results_1 _res = {v___y_4721_, v_tag_4725_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_4726_; uint8_t v_tag_4727_; 
lean_dec(v___y_4670_);
lean_dec(v___y_4664_);
v___x_4726_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0));
v_tag_4727_ = 0;
struct lean_results_1 _res = {v___x_4726_, v_tag_4727_};
return _res;
}
}
else
{
uint8_t v_tag_4728_; 
lean_dec(v___y_4664_);
v_tag_4728_ = 1;
struct lean_results_1 _res = {v___y_4670_, v_tag_4728_};
return _res;
}
}
else
{
uint8_t v_tag_4729_; 
lean_dec(v___y_4664_);
v_tag_4729_ = 1;
struct lean_results_1 _res = {v___y_4668_, v_tag_4729_};
return _res;
}
}
else
{
lean_object* v___y_4730_; uint8_t v___y_4731_; 
lean_dec(v___y_4664_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v___y_4653_);
v___y_4730_ = _res.v0;
v___y_4731_ = _res.v1;
}
if (v___y_4731_ == 0)
{
lean_object* v___x_4732_; uint8_t v_tag_4733_; 
lean_dec(v___y_4730_);
v___x_4732_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0));
v_tag_4733_ = 0;
struct lean_results_1 _res = {v___x_4732_, v_tag_4733_};
return _res;
}
else
{
uint8_t v_tag_4734_; 
v_tag_4734_ = 1;
struct lean_results_1 _res = {v___y_4730_, v_tag_4734_};
return _res;
}
}
}
else
{
uint8_t v_tag_4735_; 
v_tag_4735_ = 1;
struct lean_results_1 _res = {v___y_4664_, v_tag_4735_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___boxed(lean_object* v___y_4736_, lean_object* v___y_4737_, lean_object* v___y_4738_, lean_object* v___y_4739_, lean_object* v___y_4740_, lean_object* v___y_4741_, lean_object* v___y_4742_, lean_object* v___y_4743_, lean_object* v___y_4744_, lean_object* v___y_4745_, lean_object* v___y_4746_){
_start:
{
lean_object* v_res_4747_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v___y_4736_, v___y_4737_, v___y_4738_, v___y_4739_, v___y_4740_, v___y_4741_, v___y_4742_, v___y_4743_, v___y_4744_, v___y_4745_);
v_res_4747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4747_, 0, _res.v0);
}
lean_dec(v___y_4745_);
lean_dec_ref(v___y_4744_);
lean_dec(v___y_4743_);
lean_dec_ref(v___y_4742_);
lean_dec(v___y_4741_);
lean_dec_ref(v___y_4740_);
lean_dec(v___y_4739_);
lean_dec_ref(v___y_4738_);
lean_dec(v___y_4737_);
lean_dec(v___y_4736_);
return v_res_4747_;
}
}
LEAN_EXPORT lean_object* lean_grind_process_to_do(lean_object* v_a_4748_, lean_object* v_a_4749_, lean_object* v_a_4750_, lean_object* v_a_4751_, lean_object* v_a_4752_, lean_object* v_a_4753_, lean_object* v_a_4754_, lean_object* v_a_4755_, lean_object* v_a_4756_, lean_object* v_a_4757_){
_start:
{
lean_object* v___x_4759_; lean_object* v___y_4760_; uint8_t v___y_4761_; 
v___x_4759_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v_a_4748_, v_a_4749_, v_a_4750_, v_a_4751_, v_a_4752_, v_a_4753_, v_a_4754_, v_a_4755_, v_a_4756_, v_a_4757_);
v___y_4760_ = _res.v0;
v___y_4761_ = _res.v1;
}
if (v___y_4761_ == 0)
{
lean_object* v_fst_4762_; 
v_fst_4762_ = lean_ctor_get(v___y_4760_, 0);
lean_inc(v_fst_4762_);
lean_dec(v___y_4760_);
if (!lean_is_scalar(v_fst_4762_))
{
lean_object* v_val_4764_; lean_object* v___x_4766_; uint8_t v_isShared_4767_; uint8_t v_isSharedCheck_4771_; 
v_val_4764_ = lean_ctor_get(v_fst_4762_, 0);
v_isSharedCheck_4771_ = !lean_is_exclusive(v_fst_4762_);
if (v_isSharedCheck_4771_ == 0)
{
v___x_4766_ = v_fst_4762_;
v_isShared_4767_ = v_isSharedCheck_4771_;
goto v_resetjp_4765_;
}
else
{
lean_inc(v_val_4764_);
lean_dec(v_fst_4762_);
v___x_4766_ = lean_box(0);
v_isShared_4767_ = v_isSharedCheck_4771_;
goto v_resetjp_4765_;
}
v_resetjp_4765_:
{
lean_object* v___x_4769_; 
if (v_isShared_4767_ == 0)
{
lean_ctor_set_tag(v___x_4766_, 0);
v___x_4769_ = v___x_4766_;
goto v_reusejp_4768_;
}
else
{
lean_object* v_reuseFailAlloc_4770_; 
v_reuseFailAlloc_4770_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4770_, 0, v_val_4764_);
v___x_4769_ = v_reuseFailAlloc_4770_;
goto v_reusejp_4768_;
}
v_reusejp_4768_:
{
return v___x_4769_;
}
}
}
else
{
lean_object* v___x_4763_; 
v___x_4763_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4763_, 0, v___x_4759_);
return v___x_4763_;
}
}
else
{
lean_object* v___x_4772_; 
v___x_4772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4772_, 0, v___y_4760_);
return v___x_4772_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl___boxed(lean_object* v_a_4773_, lean_object* v_a_4774_, lean_object* v_a_4775_, lean_object* v_a_4776_, lean_object* v_a_4777_, lean_object* v_a_4778_, lean_object* v_a_4779_, lean_object* v_a_4780_, lean_object* v_a_4781_, lean_object* v_a_4782_, lean_object* v_a_4783_){
_start:
{
lean_object* v_res_4784_; 
v_res_4784_ = lean_grind_process_to_do(v_a_4773_, v_a_4774_, v_a_4775_, v_a_4776_, v_a_4777_, v_a_4778_, v_a_4779_, v_a_4780_, v_a_4781_, v_a_4782_);
lean_dec(v_a_4782_);
lean_dec_ref(v_a_4781_);
lean_dec(v_a_4780_);
lean_dec_ref(v_a_4779_);
lean_dec(v_a_4778_);
lean_dec_ref(v_a_4777_);
lean_dec(v_a_4776_);
lean_dec_ref(v_a_4775_);
lean_dec(v_a_4774_);
lean_dec(v_a_4773_);
return v_res_4784_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0(lean_object* v_inst_4785_, lean_object* v_a_4786_, lean_object* v___y_4787_, lean_object* v___y_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_, lean_object* v___y_4792_, lean_object* v___y_4793_, lean_object* v___y_4794_, lean_object* v___y_4795_, lean_object* v___y_4796_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v___y_4787_, v___y_4788_, v___y_4789_, v___y_4790_, v___y_4791_, v___y_4792_, v___y_4793_, v___y_4794_, v___y_4795_, v___y_4796_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___boxed(lean_object* v_inst_4800_, lean_object* v_a_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_, lean_object* v___y_4804_, lean_object* v___y_4805_, lean_object* v___y_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_){
_start:
{
lean_object* v_res_4813_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0(v_inst_4800_, v_a_4801_, v___y_4802_, v___y_4803_, v___y_4804_, v___y_4805_, v___y_4806_, v___y_4807_, v___y_4808_, v___y_4809_, v___y_4810_, v___y_4811_);
v_res_4813_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4813_, 0, _res.v0);
}
lean_dec(v___y_4811_);
lean_dec_ref(v___y_4810_);
lean_dec(v___y_4809_);
lean_dec_ref(v___y_4808_);
lean_dec(v___y_4807_);
lean_dec_ref(v___y_4806_);
lean_dec(v___y_4805_);
lean_dec_ref(v___y_4804_);
lean_dec(v___y_4803_);
lean_dec(v___y_4802_);
lean_dec_ref(v_a_4801_);
return v_res_4813_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_add(lean_object* v_fact_4814_, lean_object* v_proof_4815_, lean_object* v_generation_4816_, lean_object* v_a_4817_, lean_object* v_a_4818_, lean_object* v_a_4819_, lean_object* v_a_4820_, lean_object* v_a_4821_, lean_object* v_a_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_, lean_object* v_a_4825_, lean_object* v_a_4826_){
_start:
{
uint8_t v___x_4828_; 
v___x_4828_ = l_Lean_Expr_isTrue(v_fact_4814_);
if (v___x_4828_ == 0)
{
lean_object* v___y_4829_; uint8_t v___y_4830_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_4817_);
v___y_4829_ = _res.v0;
v___y_4830_ = _res.v1;
}
if (v___y_4830_ == 0)
{
uint8_t v___x_4831_; 
v___x_4831_ = lean_unbox(v___y_4829_);
lean_dec(v___y_4829_);
if (v___x_4831_ == 0)
{
lean_object* v___x_4832_; 
v___x_4832_ = lean_grind_process_to_do(v_a_4817_, v_a_4818_, v_a_4819_, v_a_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_);
if (lean_ptr_tag(v___x_4832_) == 0)
{
lean_object* v___y_4833_; uint8_t v___y_4834_; 
lean_dec_ref_known(v___x_4832_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_4817_);
v___y_4833_ = _res.v0;
v___y_4834_ = _res.v1;
}
if (v___y_4834_ == 0)
{
uint8_t v___x_4835_; 
v___x_4835_ = lean_unbox(v___y_4833_);
lean_dec(v___y_4833_);
if (v___x_4835_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_fact_4814_, v_proof_4815_, v_generation_4816_, v_a_4817_, v_a_4818_, v_a_4819_, v_a_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_);
}
else
{
lean_object* v___x_4838_; uint8_t v_tag_4839_; 
lean_dec(v_generation_4816_);
lean_dec_ref(v_proof_4815_);
lean_dec_ref(v_fact_4814_);
v___x_4838_ = lean_box(0);
v_tag_4839_ = 0;
struct lean_results_1 _res = {v___x_4838_, v_tag_4839_};
return _res;
}
}
else
{
uint8_t v_tag_4840_; 
lean_dec(v_generation_4816_);
lean_dec_ref(v_proof_4815_);
lean_dec_ref(v_fact_4814_);
v_tag_4840_ = 1;
struct lean_results_1 _res = {v___y_4833_, v_tag_4840_};
return _res;
}
}
else
{
lean_dec(v_generation_4816_);
lean_dec_ref(v_proof_4815_);
lean_dec_ref(v_fact_4814_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4832_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4832_);
lean_dec_ref(v___x_4832_);
return _res;
}
}
else
{
lean_object* v___x_4841_; uint8_t v_tag_4842_; 
lean_dec(v_generation_4816_);
lean_dec_ref(v_proof_4815_);
lean_dec_ref(v_fact_4814_);
v___x_4841_ = lean_box(0);
v_tag_4842_ = 0;
struct lean_results_1 _res = {v___x_4841_, v_tag_4842_};
return _res;
}
}
else
{
uint8_t v_tag_4843_; 
lean_dec(v_generation_4816_);
lean_dec_ref(v_proof_4815_);
lean_dec_ref(v_fact_4814_);
v_tag_4843_ = 1;
struct lean_results_1 _res = {v___y_4829_, v_tag_4843_};
return _res;
}
}
else
{
lean_object* v___x_4844_; uint8_t v_tag_4845_; 
lean_dec(v_generation_4816_);
lean_dec_ref(v_proof_4815_);
lean_dec_ref(v_fact_4814_);
v___x_4844_ = lean_box(0);
v_tag_4845_ = 0;
struct lean_results_1 _res = {v___x_4844_, v_tag_4845_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_add___boxed(lean_object* v_fact_4846_, lean_object* v_proof_4847_, lean_object* v_generation_4848_, lean_object* v_a_4849_, lean_object* v_a_4850_, lean_object* v_a_4851_, lean_object* v_a_4852_, lean_object* v_a_4853_, lean_object* v_a_4854_, lean_object* v_a_4855_, lean_object* v_a_4856_, lean_object* v_a_4857_, lean_object* v_a_4858_, lean_object* v_a_4859_){
_start:
{
lean_object* v_res_4860_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_add(v_fact_4846_, v_proof_4847_, v_generation_4848_, v_a_4849_, v_a_4850_, v_a_4851_, v_a_4852_, v_a_4853_, v_a_4854_, v_a_4855_, v_a_4856_, v_a_4857_, v_a_4858_);
v_res_4860_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4860_, 0, _res.v0);
}
lean_dec(v_a_4858_);
lean_dec_ref(v_a_4857_);
lean_dec(v_a_4856_);
lean_dec_ref(v_a_4855_);
lean_dec(v_a_4854_);
lean_dec_ref(v_a_4853_);
lean_dec(v_a_4852_);
lean_dec_ref(v_a_4851_);
lean_dec(v_a_4850_);
lean_dec(v_a_4849_);
return v_res_4860_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_addHypothesis(lean_object* v_fvarId_4861_, lean_object* v_generation_4862_, lean_object* v_a_4863_, lean_object* v_a_4864_, lean_object* v_a_4865_, lean_object* v_a_4866_, lean_object* v_a_4867_, lean_object* v_a_4868_, lean_object* v_a_4869_, lean_object* v_a_4870_, lean_object* v_a_4871_, lean_object* v_a_4872_){
_start:
{
lean_object* v___y_4874_; uint8_t v___y_4875_; 
lean_inc(v_fvarId_4861_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_4861_, v_a_4869_, v_a_4871_, v_a_4872_);
v___y_4874_ = _res.v0;
v___y_4875_ = _res.v1;
}
if (v___y_4875_ == 0)
{
lean_object* v___x_4876_; 
v___x_4876_ = l_Lean_mkFVar(v_fvarId_4861_);
return l_Lean_Meta_Grind_add(v___y_4874_, v___x_4876_, v_generation_4862_, v_a_4863_, v_a_4864_, v_a_4865_, v_a_4866_, v_a_4867_, v_a_4868_, v_a_4869_, v_a_4870_, v_a_4871_, v_a_4872_);
}
else
{
uint8_t v_tag_4879_; 
lean_dec(v_generation_4862_);
lean_dec(v_fvarId_4861_);
v_tag_4879_ = 1;
struct lean_results_1 _res = {v___y_4874_, v_tag_4879_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addHypothesis___boxed(lean_object* v_fvarId_4880_, lean_object* v_generation_4881_, lean_object* v_a_4882_, lean_object* v_a_4883_, lean_object* v_a_4884_, lean_object* v_a_4885_, lean_object* v_a_4886_, lean_object* v_a_4887_, lean_object* v_a_4888_, lean_object* v_a_4889_, lean_object* v_a_4890_, lean_object* v_a_4891_, lean_object* v_a_4892_){
_start:
{
lean_object* v_res_4893_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addHypothesis(v_fvarId_4880_, v_generation_4881_, v_a_4882_, v_a_4883_, v_a_4884_, v_a_4885_, v_a_4886_, v_a_4887_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_);
v_res_4893_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4893_, 0, _res.v0);
}
lean_dec(v_a_4891_);
lean_dec_ref(v_a_4890_);
lean_dec(v_a_4889_);
lean_dec_ref(v_a_4888_);
lean_dec(v_a_4887_);
lean_dec_ref(v_a_4886_);
lean_dec(v_a_4885_);
lean_dec_ref(v_a_4884_);
lean_dec(v_a_4883_);
lean_dec(v_a_4882_);
return v_res_4893_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Inv(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PP(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Ctor(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Beta(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Internalize(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Core(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Inv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Ctor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Beta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Core(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Types(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Inv(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PP(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Ctor(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Beta(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Internalize(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Core(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Types(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Inv(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PP(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Ctor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Beta(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Core(builtin);
}
#ifdef __cplusplus
}
#endif
