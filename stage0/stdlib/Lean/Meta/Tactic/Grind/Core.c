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
lean_object* l_Lean_Meta_Grind_getParents___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_ParentSet_elems(lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getENode(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_setENode___redArg(lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_propagateDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Meta_Grind_checkInvariants(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_ppState(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
extern lean_object* l_Lean_eagerReflBoolFalse;
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_propagateCtor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_getTrueExpr___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_propagateUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_synthInstance_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppB(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_preprocessLight___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkCongrFun(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_pushNewFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_Meta_Grind_PendingSolverPropagations_propagate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
uint8_t l_Lean_PersistentHashMap_Node_isEmpty___redArg(lean_object*);
uint64_t lean_usize_to_uint64(size_t);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_isUnaryNode___redArg(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Array_eraseIdx___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_DelayedTheoremInstance_check(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* l_Lean_Meta_Grind_Goal_getRoot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* lean_grind_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Array_reverse___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_propagateBetaEqs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Lean_MessageData_ofList(lean_object*);
lean_object* lean_array_to_list(lean_object*);
lean_object* l_Lean_Meta_Grind_Solvers_mergeTerms___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_resetParentsOf___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_copyParentsTo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_addCongrTable(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
uint8_t l_Lean_Expr_isArrow(lean_object*);
uint8_t l_Lean_Meta_Grind_isMatchCond(lean_object*);
lean_object* l_Lean_Meta_Grind_isCongrRoot___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getEqc(lean_object*, lean_object*, uint8_t);
uint64_t l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(lean_object*, lean_object*);
uint8_t l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Sym_isFalseExpr___redArg(lean_object*, lean_object*);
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
lean_object* l_Lean_Meta_Grind_ppENodeRef___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getFnRoots(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getEqcLambdas(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_markAsInconsistent___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
lean_object* l_Lean_Meta_mkEqTrue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_process_to_do(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Solvers_internalize(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isProp(lean_object*);
lean_object* l_Lean_Meta_Grind_Solvers_newEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Solvers_newDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0(lean_object*, lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "reinsert: "};
static const lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "parent: "};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "fn: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = ", parents: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_propagateBeta___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "fns: "};
static const lean_object* l_Lean_Meta_Grind_propagateBeta___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateBeta___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBeta___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBeta___closed__1;
static const lean_string_object l_Lean_Meta_Grind_propagateBeta___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = ", lams: "};
static const lean_object* l_Lean_Meta_Grind_propagateBeta___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateBeta___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateBeta___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateBeta___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBeta(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBeta___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___boxed(lean_object**);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNewEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNewEq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lean_grind_process_to_do(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_add(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_add___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addHypothesis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addHypothesis___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(lean_object* v_e_1_, uint8_t v_flippedNew_2_, lean_object* v_targetNew_x3f_3_, lean_object* v_proofNew_x3f_4_, lean_object* v_a_5_, lean_object* v_a_6_, lean_object* v_a_7_, lean_object* v_a_8_, lean_object* v_a_9_){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; 
v___x_11_ = lean_st_ref_get(v_a_5_);
lean_inc_ref(v_e_1_);
v___x_12_ = l_Lean_Meta_Grind_Goal_getENode(v___x_11_, v_e_1_, v_a_6_, v_a_7_, v_a_8_, v_a_9_);
lean_dec(v___x_11_);
if (lean_ptr_tag(v___x_12_) == 0)
{
lean_object* v_a_13_; lean_object* v_self_14_; lean_object* v_next_15_; lean_object* v_root_16_; lean_object* v_congr_17_; lean_object* v_target_x3f_18_; lean_object* v_proof_x3f_19_; uint8_t v_flipped_20_; lean_object* v_size_21_; uint8_t v_interpreted_22_; uint8_t v_ctor_23_; uint8_t v_hasLambdas_24_; uint8_t v_heqProofs_25_; lean_object* v_idx_26_; lean_object* v_generation_27_; lean_object* v_mt_28_; lean_object* v_sTerms_29_; uint8_t v_funCC_30_; lean_object* v_ematchDiagSource_31_; lean_object* v___x_33_; uint8_t v_isShared_34_; uint8_t v_isSharedCheck_54_; 
v_a_13_ = lean_ctor_get(v___x_12_, 0);
lean_inc(v_a_13_);
lean_dec_ref_known(v___x_12_, 1);
v_self_14_ = lean_ctor_get(v_a_13_, 0);
v_next_15_ = lean_ctor_get(v_a_13_, 1);
v_root_16_ = lean_ctor_get(v_a_13_, 2);
v_congr_17_ = lean_ctor_get(v_a_13_, 3);
v_target_x3f_18_ = lean_ctor_get(v_a_13_, 4);
v_proof_x3f_19_ = lean_ctor_get(v_a_13_, 5);
v_flipped_20_ = lean_ctor_get_uint8(v_a_13_, sizeof(void*)*12);
v_size_21_ = lean_ctor_get(v_a_13_, 6);
v_interpreted_22_ = lean_ctor_get_uint8(v_a_13_, sizeof(void*)*12 + 1);
v_ctor_23_ = lean_ctor_get_uint8(v_a_13_, sizeof(void*)*12 + 2);
v_hasLambdas_24_ = lean_ctor_get_uint8(v_a_13_, sizeof(void*)*12 + 3);
v_heqProofs_25_ = lean_ctor_get_uint8(v_a_13_, sizeof(void*)*12 + 4);
v_idx_26_ = lean_ctor_get(v_a_13_, 7);
v_generation_27_ = lean_ctor_get(v_a_13_, 8);
v_mt_28_ = lean_ctor_get(v_a_13_, 9);
v_sTerms_29_ = lean_ctor_get(v_a_13_, 10);
v_funCC_30_ = lean_ctor_get_uint8(v_a_13_, sizeof(void*)*12 + 5);
v_ematchDiagSource_31_ = lean_ctor_get(v_a_13_, 11);
v_isSharedCheck_54_ = !lean_is_exclusive(v_a_13_);
if (v_isSharedCheck_54_ == 0)
{
v___x_33_ = v_a_13_;
v_isShared_34_ = v_isSharedCheck_54_;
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
lean_dec(v_a_13_);
v___x_33_ = lean_box(0);
v_isShared_34_ = v_isSharedCheck_54_;
goto v_resetjp_32_;
}
v_resetjp_32_:
{
lean_object* v___y_36_; 
if (lean_obj_tag(v_target_x3f_18_) == 1)
{
lean_object* v_val_41_; lean_object* v___x_43_; uint8_t v_isShared_44_; uint8_t v_isSharedCheck_53_; 
v_val_41_ = lean_ctor_get(v_target_x3f_18_, 0);
v_isSharedCheck_53_ = !lean_is_exclusive(v_target_x3f_18_);
if (v_isSharedCheck_53_ == 0)
{
v___x_43_ = v_target_x3f_18_;
v_isShared_44_ = v_isSharedCheck_53_;
goto v_resetjp_42_;
}
else
{
lean_inc(v_val_41_);
lean_dec(v_target_x3f_18_);
v___x_43_ = lean_box(0);
v_isShared_44_ = v_isSharedCheck_53_;
goto v_resetjp_42_;
}
v_resetjp_42_:
{
uint8_t v___y_46_; 
if (v_flipped_20_ == 0)
{
uint8_t v___x_51_; 
v___x_51_ = 1;
v___y_46_ = v___x_51_;
goto v___jp_45_;
}
else
{
uint8_t v___x_52_; 
v___x_52_ = 0;
v___y_46_ = v___x_52_;
goto v___jp_45_;
}
v___jp_45_:
{
lean_object* v___x_48_; 
lean_inc_ref(v_e_1_);
if (v_isShared_44_ == 0)
{
lean_ctor_set(v___x_43_, 0, v_e_1_);
v___x_48_ = v___x_43_;
goto v_reusejp_47_;
}
else
{
lean_object* v_reuseFailAlloc_50_; 
v_reuseFailAlloc_50_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_50_, 0, v_e_1_);
v___x_48_ = v_reuseFailAlloc_50_;
goto v_reusejp_47_;
}
v_reusejp_47_:
{
lean_object* v___x_49_; 
v___x_49_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(v_val_41_, v___y_46_, v___x_48_, v_proof_x3f_19_, v_a_5_, v_a_6_, v_a_7_, v_a_8_, v_a_9_);
if (lean_ptr_tag(v___x_49_) == 0)
{
lean_dec_ref_known(v___x_49_, 1);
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
return v___x_49_;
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
lean_object* v_reuseFailAlloc_40_; 
v_reuseFailAlloc_40_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_40_, 0, v_self_14_);
lean_ctor_set(v_reuseFailAlloc_40_, 1, v_next_15_);
lean_ctor_set(v_reuseFailAlloc_40_, 2, v_root_16_);
lean_ctor_set(v_reuseFailAlloc_40_, 3, v_congr_17_);
lean_ctor_set(v_reuseFailAlloc_40_, 4, v_targetNew_x3f_3_);
lean_ctor_set(v_reuseFailAlloc_40_, 5, v_proofNew_x3f_4_);
lean_ctor_set(v_reuseFailAlloc_40_, 6, v_size_21_);
lean_ctor_set(v_reuseFailAlloc_40_, 7, v_idx_26_);
lean_ctor_set(v_reuseFailAlloc_40_, 8, v_generation_27_);
lean_ctor_set(v_reuseFailAlloc_40_, 9, v_mt_28_);
lean_ctor_set(v_reuseFailAlloc_40_, 10, v_sTerms_29_);
lean_ctor_set(v_reuseFailAlloc_40_, 11, v_ematchDiagSource_31_);
lean_ctor_set_uint8(v_reuseFailAlloc_40_, sizeof(void*)*12 + 1, v_interpreted_22_);
lean_ctor_set_uint8(v_reuseFailAlloc_40_, sizeof(void*)*12 + 2, v_ctor_23_);
lean_ctor_set_uint8(v_reuseFailAlloc_40_, sizeof(void*)*12 + 3, v_hasLambdas_24_);
lean_ctor_set_uint8(v_reuseFailAlloc_40_, sizeof(void*)*12 + 4, v_heqProofs_25_);
lean_ctor_set_uint8(v_reuseFailAlloc_40_, sizeof(void*)*12 + 5, v_funCC_30_);
v___x_38_ = v_reuseFailAlloc_40_;
goto v_reusejp_37_;
}
v_reusejp_37_:
{
lean_object* v___x_39_; 
lean_ctor_set_uint8(v___x_38_, sizeof(void*)*12, v_flippedNew_2_);
v___x_39_ = l_Lean_Meta_Grind_setENode___redArg(v_e_1_, v___x_38_, v___y_36_);
return v___x_39_;
}
}
}
}
else
{
lean_object* v_a_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_62_; 
lean_dec(v_proofNew_x3f_4_);
lean_dec(v_targetNew_x3f_3_);
lean_dec_ref(v_e_1_);
v_a_55_ = lean_ctor_get(v___x_12_, 0);
v_isSharedCheck_62_ = !lean_is_exclusive(v___x_12_);
if (v_isSharedCheck_62_ == 0)
{
v___x_57_ = v___x_12_;
v_isShared_58_ = v_isSharedCheck_62_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_a_55_);
lean_dec(v___x_12_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_62_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v___x_60_; 
if (v_isShared_58_ == 0)
{
v___x_60_ = v___x_57_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_a_55_);
v___x_60_ = v_reuseFailAlloc_61_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
return v___x_60_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg___boxed(lean_object* v_e_63_, lean_object* v_flippedNew_64_, lean_object* v_targetNew_x3f_65_, lean_object* v_proofNew_x3f_66_, lean_object* v_a_67_, lean_object* v_a_68_, lean_object* v_a_69_, lean_object* v_a_70_, lean_object* v_a_71_, lean_object* v_a_72_){
_start:
{
uint8_t v_flippedNew_boxed_73_; lean_object* v_res_74_; 
v_flippedNew_boxed_73_ = lean_unbox(v_flippedNew_64_);
v_res_74_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(v_e_63_, v_flippedNew_boxed_73_, v_targetNew_x3f_65_, v_proofNew_x3f_66_, v_a_67_, v_a_68_, v_a_69_, v_a_70_, v_a_71_);
lean_dec(v_a_71_);
lean_dec_ref(v_a_70_);
lean_dec(v_a_69_);
lean_dec_ref(v_a_68_);
lean_dec(v_a_67_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go(lean_object* v_e_75_, uint8_t v_flippedNew_76_, lean_object* v_targetNew_x3f_77_, lean_object* v_proofNew_x3f_78_, lean_object* v_a_79_, lean_object* v_a_80_, lean_object* v_a_81_, lean_object* v_a_82_, lean_object* v_a_83_, lean_object* v_a_84_, lean_object* v_a_85_, lean_object* v_a_86_, lean_object* v_a_87_, lean_object* v_a_88_){
_start:
{
lean_object* v___x_90_; 
v___x_90_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(v_e_75_, v_flippedNew_76_, v_targetNew_x3f_77_, v_proofNew_x3f_78_, v_a_79_, v_a_85_, v_a_86_, v_a_87_, v_a_88_);
return v___x_90_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___boxed(lean_object* v_e_91_, lean_object* v_flippedNew_92_, lean_object* v_targetNew_x3f_93_, lean_object* v_proofNew_x3f_94_, lean_object* v_a_95_, lean_object* v_a_96_, lean_object* v_a_97_, lean_object* v_a_98_, lean_object* v_a_99_, lean_object* v_a_100_, lean_object* v_a_101_, lean_object* v_a_102_, lean_object* v_a_103_, lean_object* v_a_104_, lean_object* v_a_105_){
_start:
{
uint8_t v_flippedNew_boxed_106_; lean_object* v_res_107_; 
v_flippedNew_boxed_106_ = lean_unbox(v_flippedNew_92_);
v_res_107_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go(v_e_91_, v_flippedNew_boxed_106_, v_targetNew_x3f_93_, v_proofNew_x3f_94_, v_a_95_, v_a_96_, v_a_97_, v_a_98_, v_a_99_, v_a_100_, v_a_101_, v_a_102_, v_a_103_, v_a_104_);
lean_dec(v_a_104_);
lean_dec_ref(v_a_103_);
lean_dec(v_a_102_);
lean_dec_ref(v_a_101_);
lean_dec(v_a_100_);
lean_dec_ref(v_a_99_);
lean_dec(v_a_98_);
lean_dec_ref(v_a_97_);
lean_dec(v_a_96_);
lean_dec(v_a_95_);
return v_res_107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(lean_object* v_e_108_, lean_object* v_a_109_, lean_object* v_a_110_, lean_object* v_a_111_, lean_object* v_a_112_, lean_object* v_a_113_){
_start:
{
uint8_t v___x_115_; lean_object* v___x_116_; lean_object* v___x_117_; 
v___x_115_ = 0;
v___x_116_ = lean_box(0);
v___x_117_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans_go___redArg(v_e_108_, v___x_115_, v___x_116_, v___x_116_, v_a_109_, v_a_110_, v_a_111_, v_a_112_, v_a_113_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg___boxed(lean_object* v_e_118_, lean_object* v_a_119_, lean_object* v_a_120_, lean_object* v_a_121_, lean_object* v_a_122_, lean_object* v_a_123_, lean_object* v_a_124_){
_start:
{
lean_object* v_res_125_; 
v_res_125_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(v_e_118_, v_a_119_, v_a_120_, v_a_121_, v_a_122_, v_a_123_);
lean_dec(v_a_123_);
lean_dec_ref(v_a_122_);
lean_dec(v_a_121_);
lean_dec_ref(v_a_120_);
lean_dec(v_a_119_);
return v_res_125_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans(lean_object* v_e_126_, lean_object* v_a_127_, lean_object* v_a_128_, lean_object* v_a_129_, lean_object* v_a_130_, lean_object* v_a_131_, lean_object* v_a_132_, lean_object* v_a_133_, lean_object* v_a_134_, lean_object* v_a_135_, lean_object* v_a_136_){
_start:
{
lean_object* v___x_138_; 
v___x_138_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(v_e_126_, v_a_127_, v_a_133_, v_a_134_, v_a_135_, v_a_136_);
return v___x_138_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___boxed(lean_object* v_e_139_, lean_object* v_a_140_, lean_object* v_a_141_, lean_object* v_a_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_, lean_object* v_a_149_, lean_object* v_a_150_){
_start:
{
lean_object* v_res_151_; 
v_res_151_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans(v_e_139_, v_a_140_, v_a_141_, v_a_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_, v_a_149_);
lean_dec(v_a_149_);
lean_dec_ref(v_a_148_);
lean_dec(v_a_147_);
lean_dec_ref(v_a_146_);
lean_dec(v_a_145_);
lean_dec_ref(v_a_144_);
lean_dec(v_a_143_);
lean_dec_ref(v_a_142_);
lean_dec(v_a_141_);
lean_dec(v_a_140_);
return v_res_151_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(lean_object* v_parent_152_){
_start:
{
uint8_t v___x_153_; 
v___x_153_ = l_Lean_Expr_isApp(v_parent_152_);
if (v___x_153_ == 0)
{
uint8_t v___x_154_; 
v___x_154_ = l_Lean_Expr_isArrow(v_parent_152_);
return v___x_154_;
}
else
{
uint8_t v___x_155_; 
v___x_155_ = l_Lean_Meta_Grind_isMatchCond(v_parent_152_);
if (v___x_155_ == 0)
{
return v___x_153_;
}
else
{
uint8_t v___x_156_; 
v___x_156_ = l_Lean_Expr_isArrow(v_parent_152_);
return v___x_156_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant___boxed(lean_object* v_parent_157_){
_start:
{
uint8_t v_res_158_; lean_object* v_r_159_; 
v_res_158_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(v_parent_157_);
lean_dec_ref(v_parent_157_);
v_r_159_ = lean_box(v_res_158_);
return v_r_159_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(lean_object* v_msgData_160_, lean_object* v___y_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_){
_start:
{
lean_object* v___x_166_; lean_object* v_env_167_; uint8_t v___x_168_; lean_object* v_env_169_; lean_object* v___x_170_; lean_object* v_toCold_171_; lean_object* v_mctx_172_; lean_object* v_lctx_173_; lean_object* v_options_174_; lean_object* v___x_175_; lean_object* v___x_176_; lean_object* v___x_177_; 
v___x_166_ = lean_st_ref_get(v___y_164_);
v_env_167_ = lean_ctor_get(v___x_166_, 0);
lean_inc_ref(v_env_167_);
lean_dec(v___x_166_);
v___x_168_ = 0;
v_env_169_ = l_Lean_Environment_setRecordingDeps(v_env_167_, v___x_168_);
v___x_170_ = lean_st_ref_get(v___y_162_);
v_toCold_171_ = lean_ctor_get(v___y_163_, 0);
v_mctx_172_ = lean_ctor_get(v___x_170_, 0);
lean_inc_ref(v_mctx_172_);
lean_dec(v___x_170_);
v_lctx_173_ = lean_ctor_get(v___y_161_, 2);
v_options_174_ = lean_ctor_get(v_toCold_171_, 2);
lean_inc_ref(v_options_174_);
lean_inc_ref(v_lctx_173_);
v___x_175_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_175_, 0, v_env_169_);
lean_ctor_set(v___x_175_, 1, v_mctx_172_);
lean_ctor_set(v___x_175_, 2, v_lctx_173_);
lean_ctor_set(v___x_175_, 3, v_options_174_);
v___x_176_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_176_, 0, v___x_175_);
lean_ctor_set(v___x_176_, 1, v_msgData_160_);
v___x_177_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_177_, 0, v___x_176_);
return v___x_177_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2___boxed(lean_object* v_msgData_178_, lean_object* v___y_179_, lean_object* v___y_180_, lean_object* v___y_181_, lean_object* v___y_182_, lean_object* v___y_183_){
_start:
{
lean_object* v_res_184_; 
v_res_184_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(v_msgData_178_, v___y_179_, v___y_180_, v___y_181_, v___y_182_);
lean_dec(v___y_182_);
lean_dec_ref(v___y_181_);
lean_dec(v___y_180_);
lean_dec_ref(v___y_179_);
return v_res_184_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(lean_object* v_cls_188_, lean_object* v_msg_189_, lean_object* v___y_190_, lean_object* v___y_191_, lean_object* v___y_192_, lean_object* v___y_193_){
_start:
{
lean_object* v_ref_195_; lean_object* v___x_196_; lean_object* v_a_197_; lean_object* v___x_199_; uint8_t v_isShared_200_; uint8_t v_isSharedCheck_242_; 
v_ref_195_ = lean_ctor_get(v___y_192_, 2);
v___x_196_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(v_msg_189_, v___y_190_, v___y_191_, v___y_192_, v___y_193_);
v_a_197_ = lean_ctor_get(v___x_196_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v___x_196_);
if (v_isSharedCheck_242_ == 0)
{
v___x_199_ = v___x_196_;
v_isShared_200_ = v_isSharedCheck_242_;
goto v_resetjp_198_;
}
else
{
lean_inc(v_a_197_);
lean_dec(v___x_196_);
v___x_199_ = lean_box(0);
v_isShared_200_ = v_isSharedCheck_242_;
goto v_resetjp_198_;
}
v_resetjp_198_:
{
lean_object* v___x_201_; lean_object* v_traceState_202_; lean_object* v_env_203_; lean_object* v_nextMacroScope_204_; lean_object* v_ngen_205_; lean_object* v_auxDeclNGen_206_; lean_object* v_cache_207_; lean_object* v_recordedDeps_208_; lean_object* v_messages_209_; lean_object* v_infoState_210_; lean_object* v_snapshotTasks_211_; lean_object* v___x_213_; uint8_t v_isShared_214_; uint8_t v_isSharedCheck_241_; 
v___x_201_ = lean_st_ref_take(v___y_193_);
v_traceState_202_ = lean_ctor_get(v___x_201_, 4);
v_env_203_ = lean_ctor_get(v___x_201_, 0);
v_nextMacroScope_204_ = lean_ctor_get(v___x_201_, 1);
v_ngen_205_ = lean_ctor_get(v___x_201_, 2);
v_auxDeclNGen_206_ = lean_ctor_get(v___x_201_, 3);
v_cache_207_ = lean_ctor_get(v___x_201_, 5);
v_recordedDeps_208_ = lean_ctor_get(v___x_201_, 6);
v_messages_209_ = lean_ctor_get(v___x_201_, 7);
v_infoState_210_ = lean_ctor_get(v___x_201_, 8);
v_snapshotTasks_211_ = lean_ctor_get(v___x_201_, 9);
v_isSharedCheck_241_ = !lean_is_exclusive(v___x_201_);
if (v_isSharedCheck_241_ == 0)
{
v___x_213_ = v___x_201_;
v_isShared_214_ = v_isSharedCheck_241_;
goto v_resetjp_212_;
}
else
{
lean_inc(v_snapshotTasks_211_);
lean_inc(v_infoState_210_);
lean_inc(v_messages_209_);
lean_inc(v_recordedDeps_208_);
lean_inc(v_cache_207_);
lean_inc(v_traceState_202_);
lean_inc(v_auxDeclNGen_206_);
lean_inc(v_ngen_205_);
lean_inc(v_nextMacroScope_204_);
lean_inc(v_env_203_);
lean_dec(v___x_201_);
v___x_213_ = lean_box(0);
v_isShared_214_ = v_isSharedCheck_241_;
goto v_resetjp_212_;
}
v_resetjp_212_:
{
uint64_t v_tid_215_; lean_object* v_traces_216_; lean_object* v___x_218_; uint8_t v_isShared_219_; uint8_t v_isSharedCheck_240_; 
v_tid_215_ = lean_ctor_get_uint64(v_traceState_202_, sizeof(void*)*1);
v_traces_216_ = lean_ctor_get(v_traceState_202_, 0);
v_isSharedCheck_240_ = !lean_is_exclusive(v_traceState_202_);
if (v_isSharedCheck_240_ == 0)
{
v___x_218_ = v_traceState_202_;
v_isShared_219_ = v_isSharedCheck_240_;
goto v_resetjp_217_;
}
else
{
lean_inc(v_traces_216_);
lean_dec(v_traceState_202_);
v___x_218_ = lean_box(0);
v_isShared_219_ = v_isSharedCheck_240_;
goto v_resetjp_217_;
}
v_resetjp_217_:
{
lean_object* v___x_220_; lean_object* v___x_221_; double v___x_222_; uint8_t v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_231_; 
v___x_220_ = lean_box(0);
v___x_221_ = lean_box(0);
v___x_222_ = lean_float_of_bits(0ULL);
v___x_223_ = 0;
v___x_224_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0));
v___x_225_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_225_, 0, v_cls_188_);
lean_ctor_set(v___x_225_, 1, v___x_221_);
lean_ctor_set(v___x_225_, 2, v___x_224_);
lean_ctor_set_float(v___x_225_, sizeof(void*)*3, v___x_222_);
lean_ctor_set_float(v___x_225_, sizeof(void*)*3 + 8, v___x_222_);
lean_ctor_set_uint8(v___x_225_, sizeof(void*)*3 + 16, v___x_223_);
v___x_226_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1));
v___x_227_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_227_, 0, v___x_225_);
lean_ctor_set(v___x_227_, 1, v_a_197_);
lean_ctor_set(v___x_227_, 2, v___x_226_);
lean_inc(v_ref_195_);
v___x_228_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_228_, 0, v_ref_195_);
lean_ctor_set(v___x_228_, 1, v___x_227_);
v___x_229_ = l_Lean_PersistentArray_push___redArg(v_traces_216_, v___x_228_);
if (v_isShared_219_ == 0)
{
lean_ctor_set(v___x_218_, 0, v___x_229_);
v___x_231_ = v___x_218_;
goto v_reusejp_230_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_229_);
lean_ctor_set_uint64(v_reuseFailAlloc_239_, sizeof(void*)*1, v_tid_215_);
v___x_231_ = v_reuseFailAlloc_239_;
goto v_reusejp_230_;
}
v_reusejp_230_:
{
lean_object* v___x_233_; 
if (v_isShared_214_ == 0)
{
lean_ctor_set(v___x_213_, 4, v___x_231_);
v___x_233_ = v___x_213_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v_env_203_);
lean_ctor_set(v_reuseFailAlloc_238_, 1, v_nextMacroScope_204_);
lean_ctor_set(v_reuseFailAlloc_238_, 2, v_ngen_205_);
lean_ctor_set(v_reuseFailAlloc_238_, 3, v_auxDeclNGen_206_);
lean_ctor_set(v_reuseFailAlloc_238_, 4, v___x_231_);
lean_ctor_set(v_reuseFailAlloc_238_, 5, v_cache_207_);
lean_ctor_set(v_reuseFailAlloc_238_, 6, v_recordedDeps_208_);
lean_ctor_set(v_reuseFailAlloc_238_, 7, v_messages_209_);
lean_ctor_set(v_reuseFailAlloc_238_, 8, v_infoState_210_);
lean_ctor_set(v_reuseFailAlloc_238_, 9, v_snapshotTasks_211_);
v___x_233_ = v_reuseFailAlloc_238_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_234_; lean_object* v___x_236_; 
v___x_234_ = lean_st_ref_put(v___y_193_, v___x_233_);
if (v_isShared_200_ == 0)
{
lean_ctor_set(v___x_199_, 0, v___x_220_);
v___x_236_ = v___x_199_;
goto v_reusejp_235_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v___x_220_);
v___x_236_ = v_reuseFailAlloc_237_;
goto v_reusejp_235_;
}
v_reusejp_235_:
{
return v___x_236_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___boxed(lean_object* v_cls_243_, lean_object* v_msg_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_){
_start:
{
lean_object* v_res_250_; 
v_res_250_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_243_, v_msg_244_, v___y_245_, v___y_246_, v___y_247_, v___y_248_);
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
lean_dec(v___y_246_);
lean_dec_ref(v___y_245_);
return v_res_250_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(lean_object* v___x_251_, lean_object* v_xs_252_, lean_object* v_v_253_, lean_object* v_i_254_){
_start:
{
lean_object* v___x_255_; uint8_t v___x_256_; 
v___x_255_ = lean_array_get_size(v_xs_252_);
v___x_256_ = lean_nat_dec_lt(v_i_254_, v___x_255_);
if (v___x_256_ == 0)
{
lean_object* v___x_257_; 
lean_dec(v_i_254_);
lean_dec_ref(v_v_253_);
v___x_257_ = lean_box(0);
return v___x_257_;
}
else
{
lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_258_ = lean_array_fget_borrowed(v_xs_252_, v_i_254_);
lean_inc_ref(v_v_253_);
lean_inc(v___x_258_);
v___x_259_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_251_, v___x_258_, v_v_253_);
if (v___x_259_ == 0)
{
lean_object* v___x_260_; lean_object* v___x_261_; 
v___x_260_ = lean_unsigned_to_nat(1u);
v___x_261_ = lean_nat_add(v_i_254_, v___x_260_);
lean_dec(v_i_254_);
v_i_254_ = v___x_261_;
goto _start;
}
else
{
lean_object* v___x_263_; 
lean_dec_ref(v_v_253_);
v___x_263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_263_, 0, v_i_254_);
return v___x_263_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v___x_264_, lean_object* v_xs_265_, lean_object* v_v_266_, lean_object* v_i_267_){
_start:
{
lean_object* v_res_268_; 
v_res_268_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(v___x_264_, v_xs_265_, v_v_266_, v_i_267_);
lean_dec_ref(v_xs_265_);
lean_dec_ref(v___x_264_);
return v_res_268_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(lean_object* v___x_269_, lean_object* v_xs_270_, lean_object* v_v_271_){
_start:
{
lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_272_ = lean_unsigned_to_nat(0u);
v___x_273_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(v___x_269_, v_xs_270_, v_v_271_, v___x_272_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1___boxed(lean_object* v___x_274_, lean_object* v_xs_275_, lean_object* v_v_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(v___x_274_, v_xs_275_, v_v_276_);
lean_dec_ref(v_xs_275_);
lean_dec_ref(v___x_274_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(lean_object* v___x_278_, lean_object* v_x_279_, size_t v_x_280_, lean_object* v_x_281_){
_start:
{
if (lean_ptr_tag(v_x_279_) == 0)
{
lean_object* v_es_282_; lean_object* v___x_283_; size_t v___x_284_; size_t v___x_285_; lean_object* v_j_286_; lean_object* v_entry_287_; 
v_es_282_ = lean_ctor_get(v_x_279_, 0);
v___x_283_ = lean_box(2);
v___x_284_ = ((size_t)31ULL);
v___x_285_ = lean_usize_land(v_x_280_, v___x_284_);
v_j_286_ = lean_usize_to_nat(v___x_285_);
v_entry_287_ = lean_array_get(v___x_283_, v_es_282_, v_j_286_);
switch(lean_obj_tag(v_entry_287_))
{
case 0:
{
lean_object* v_key_288_; uint8_t v___x_289_; 
v_key_288_ = lean_ctor_get(v_entry_287_, 0);
lean_inc(v_key_288_);
lean_dec_ref_known(v_entry_287_, 2);
v___x_289_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_278_, v_x_281_, v_key_288_);
if (v___x_289_ == 0)
{
lean_dec(v_j_286_);
return v_x_279_;
}
else
{
lean_object* v___x_291_; uint8_t v_isShared_292_; uint8_t v_isSharedCheck_297_; 
lean_inc_ref(v_es_282_);
v_isSharedCheck_297_ = !lean_is_exclusive(v_x_279_);
if (v_isSharedCheck_297_ == 0)
{
lean_object* v_unused_298_; 
v_unused_298_ = lean_ctor_get(v_x_279_, 0);
lean_dec(v_unused_298_);
v___x_291_ = v_x_279_;
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
else
{
lean_dec(v_x_279_);
v___x_291_ = lean_box(0);
v_isShared_292_ = v_isSharedCheck_297_;
goto v_resetjp_290_;
}
v_resetjp_290_:
{
lean_object* v___x_293_; lean_object* v___x_295_; 
v___x_293_ = lean_array_set(v_es_282_, v_j_286_, v___x_283_);
lean_dec(v_j_286_);
if (v_isShared_292_ == 0)
{
lean_ctor_set(v___x_291_, 0, v___x_293_);
v___x_295_ = v___x_291_;
goto v_reusejp_294_;
}
else
{
lean_object* v_reuseFailAlloc_296_; 
v_reuseFailAlloc_296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_296_, 0, v___x_293_);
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
case 1:
{
lean_object* v___x_300_; uint8_t v_isShared_301_; uint8_t v_isSharedCheck_333_; 
lean_inc_ref(v_es_282_);
v_isSharedCheck_333_ = !lean_is_exclusive(v_x_279_);
if (v_isSharedCheck_333_ == 0)
{
lean_object* v_unused_334_; 
v_unused_334_ = lean_ctor_get(v_x_279_, 0);
lean_dec(v_unused_334_);
v___x_300_ = v_x_279_;
v_isShared_301_ = v_isSharedCheck_333_;
goto v_resetjp_299_;
}
else
{
lean_dec(v_x_279_);
v___x_300_ = lean_box(0);
v_isShared_301_ = v_isSharedCheck_333_;
goto v_resetjp_299_;
}
v_resetjp_299_:
{
lean_object* v_node_302_; lean_object* v___x_304_; uint8_t v_isShared_305_; uint8_t v_isSharedCheck_332_; 
v_node_302_ = lean_ctor_get(v_entry_287_, 0);
v_isSharedCheck_332_ = !lean_is_exclusive(v_entry_287_);
if (v_isSharedCheck_332_ == 0)
{
v___x_304_ = v_entry_287_;
v_isShared_305_ = v_isSharedCheck_332_;
goto v_resetjp_303_;
}
else
{
lean_inc(v_node_302_);
lean_dec(v_entry_287_);
v___x_304_ = lean_box(0);
v_isShared_305_ = v_isSharedCheck_332_;
goto v_resetjp_303_;
}
v_resetjp_303_:
{
size_t v___x_306_; lean_object* v_entries_307_; size_t v___x_308_; lean_object* v_newNode_309_; lean_object* v___x_310_; 
v___x_306_ = ((size_t)5ULL);
v_entries_307_ = lean_array_set(v_es_282_, v_j_286_, v___x_283_);
v___x_308_ = lean_usize_shift_right(v_x_280_, v___x_306_);
v_newNode_309_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_278_, v_node_302_, v___x_308_, v_x_281_);
lean_inc_ref(v_newNode_309_);
v___x_310_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_309_);
if (!lean_is_scalar(v___x_310_))
{
lean_object* v_val_318_; lean_object* v_fst_319_; lean_object* v_snd_320_; lean_object* v___x_322_; uint8_t v_isShared_323_; uint8_t v_isSharedCheck_331_; 
lean_dec_ref(v_newNode_309_);
lean_del_object(v___x_304_);
v_val_318_ = lean_ctor_get(v___x_310_, 0);
lean_inc(v_val_318_);
lean_dec_ref_known(v___x_310_, 1);
v_fst_319_ = lean_ctor_get(v_val_318_, 0);
v_snd_320_ = lean_ctor_get(v_val_318_, 1);
v_isSharedCheck_331_ = !lean_is_exclusive(v_val_318_);
if (v_isSharedCheck_331_ == 0)
{
v___x_322_ = v_val_318_;
v_isShared_323_ = v_isSharedCheck_331_;
goto v_resetjp_321_;
}
else
{
lean_inc(v_snd_320_);
lean_inc(v_fst_319_);
lean_dec(v_val_318_);
v___x_322_ = lean_box(0);
v_isShared_323_ = v_isSharedCheck_331_;
goto v_resetjp_321_;
}
v_resetjp_321_:
{
lean_object* v___x_325_; 
if (v_isShared_323_ == 0)
{
v___x_325_ = v___x_322_;
goto v_reusejp_324_;
}
else
{
lean_object* v_reuseFailAlloc_330_; 
v_reuseFailAlloc_330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_330_, 0, v_fst_319_);
lean_ctor_set(v_reuseFailAlloc_330_, 1, v_snd_320_);
v___x_325_ = v_reuseFailAlloc_330_;
goto v_reusejp_324_;
}
v_reusejp_324_:
{
lean_object* v___x_326_; lean_object* v___x_328_; 
v___x_326_ = lean_array_set(v_entries_307_, v_j_286_, v___x_325_);
lean_dec(v_j_286_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 0, v___x_326_);
v___x_328_ = v___x_300_;
goto v_reusejp_327_;
}
else
{
lean_object* v_reuseFailAlloc_329_; 
v_reuseFailAlloc_329_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_329_, 0, v___x_326_);
v___x_328_ = v_reuseFailAlloc_329_;
goto v_reusejp_327_;
}
v_reusejp_327_:
{
return v___x_328_;
}
}
}
}
else
{
lean_object* v___x_312_; 
if (v_isShared_305_ == 0)
{
lean_ctor_set(v___x_304_, 0, v_newNode_309_);
v___x_312_ = v___x_304_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_317_; 
v_reuseFailAlloc_317_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_317_, 0, v_newNode_309_);
v___x_312_ = v_reuseFailAlloc_317_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
lean_object* v___x_313_; lean_object* v___x_315_; 
v___x_313_ = lean_array_set(v_entries_307_, v_j_286_, v___x_312_);
lean_dec(v_j_286_);
if (v_isShared_301_ == 0)
{
lean_ctor_set(v___x_300_, 0, v___x_313_);
v___x_315_ = v___x_300_;
goto v_reusejp_314_;
}
else
{
lean_object* v_reuseFailAlloc_316_; 
v_reuseFailAlloc_316_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_316_, 0, v___x_313_);
v___x_315_ = v_reuseFailAlloc_316_;
goto v_reusejp_314_;
}
v_reusejp_314_:
{
return v___x_315_;
}
}
}
}
}
}
case 2:
{
lean_dec(v_j_286_);
lean_dec_ref(v_x_281_);
return v_x_279_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_335_; lean_object* v_vs_336_; lean_object* v___x_338_; uint8_t v_isShared_339_; uint8_t v_isSharedCheck_350_; 
v_ks_335_ = lean_ctor_get(v_x_279_, 0);
v_vs_336_ = lean_ctor_get(v_x_279_, 1);
v_isSharedCheck_350_ = !lean_is_exclusive(v_x_279_);
if (v_isSharedCheck_350_ == 0)
{
v___x_338_ = v_x_279_;
v_isShared_339_ = v_isSharedCheck_350_;
goto v_resetjp_337_;
}
else
{
lean_inc(v_vs_336_);
lean_inc(v_ks_335_);
lean_dec(v_x_279_);
v___x_338_ = lean_box(0);
v_isShared_339_ = v_isSharedCheck_350_;
goto v_resetjp_337_;
}
v_resetjp_337_:
{
lean_object* v___x_340_; 
v___x_340_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(v___x_278_, v_ks_335_, v_x_281_);
if (!lean_is_scalar(v___x_340_))
{
lean_object* v_val_344_; lean_object* v_keys_x27_345_; lean_object* v_vals_x27_346_; lean_object* v___x_348_; 
v_val_344_ = lean_ctor_get(v___x_340_, 0);
lean_inc_n(v_val_344_, 2);
lean_dec_ref_known(v___x_340_, 1);
v_keys_x27_345_ = l_Array_eraseIdx___redArg(v_ks_335_, v_val_344_);
v_vals_x27_346_ = l_Array_eraseIdx___redArg(v_vs_336_, v_val_344_);
if (v_isShared_339_ == 0)
{
lean_ctor_set(v___x_338_, 1, v_vals_x27_346_);
lean_ctor_set(v___x_338_, 0, v_keys_x27_345_);
v___x_348_ = v___x_338_;
goto v_reusejp_347_;
}
else
{
lean_object* v_reuseFailAlloc_349_; 
v_reuseFailAlloc_349_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_349_, 0, v_keys_x27_345_);
lean_ctor_set(v_reuseFailAlloc_349_, 1, v_vals_x27_346_);
v___x_348_ = v_reuseFailAlloc_349_;
goto v_reusejp_347_;
}
v_reusejp_347_:
{
return v___x_348_;
}
}
else
{
lean_object* v___x_342_; 
if (v_isShared_339_ == 0)
{
v___x_342_ = v___x_338_;
goto v_reusejp_341_;
}
else
{
lean_object* v_reuseFailAlloc_343_; 
v_reuseFailAlloc_343_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_343_, 0, v_ks_335_);
lean_ctor_set(v_reuseFailAlloc_343_, 1, v_vs_336_);
v___x_342_ = v_reuseFailAlloc_343_;
goto v_reusejp_341_;
}
v_reusejp_341_:
{
return v___x_342_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg___boxed(lean_object* v___x_351_, lean_object* v_x_352_, lean_object* v_x_353_, lean_object* v_x_354_){
_start:
{
size_t v_x_20434__boxed_355_; lean_object* v_res_356_; 
v_x_20434__boxed_355_ = lean_unbox_usize(v_x_353_);
lean_dec(v_x_353_);
v_res_356_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_351_, v_x_352_, v_x_20434__boxed_355_, v_x_354_);
lean_dec_ref(v___x_351_);
return v_res_356_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(lean_object* v___x_357_, lean_object* v_x_358_, lean_object* v_x_359_){
_start:
{
uint64_t v___x_360_; size_t v_h_361_; lean_object* v___x_362_; 
v___x_360_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_357_, v_x_359_);
v_h_361_ = lean_uint64_to_usize(v___x_360_);
v___x_362_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_357_, v_x_358_, v_h_361_, v_x_359_);
return v___x_362_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg___boxed(lean_object* v___x_363_, lean_object* v_x_364_, lean_object* v_x_365_){
_start:
{
lean_object* v_res_366_; 
v_res_366_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v___x_363_, v_x_364_, v_x_365_);
lean_dec_ref(v___x_363_);
return v_res_366_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; 
v___x_377_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_378_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_379_ = l_Lean_Name_append(v___x_378_, v___x_377_);
return v___x_379_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8(void){
_start:
{
lean_object* v___x_381_; lean_object* v___x_382_; 
v___x_381_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__7));
v___x_382_ = l_Lean_stringToMessageData(v___x_381_);
return v___x_382_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(lean_object* v_as_x27_383_, lean_object* v_b_384_, lean_object* v___y_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_){
_start:
{
if (!lean_is_scalar(v_as_x27_383_))
{
lean_object* v_head_397_; lean_object* v_tail_398_; lean_object* v___x_399_; lean_object* v___y_401_; uint8_t v___x_446_; 
v_head_397_ = lean_ctor_get(v_as_x27_383_, 0);
v_tail_398_ = lean_ctor_get(v_as_x27_383_, 1);
v___x_399_ = lean_box(0);
v___x_446_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(v_head_397_);
if (v___x_446_ == 0)
{
v_as_x27_383_ = v_tail_398_;
v_b_384_ = v___x_399_;
goto _start;
}
else
{
lean_object* v___x_448_; 
lean_inc(v_head_397_);
v___x_448_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_head_397_, v___y_385_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
if (lean_ptr_tag(v___x_448_) == 0)
{
lean_object* v_a_449_; uint8_t v___x_450_; 
v_a_449_ = lean_ctor_get(v___x_448_, 0);
lean_inc(v_a_449_);
lean_dec_ref_known(v___x_448_, 1);
v___x_450_ = lean_unbox(v_a_449_);
lean_dec(v_a_449_);
if (v___x_450_ == 0)
{
v_as_x27_383_ = v_tail_398_;
v_b_384_ = v___x_399_;
goto _start;
}
else
{
lean_object* v_toCold_452_; lean_object* v_options_453_; uint8_t v_hasTrace_454_; 
v_toCold_452_ = lean_ctor_get(v___y_393_, 0);
v_options_453_ = lean_ctor_get(v_toCold_452_, 2);
v_hasTrace_454_ = lean_ctor_get_uint8(v_options_453_, sizeof(void*)*1);
if (v_hasTrace_454_ == 0)
{
v___y_401_ = v___y_385_;
goto v___jp_400_;
}
else
{
lean_object* v_inheritedTraceOptions_455_; lean_object* v___x_456_; lean_object* v___x_457_; uint8_t v___x_458_; 
v_inheritedTraceOptions_455_ = lean_ctor_get(v_toCold_452_, 11);
v___x_456_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_457_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6);
v___x_458_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_455_, v_options_453_, v___x_457_);
if (v___x_458_ == 0)
{
v___y_401_ = v___y_385_;
goto v___jp_400_;
}
else
{
lean_object* v___x_459_; 
v___x_459_ = l_Lean_Meta_Grind_updateLastTag(v___y_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
if (lean_ptr_tag(v___x_459_) == 0)
{
lean_object* v___x_460_; lean_object* v___x_461_; lean_object* v___x_462_; lean_object* v___x_463_; 
lean_dec_ref_known(v___x_459_, 1);
v___x_460_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8);
lean_inc(v_head_397_);
v___x_461_ = l_Lean_MessageData_ofExpr(v_head_397_);
v___x_462_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_462_, 0, v___x_460_);
lean_ctor_set(v___x_462_, 1, v___x_461_);
v___x_463_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_456_, v___x_462_, v___y_391_, v___y_392_, v___y_393_, v___y_394_);
if (lean_ptr_tag(v___x_463_) == 0)
{
lean_dec_ref_known(v___x_463_, 1);
v___y_401_ = v___y_385_;
goto v___jp_400_;
}
else
{
return v___x_463_;
}
}
else
{
return v___x_459_;
}
}
}
}
}
else
{
lean_object* v_a_464_; lean_object* v___x_466_; uint8_t v_isShared_467_; uint8_t v_isSharedCheck_471_; 
v_a_464_ = lean_ctor_get(v___x_448_, 0);
v_isSharedCheck_471_ = !lean_is_exclusive(v___x_448_);
if (v_isSharedCheck_471_ == 0)
{
v___x_466_ = v___x_448_;
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
else
{
lean_inc(v_a_464_);
lean_dec(v___x_448_);
v___x_466_ = lean_box(0);
v_isShared_467_ = v_isSharedCheck_471_;
goto v_resetjp_465_;
}
v_resetjp_465_:
{
lean_object* v___x_469_; 
if (v_isShared_467_ == 0)
{
v___x_469_ = v___x_466_;
goto v_reusejp_468_;
}
else
{
lean_object* v_reuseFailAlloc_470_; 
v_reuseFailAlloc_470_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_470_, 0, v_a_464_);
v___x_469_ = v_reuseFailAlloc_470_;
goto v_reusejp_468_;
}
v_reusejp_468_:
{
return v___x_469_;
}
}
}
}
v___jp_400_:
{
lean_object* v___x_402_; lean_object* v_toGoalState_403_; lean_object* v_mvarId_404_; lean_object* v___x_406_; uint8_t v_isShared_407_; uint8_t v_isSharedCheck_445_; 
v___x_402_ = lean_st_ref_take(v___y_401_);
v_toGoalState_403_ = lean_ctor_get(v___x_402_, 0);
v_mvarId_404_ = lean_ctor_get(v___x_402_, 1);
v_isSharedCheck_445_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_445_ == 0)
{
v___x_406_ = v___x_402_;
v_isShared_407_ = v_isSharedCheck_445_;
goto v_resetjp_405_;
}
else
{
lean_inc(v_mvarId_404_);
lean_inc(v_toGoalState_403_);
lean_dec(v___x_402_);
v___x_406_ = lean_box(0);
v_isShared_407_ = v_isSharedCheck_445_;
goto v_resetjp_405_;
}
v_resetjp_405_:
{
lean_object* v_nextDeclIdx_408_; lean_object* v_enodeMap_409_; lean_object* v_exprs_410_; lean_object* v_parents_411_; lean_object* v_congrTable_412_; lean_object* v_appMap_413_; lean_object* v_indicesFound_414_; lean_object* v_toProcess_415_; lean_object* v_internalizing_416_; uint8_t v_inconsistent_417_; lean_object* v_nextIdx_418_; lean_object* v_newRawFacts_419_; lean_object* v_facts_420_; lean_object* v_extThms_421_; lean_object* v_numExtInstances_422_; lean_object* v_ematch_423_; lean_object* v_inj_424_; lean_object* v_split_425_; lean_object* v_clean_426_; lean_object* v_sstates_427_; lean_object* v_goalStack_428_; uint64_t v_introBase_429_; lean_object* v_numIntros_430_; lean_object* v_relevance_431_; lean_object* v___x_433_; uint8_t v_isShared_434_; uint8_t v_isSharedCheck_444_; 
v_nextDeclIdx_408_ = lean_ctor_get(v_toGoalState_403_, 0);
v_enodeMap_409_ = lean_ctor_get(v_toGoalState_403_, 1);
v_exprs_410_ = lean_ctor_get(v_toGoalState_403_, 2);
v_parents_411_ = lean_ctor_get(v_toGoalState_403_, 3);
v_congrTable_412_ = lean_ctor_get(v_toGoalState_403_, 4);
v_appMap_413_ = lean_ctor_get(v_toGoalState_403_, 5);
v_indicesFound_414_ = lean_ctor_get(v_toGoalState_403_, 6);
v_toProcess_415_ = lean_ctor_get(v_toGoalState_403_, 7);
v_internalizing_416_ = lean_ctor_get(v_toGoalState_403_, 8);
v_inconsistent_417_ = lean_ctor_get_uint8(v_toGoalState_403_, sizeof(void*)*22 + 8);
v_nextIdx_418_ = lean_ctor_get(v_toGoalState_403_, 9);
v_newRawFacts_419_ = lean_ctor_get(v_toGoalState_403_, 10);
v_facts_420_ = lean_ctor_get(v_toGoalState_403_, 11);
v_extThms_421_ = lean_ctor_get(v_toGoalState_403_, 12);
v_numExtInstances_422_ = lean_ctor_get(v_toGoalState_403_, 13);
v_ematch_423_ = lean_ctor_get(v_toGoalState_403_, 14);
v_inj_424_ = lean_ctor_get(v_toGoalState_403_, 15);
v_split_425_ = lean_ctor_get(v_toGoalState_403_, 16);
v_clean_426_ = lean_ctor_get(v_toGoalState_403_, 17);
v_sstates_427_ = lean_ctor_get(v_toGoalState_403_, 18);
v_goalStack_428_ = lean_ctor_get(v_toGoalState_403_, 19);
v_introBase_429_ = lean_ctor_get_uint64(v_toGoalState_403_, sizeof(void*)*22);
v_numIntros_430_ = lean_ctor_get(v_toGoalState_403_, 20);
v_relevance_431_ = lean_ctor_get(v_toGoalState_403_, 21);
v_isSharedCheck_444_ = !lean_is_exclusive(v_toGoalState_403_);
if (v_isSharedCheck_444_ == 0)
{
v___x_433_ = v_toGoalState_403_;
v_isShared_434_ = v_isSharedCheck_444_;
goto v_resetjp_432_;
}
else
{
lean_inc(v_relevance_431_);
lean_inc(v_numIntros_430_);
lean_inc(v_goalStack_428_);
lean_inc(v_sstates_427_);
lean_inc(v_clean_426_);
lean_inc(v_split_425_);
lean_inc(v_inj_424_);
lean_inc(v_ematch_423_);
lean_inc(v_numExtInstances_422_);
lean_inc(v_extThms_421_);
lean_inc(v_facts_420_);
lean_inc(v_newRawFacts_419_);
lean_inc(v_nextIdx_418_);
lean_inc(v_internalizing_416_);
lean_inc(v_toProcess_415_);
lean_inc(v_indicesFound_414_);
lean_inc(v_appMap_413_);
lean_inc(v_congrTable_412_);
lean_inc(v_parents_411_);
lean_inc(v_exprs_410_);
lean_inc(v_enodeMap_409_);
lean_inc(v_nextDeclIdx_408_);
lean_dec(v_toGoalState_403_);
v___x_433_ = lean_box(0);
v_isShared_434_ = v_isSharedCheck_444_;
goto v_resetjp_432_;
}
v_resetjp_432_:
{
lean_object* v___x_435_; lean_object* v___x_437_; 
lean_inc(v_head_397_);
v___x_435_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v_enodeMap_409_, v_congrTable_412_, v_head_397_);
if (v_isShared_434_ == 0)
{
lean_ctor_set(v___x_433_, 4, v___x_435_);
v___x_437_ = v___x_433_;
goto v_reusejp_436_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v_nextDeclIdx_408_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v_enodeMap_409_);
lean_ctor_set(v_reuseFailAlloc_443_, 2, v_exprs_410_);
lean_ctor_set(v_reuseFailAlloc_443_, 3, v_parents_411_);
lean_ctor_set(v_reuseFailAlloc_443_, 4, v___x_435_);
lean_ctor_set(v_reuseFailAlloc_443_, 5, v_appMap_413_);
lean_ctor_set(v_reuseFailAlloc_443_, 6, v_indicesFound_414_);
lean_ctor_set(v_reuseFailAlloc_443_, 7, v_toProcess_415_);
lean_ctor_set(v_reuseFailAlloc_443_, 8, v_internalizing_416_);
lean_ctor_set(v_reuseFailAlloc_443_, 9, v_nextIdx_418_);
lean_ctor_set(v_reuseFailAlloc_443_, 10, v_newRawFacts_419_);
lean_ctor_set(v_reuseFailAlloc_443_, 11, v_facts_420_);
lean_ctor_set(v_reuseFailAlloc_443_, 12, v_extThms_421_);
lean_ctor_set(v_reuseFailAlloc_443_, 13, v_numExtInstances_422_);
lean_ctor_set(v_reuseFailAlloc_443_, 14, v_ematch_423_);
lean_ctor_set(v_reuseFailAlloc_443_, 15, v_inj_424_);
lean_ctor_set(v_reuseFailAlloc_443_, 16, v_split_425_);
lean_ctor_set(v_reuseFailAlloc_443_, 17, v_clean_426_);
lean_ctor_set(v_reuseFailAlloc_443_, 18, v_sstates_427_);
lean_ctor_set(v_reuseFailAlloc_443_, 19, v_goalStack_428_);
lean_ctor_set(v_reuseFailAlloc_443_, 20, v_numIntros_430_);
lean_ctor_set(v_reuseFailAlloc_443_, 21, v_relevance_431_);
lean_ctor_set_uint8(v_reuseFailAlloc_443_, sizeof(void*)*22 + 8, v_inconsistent_417_);
lean_ctor_set_uint64(v_reuseFailAlloc_443_, sizeof(void*)*22, v_introBase_429_);
v___x_437_ = v_reuseFailAlloc_443_;
goto v_reusejp_436_;
}
v_reusejp_436_:
{
lean_object* v___x_439_; 
if (v_isShared_407_ == 0)
{
lean_ctor_set(v___x_406_, 0, v___x_437_);
v___x_439_ = v___x_406_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v_mvarId_404_);
v___x_439_ = v_reuseFailAlloc_442_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___x_440_; 
v___x_440_ = lean_st_ref_put(v___y_401_, v___x_439_);
v_as_x27_383_ = v_tail_398_;
v_b_384_ = v___x_399_;
goto _start;
}
}
}
}
}
}
else
{
lean_object* v___x_396_; 
v___x_396_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_396_, 0, v_b_384_);
return v___x_396_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___boxed(lean_object* v_as_x27_472_, lean_object* v_b_473_, lean_object* v___y_474_, lean_object* v___y_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_){
_start:
{
lean_object* v_res_485_; 
v_res_485_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v_as_x27_472_, v_b_473_, v___y_474_, v___y_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_);
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec_ref(v___y_476_);
lean_dec(v___y_475_);
lean_dec(v___y_474_);
lean_dec(v_as_x27_472_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(lean_object* v_root_486_, lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_){
_start:
{
lean_object* v___x_498_; 
v___x_498_ = l_Lean_Meta_Grind_getParents___redArg(v_root_486_, v_a_487_);
if (lean_ptr_tag(v___x_498_) == 0)
{
lean_object* v_a_499_; lean_object* v___x_500_; lean_object* v___x_501_; lean_object* v___x_502_; 
v_a_499_ = lean_ctor_get(v___x_498_, 0);
lean_inc(v_a_499_);
lean_dec_ref_known(v___x_498_, 1);
v___x_500_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_499_);
v___x_501_ = lean_box(0);
v___x_502_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v___x_500_, v___x_501_, v_a_487_, v_a_488_, v_a_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_);
lean_dec(v___x_500_);
if (lean_ptr_tag(v___x_502_) == 0)
{
lean_object* v___x_504_; uint8_t v_isShared_505_; uint8_t v_isSharedCheck_509_; 
v_isSharedCheck_509_ = !lean_is_exclusive(v___x_502_);
if (v_isSharedCheck_509_ == 0)
{
lean_object* v_unused_510_; 
v_unused_510_ = lean_ctor_get(v___x_502_, 0);
lean_dec(v_unused_510_);
v___x_504_ = v___x_502_;
v_isShared_505_ = v_isSharedCheck_509_;
goto v_resetjp_503_;
}
else
{
lean_dec(v___x_502_);
v___x_504_ = lean_box(0);
v_isShared_505_ = v_isSharedCheck_509_;
goto v_resetjp_503_;
}
v_resetjp_503_:
{
lean_object* v___x_507_; 
if (v_isShared_505_ == 0)
{
lean_ctor_set(v___x_504_, 0, v_a_499_);
v___x_507_ = v___x_504_;
goto v_reusejp_506_;
}
else
{
lean_object* v_reuseFailAlloc_508_; 
v_reuseFailAlloc_508_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_508_, 0, v_a_499_);
v___x_507_ = v_reuseFailAlloc_508_;
goto v_reusejp_506_;
}
v_reusejp_506_:
{
return v___x_507_;
}
}
}
else
{
lean_object* v_a_511_; lean_object* v___x_513_; uint8_t v_isShared_514_; uint8_t v_isSharedCheck_518_; 
lean_dec(v_a_499_);
v_a_511_ = lean_ctor_get(v___x_502_, 0);
v_isSharedCheck_518_ = !lean_is_exclusive(v___x_502_);
if (v_isSharedCheck_518_ == 0)
{
v___x_513_ = v___x_502_;
v_isShared_514_ = v_isSharedCheck_518_;
goto v_resetjp_512_;
}
else
{
lean_inc(v_a_511_);
lean_dec(v___x_502_);
v___x_513_ = lean_box(0);
v_isShared_514_ = v_isSharedCheck_518_;
goto v_resetjp_512_;
}
v_resetjp_512_:
{
lean_object* v___x_516_; 
if (v_isShared_514_ == 0)
{
v___x_516_ = v___x_513_;
goto v_reusejp_515_;
}
else
{
lean_object* v_reuseFailAlloc_517_; 
v_reuseFailAlloc_517_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_517_, 0, v_a_511_);
v___x_516_ = v_reuseFailAlloc_517_;
goto v_reusejp_515_;
}
v_reusejp_515_:
{
return v___x_516_;
}
}
}
}
else
{
return v___x_498_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents___boxed(lean_object* v_root_519_, lean_object* v_a_520_, lean_object* v_a_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_){
_start:
{
lean_object* v_res_531_; 
v_res_531_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(v_root_519_, v_a_520_, v_a_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_);
lean_dec(v_a_529_);
lean_dec_ref(v_a_528_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec(v_a_525_);
lean_dec_ref(v_a_524_);
lean_dec(v_a_523_);
lean_dec_ref(v_a_522_);
lean_dec(v_a_521_);
lean_dec(v_a_520_);
lean_dec_ref(v_root_519_);
return v_res_531_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0(lean_object* v___x_532_, lean_object* v_00_u03b2_533_, lean_object* v_x_534_, lean_object* v_x_535_){
_start:
{
lean_object* v___x_536_; 
v___x_536_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v___x_532_, v_x_534_, v_x_535_);
return v___x_536_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___boxed(lean_object* v___x_537_, lean_object* v_00_u03b2_538_, lean_object* v_x_539_, lean_object* v_x_540_){
_start:
{
lean_object* v_res_541_; 
v_res_541_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0(v___x_537_, v_00_u03b2_538_, v_x_539_, v_x_540_);
lean_dec_ref(v___x_537_);
return v_res_541_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1(lean_object* v_cls_542_, lean_object* v_msg_543_, lean_object* v___y_544_, lean_object* v___y_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_){
_start:
{
lean_object* v___x_555_; 
v___x_555_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_542_, v_msg_543_, v___y_550_, v___y_551_, v___y_552_, v___y_553_);
return v___x_555_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___boxed(lean_object* v_cls_556_, lean_object* v_msg_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_){
_start:
{
lean_object* v_res_569_; 
v_res_569_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1(v_cls_556_, v_msg_557_, v___y_558_, v___y_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_);
lean_dec(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v___y_561_);
lean_dec_ref(v___y_560_);
lean_dec(v___y_559_);
lean_dec(v___y_558_);
return v_res_569_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2(lean_object* v_as_570_, lean_object* v_as_x27_571_, lean_object* v_b_572_, lean_object* v_a_573_, lean_object* v___y_574_, lean_object* v___y_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_){
_start:
{
lean_object* v___x_585_; 
v___x_585_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v_as_x27_571_, v_b_572_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_);
return v___x_585_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___boxed(lean_object* v_as_586_, lean_object* v_as_x27_587_, lean_object* v_b_588_, lean_object* v_a_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_){
_start:
{
lean_object* v_res_601_; 
v_res_601_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2(v_as_586_, v_as_x27_587_, v_b_588_, v_a_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v___y_593_);
lean_dec_ref(v___y_592_);
lean_dec(v___y_591_);
lean_dec(v___y_590_);
lean_dec(v_as_x27_587_);
lean_dec(v_as_586_);
return v_res_601_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0(lean_object* v___x_602_, lean_object* v_00_u03b2_603_, lean_object* v_x_604_, size_t v_x_605_, lean_object* v_x_606_){
_start:
{
lean_object* v___x_607_; 
v___x_607_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_602_, v_x_604_, v_x_605_, v_x_606_);
return v___x_607_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___boxed(lean_object* v___x_608_, lean_object* v_00_u03b2_609_, lean_object* v_x_610_, lean_object* v_x_611_, lean_object* v_x_612_){
_start:
{
size_t v_x_20894__boxed_613_; lean_object* v_res_614_; 
v_x_20894__boxed_613_ = lean_unbox_usize(v_x_611_);
lean_dec(v_x_611_);
v_res_614_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0(v___x_608_, v_00_u03b2_609_, v_x_610_, v_x_20894__boxed_613_, v_x_612_);
lean_dec_ref(v___x_608_);
return v_res_614_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_616_; lean_object* v___x_617_; 
v___x_616_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0));
v___x_617_ = l_Lean_stringToMessageData(v___x_616_);
return v___x_617_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(lean_object* v_as_x27_618_, lean_object* v_b_619_, lean_object* v___y_620_, lean_object* v___y_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_){
_start:
{
if (!lean_is_scalar(v_as_x27_618_))
{
lean_object* v_head_632_; lean_object* v_tail_633_; lean_object* v___x_634_; lean_object* v___y_636_; lean_object* v___y_637_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; uint8_t v___x_648_; 
v_head_632_ = lean_ctor_get(v_as_x27_618_, 0);
v_tail_633_ = lean_ctor_get(v_as_x27_618_, 1);
v___x_634_ = lean_box(0);
v___x_648_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(v_head_632_);
if (v___x_648_ == 0)
{
v_as_x27_618_ = v_tail_633_;
v_b_619_ = v___x_634_;
goto _start;
}
else
{
lean_object* v___x_650_; 
lean_inc(v_head_632_);
v___x_650_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_head_632_, v___y_620_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
if (lean_ptr_tag(v___x_650_) == 0)
{
lean_object* v_a_651_; uint8_t v___x_652_; 
v_a_651_ = lean_ctor_get(v___x_650_, 0);
lean_inc(v_a_651_);
lean_dec_ref_known(v___x_650_, 1);
v___x_652_ = lean_unbox(v_a_651_);
lean_dec(v_a_651_);
if (v___x_652_ == 0)
{
v_as_x27_618_ = v_tail_633_;
v_b_619_ = v___x_634_;
goto _start;
}
else
{
lean_object* v_toCold_654_; lean_object* v_options_655_; uint8_t v_hasTrace_656_; 
v_toCold_654_ = lean_ctor_get(v___y_628_, 0);
v_options_655_ = lean_ctor_get(v_toCold_654_, 2);
v_hasTrace_656_ = lean_ctor_get_uint8(v_options_655_, sizeof(void*)*1);
if (v_hasTrace_656_ == 0)
{
v___y_636_ = v___y_620_;
v___y_637_ = v___y_621_;
v___y_638_ = v___y_622_;
v___y_639_ = v___y_623_;
v___y_640_ = v___y_624_;
v___y_641_ = v___y_625_;
v___y_642_ = v___y_626_;
v___y_643_ = v___y_627_;
v___y_644_ = v___y_628_;
v___y_645_ = v___y_629_;
goto v___jp_635_;
}
else
{
lean_object* v_inheritedTraceOptions_657_; lean_object* v___x_658_; lean_object* v___x_659_; uint8_t v___x_660_; 
v_inheritedTraceOptions_657_ = lean_ctor_get(v_toCold_654_, 11);
v___x_658_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_659_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6);
v___x_660_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_657_, v_options_655_, v___x_659_);
if (v___x_660_ == 0)
{
v___y_636_ = v___y_620_;
v___y_637_ = v___y_621_;
v___y_638_ = v___y_622_;
v___y_639_ = v___y_623_;
v___y_640_ = v___y_624_;
v___y_641_ = v___y_625_;
v___y_642_ = v___y_626_;
v___y_643_ = v___y_627_;
v___y_644_ = v___y_628_;
v___y_645_ = v___y_629_;
goto v___jp_635_;
}
else
{
lean_object* v___x_661_; 
v___x_661_ = l_Lean_Meta_Grind_updateLastTag(v___y_620_, v___y_621_, v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
if (lean_ptr_tag(v___x_661_) == 0)
{
lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; 
lean_dec_ref_known(v___x_661_, 1);
v___x_662_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1);
lean_inc(v_head_632_);
v___x_663_ = l_Lean_MessageData_ofExpr(v_head_632_);
v___x_664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_664_, 0, v___x_662_);
lean_ctor_set(v___x_664_, 1, v___x_663_);
v___x_665_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_658_, v___x_664_, v___y_626_, v___y_627_, v___y_628_, v___y_629_);
if (lean_ptr_tag(v___x_665_) == 0)
{
lean_dec_ref_known(v___x_665_, 1);
v___y_636_ = v___y_620_;
v___y_637_ = v___y_621_;
v___y_638_ = v___y_622_;
v___y_639_ = v___y_623_;
v___y_640_ = v___y_624_;
v___y_641_ = v___y_625_;
v___y_642_ = v___y_626_;
v___y_643_ = v___y_627_;
v___y_644_ = v___y_628_;
v___y_645_ = v___y_629_;
goto v___jp_635_;
}
else
{
return v___x_665_;
}
}
else
{
return v___x_661_;
}
}
}
}
}
else
{
lean_object* v_a_666_; lean_object* v___x_668_; uint8_t v_isShared_669_; uint8_t v_isSharedCheck_673_; 
v_a_666_ = lean_ctor_get(v___x_650_, 0);
v_isSharedCheck_673_ = !lean_is_exclusive(v___x_650_);
if (v_isSharedCheck_673_ == 0)
{
v___x_668_ = v___x_650_;
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
else
{
lean_inc(v_a_666_);
lean_dec(v___x_650_);
v___x_668_ = lean_box(0);
v_isShared_669_ = v_isSharedCheck_673_;
goto v_resetjp_667_;
}
v_resetjp_667_:
{
lean_object* v___x_671_; 
if (v_isShared_669_ == 0)
{
v___x_671_ = v___x_668_;
goto v_reusejp_670_;
}
else
{
lean_object* v_reuseFailAlloc_672_; 
v_reuseFailAlloc_672_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_672_, 0, v_a_666_);
v___x_671_ = v_reuseFailAlloc_672_;
goto v_reusejp_670_;
}
v_reusejp_670_:
{
return v___x_671_;
}
}
}
}
v___jp_635_:
{
lean_object* v___x_646_; 
lean_inc(v_head_632_);
v___x_646_ = l_Lean_Meta_Grind_addCongrTable(v_head_632_, v___y_636_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_);
if (lean_ptr_tag(v___x_646_) == 0)
{
lean_dec_ref_known(v___x_646_, 1);
v_as_x27_618_ = v_tail_633_;
v_b_619_ = v___x_634_;
goto _start;
}
else
{
return v___x_646_;
}
}
}
else
{
lean_object* v___x_631_; 
v___x_631_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_631_, 0, v_b_619_);
return v___x_631_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___boxed(lean_object* v_as_x27_674_, lean_object* v_b_675_, lean_object* v___y_676_, lean_object* v___y_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_){
_start:
{
lean_object* v_res_687_; 
v_res_687_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v_as_x27_674_, v_b_675_, v___y_676_, v___y_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
lean_dec(v___y_681_);
lean_dec_ref(v___y_680_);
lean_dec(v___y_679_);
lean_dec_ref(v___y_678_);
lean_dec(v___y_677_);
lean_dec(v___y_676_);
lean_dec(v_as_x27_674_);
return v_res_687_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(lean_object* v_parents_688_, lean_object* v_a_689_, lean_object* v_a_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_){
_start:
{
lean_object* v___x_700_; lean_object* v___x_701_; lean_object* v___x_702_; 
v___x_700_ = l_Lean_Meta_Grind_ParentSet_elems(v_parents_688_);
v___x_701_ = lean_box(0);
v___x_702_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v___x_700_, v___x_701_, v_a_689_, v_a_690_, v_a_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
lean_dec(v___x_700_);
if (lean_ptr_tag(v___x_702_) == 0)
{
lean_object* v___x_704_; uint8_t v_isShared_705_; uint8_t v_isSharedCheck_709_; 
v_isSharedCheck_709_ = !lean_is_exclusive(v___x_702_);
if (v_isSharedCheck_709_ == 0)
{
lean_object* v_unused_710_; 
v_unused_710_ = lean_ctor_get(v___x_702_, 0);
lean_dec(v_unused_710_);
v___x_704_ = v___x_702_;
v_isShared_705_ = v_isSharedCheck_709_;
goto v_resetjp_703_;
}
else
{
lean_dec(v___x_702_);
v___x_704_ = lean_box(0);
v_isShared_705_ = v_isSharedCheck_709_;
goto v_resetjp_703_;
}
v_resetjp_703_:
{
lean_object* v___x_707_; 
if (v_isShared_705_ == 0)
{
lean_ctor_set(v___x_704_, 0, v___x_701_);
v___x_707_ = v___x_704_;
goto v_reusejp_706_;
}
else
{
lean_object* v_reuseFailAlloc_708_; 
v_reuseFailAlloc_708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_708_, 0, v___x_701_);
v___x_707_ = v_reuseFailAlloc_708_;
goto v_reusejp_706_;
}
v_reusejp_706_:
{
return v___x_707_;
}
}
}
else
{
return v___x_702_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents___boxed(lean_object* v_parents_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_){
_start:
{
lean_object* v_res_723_; 
v_res_723_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(v_parents_711_, v_a_712_, v_a_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_, v_a_720_, v_a_721_);
lean_dec(v_a_721_);
lean_dec_ref(v_a_720_);
lean_dec(v_a_719_);
lean_dec_ref(v_a_718_);
lean_dec(v_a_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_a_715_);
lean_dec_ref(v_a_714_);
lean_dec(v_a_713_);
lean_dec(v_a_712_);
lean_dec_ref(v_parents_711_);
return v_res_723_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0(lean_object* v_as_724_, lean_object* v_as_x27_725_, lean_object* v_b_726_, lean_object* v_a_727_, lean_object* v___y_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_){
_start:
{
lean_object* v___x_739_; 
v___x_739_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v_as_x27_725_, v_b_726_, v___y_728_, v___y_729_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_);
return v___x_739_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___boxed(lean_object* v_as_740_, lean_object* v_as_x27_741_, lean_object* v_b_742_, lean_object* v_a_743_, lean_object* v___y_744_, lean_object* v___y_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_){
_start:
{
lean_object* v_res_755_; 
v_res_755_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0(v_as_740_, v_as_x27_741_, v_b_742_, v_a_743_, v___y_744_, v___y_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec_ref(v___y_746_);
lean_dec(v___y_745_);
lean_dec(v___y_744_);
lean_dec(v_as_x27_741_);
lean_dec(v_as_740_);
return v_res_755_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_756_, lean_object* v_k_757_, uint8_t v_miss_758_, size_t v_i_759_){
_start:
{
size_t v___x_760_; uint8_t v___x_761_; 
v___x_760_ = lean_array_size(v_keys_756_);
v___x_761_ = lean_usize_dec_lt(v_i_759_, v___x_760_);
if (v___x_761_ == 0)
{
return v_miss_758_;
}
else
{
lean_object* v_key_762_; uint8_t v___x_763_; 
v_key_762_ = lean_array_uget_borrowed(v_keys_756_, v_i_759_);
v___x_763_ = l_Lean_instBEqMVarId_beq(v_k_757_, v_key_762_);
if (v___x_763_ == 0)
{
size_t v___x_764_; size_t v___x_765_; 
v___x_764_ = ((size_t)1ULL);
v___x_765_ = lean_usize_add(v_i_759_, v___x_764_);
v_i_759_ = v___x_765_;
goto _start;
}
else
{
return v___x_763_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_767_, lean_object* v_k_768_, lean_object* v_miss_769_, lean_object* v_i_770_){
_start:
{
uint8_t v_miss_boxed_771_; size_t v_i_boxed_772_; uint8_t v_res_773_; lean_object* v_r_774_; 
v_miss_boxed_771_ = lean_unbox(v_miss_769_);
v_i_boxed_772_ = lean_unbox_usize(v_i_770_);
lean_dec(v_i_770_);
v_res_773_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_767_, v_k_768_, v_miss_boxed_771_, v_i_boxed_772_);
lean_dec(v_k_768_);
lean_dec_ref(v_keys_767_);
v_r_774_ = lean_box(v_res_773_);
return v_r_774_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(lean_object* v_x_775_, size_t v_x_776_, lean_object* v_x_777_){
_start:
{
if (lean_ptr_tag(v_x_775_) == 0)
{
lean_object* v_es_778_; lean_object* v___x_779_; size_t v___x_780_; size_t v___x_781_; lean_object* v_j_782_; lean_object* v___x_783_; 
v_es_778_ = lean_ctor_get(v_x_775_, 0);
v___x_779_ = lean_box(2);
v___x_780_ = ((size_t)31ULL);
v___x_781_ = lean_usize_land(v_x_776_, v___x_780_);
v_j_782_ = lean_usize_to_nat(v___x_781_);
v___x_783_ = lean_array_get_borrowed(v___x_779_, v_es_778_, v_j_782_);
lean_dec(v_j_782_);
switch(lean_obj_tag(v___x_783_))
{
case 0:
{
lean_object* v_key_784_; uint8_t v___x_785_; 
v_key_784_ = lean_ctor_get(v___x_783_, 0);
v___x_785_ = l_Lean_instBEqMVarId_beq(v_x_777_, v_key_784_);
return v___x_785_;
}
case 1:
{
lean_object* v_node_786_; size_t v___x_787_; size_t v___x_788_; 
v_node_786_ = lean_ctor_get(v___x_783_, 0);
v___x_787_ = ((size_t)5ULL);
v___x_788_ = lean_usize_shift_right(v_x_776_, v___x_787_);
v_x_775_ = v_node_786_;
v_x_776_ = v___x_788_;
goto _start;
}
case 2:
{
uint8_t v___x_790_; 
v___x_790_ = 0;
return v___x_790_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_791_; uint8_t v___x_792_; size_t v_i_793_; uint8_t v___x_794_; 
v_ks_791_ = lean_ctor_get(v_x_775_, 0);
v___x_792_ = 0;
v_i_793_ = ((size_t)0ULL);
v___x_794_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_ks_791_, v_x_777_, v___x_792_, v_i_793_);
return v___x_794_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_795_, lean_object* v_x_796_, lean_object* v_x_797_){
_start:
{
size_t v_x_8935__boxed_798_; uint8_t v_res_799_; lean_object* v_r_800_; 
v_x_8935__boxed_798_ = lean_unbox_usize(v_x_796_);
lean_dec(v_x_796_);
v_res_799_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_795_, v_x_8935__boxed_798_, v_x_797_);
lean_dec(v_x_797_);
lean_dec_ref(v_x_795_);
v_r_800_ = lean_box(v_res_799_);
return v_r_800_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(lean_object* v_x_801_, lean_object* v_x_802_){
_start:
{
uint64_t v___x_803_; size_t v___x_804_; uint8_t v___x_805_; 
v___x_803_ = l_Lean_instHashableMVarId_hash(v_x_802_);
v___x_804_ = lean_uint64_to_usize(v___x_803_);
v___x_805_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_801_, v___x_804_, v_x_802_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg___boxed(lean_object* v_x_806_, lean_object* v_x_807_){
_start:
{
uint8_t v_res_808_; lean_object* v_r_809_; 
v_res_808_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_x_806_, v_x_807_);
lean_dec(v_x_807_);
lean_dec_ref(v_x_806_);
v_r_809_ = lean_box(v_res_808_);
return v_r_809_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(lean_object* v_mvarId_810_, lean_object* v___y_811_){
_start:
{
lean_object* v___x_813_; lean_object* v_mctx_814_; lean_object* v_eAssignment_815_; uint8_t v___x_816_; lean_object* v___x_817_; lean_object* v___x_818_; 
v___x_813_ = lean_st_ref_get(v___y_811_);
v_mctx_814_ = lean_ctor_get(v___x_813_, 0);
lean_inc_ref(v_mctx_814_);
lean_dec(v___x_813_);
v_eAssignment_815_ = lean_ctor_get(v_mctx_814_, 8);
lean_inc_ref(v_eAssignment_815_);
lean_dec_ref(v_mctx_814_);
v___x_816_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_eAssignment_815_, v_mvarId_810_);
lean_dec_ref(v_eAssignment_815_);
v___x_817_ = lean_box(v___x_816_);
v___x_818_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_818_, 0, v___x_817_);
return v___x_818_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg___boxed(lean_object* v_mvarId_819_, lean_object* v___y_820_, lean_object* v___y_821_){
_start:
{
lean_object* v_res_822_; 
v_res_822_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_819_, v___y_820_);
lean_dec(v___y_820_);
lean_dec(v_mvarId_819_);
return v_res_822_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4(void){
_start:
{
lean_object* v___x_831_; lean_object* v___x_832_; lean_object* v___x_833_; 
v___x_831_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__3));
v___x_832_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__2));
v___x_833_ = l_Lean_mkConst(v___x_832_, v___x_831_);
return v___x_833_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8(void){
_start:
{
lean_object* v___x_839_; lean_object* v___x_840_; lean_object* v___x_841_; 
v___x_839_ = lean_box(0);
v___x_840_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__7));
v___x_841_ = l_Lean_mkConst(v___x_840_, v___x_839_);
return v___x_841_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_, lean_object* v_a_849_, lean_object* v_a_850_, lean_object* v_a_851_){
_start:
{
lean_object* v___x_853_; lean_object* v_mvarId_854_; lean_object* v___x_855_; lean_object* v_a_856_; lean_object* v___x_858_; uint8_t v_isShared_859_; uint8_t v_isSharedCheck_909_; 
v___x_853_ = lean_st_ref_get(v_a_842_);
v_mvarId_854_ = lean_ctor_get(v___x_853_, 1);
lean_inc(v_mvarId_854_);
lean_dec(v___x_853_);
v___x_855_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_854_, v_a_849_);
lean_dec(v_mvarId_854_);
v_a_856_ = lean_ctor_get(v___x_855_, 0);
v_isSharedCheck_909_ = !lean_is_exclusive(v___x_855_);
if (v_isSharedCheck_909_ == 0)
{
v___x_858_ = v___x_855_;
v_isShared_859_ = v_isSharedCheck_909_;
goto v_resetjp_857_;
}
else
{
lean_inc(v_a_856_);
lean_dec(v___x_855_);
v___x_858_ = lean_box(0);
v_isShared_859_ = v_isSharedCheck_909_;
goto v_resetjp_857_;
}
v_resetjp_857_:
{
uint8_t v___x_860_; 
v___x_860_ = lean_unbox(v_a_856_);
lean_dec(v_a_856_);
if (v___x_860_ == 0)
{
lean_object* v___x_861_; 
lean_del_object(v___x_858_);
v___x_861_ = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_846_);
if (lean_ptr_tag(v___x_861_) == 0)
{
lean_object* v_a_862_; lean_object* v___x_863_; 
v_a_862_ = lean_ctor_get(v___x_861_, 0);
lean_inc(v_a_862_);
lean_dec_ref_known(v___x_861_, 1);
v___x_863_ = l_Lean_Meta_Grind_mkEqFalseProof(v_a_862_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_);
if (lean_ptr_tag(v___x_863_) == 0)
{
lean_object* v_a_864_; lean_object* v___x_865_; 
v_a_864_ = lean_ctor_get(v___x_863_, 0);
lean_inc(v_a_864_);
lean_dec_ref_known(v___x_863_, 1);
v___x_865_ = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_846_);
if (lean_ptr_tag(v___x_865_) == 0)
{
lean_object* v_a_866_; lean_object* v___x_867_; 
v_a_866_ = lean_ctor_get(v___x_865_, 0);
lean_inc(v_a_866_);
lean_dec_ref_known(v___x_865_, 1);
v___x_867_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_846_);
if (lean_ptr_tag(v___x_867_) == 0)
{
lean_object* v_a_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; lean_object* v___x_872_; 
v_a_868_ = lean_ctor_get(v___x_867_, 0);
lean_inc(v_a_868_);
lean_dec_ref_known(v___x_867_, 1);
v___x_869_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4);
v___x_870_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8);
v___x_871_ = l_Lean_mkApp4(v___x_869_, v_a_866_, v_a_868_, v_a_864_, v___x_870_);
v___x_872_ = l_Lean_Meta_Grind_closeGoal(v___x_871_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_, v_a_849_, v_a_850_, v_a_851_);
return v___x_872_;
}
else
{
lean_object* v_a_873_; lean_object* v___x_875_; uint8_t v_isShared_876_; uint8_t v_isSharedCheck_880_; 
lean_dec(v_a_866_);
lean_dec(v_a_864_);
v_a_873_ = lean_ctor_get(v___x_867_, 0);
v_isSharedCheck_880_ = !lean_is_exclusive(v___x_867_);
if (v_isSharedCheck_880_ == 0)
{
v___x_875_ = v___x_867_;
v_isShared_876_ = v_isSharedCheck_880_;
goto v_resetjp_874_;
}
else
{
lean_inc(v_a_873_);
lean_dec(v___x_867_);
v___x_875_ = lean_box(0);
v_isShared_876_ = v_isSharedCheck_880_;
goto v_resetjp_874_;
}
v_resetjp_874_:
{
lean_object* v___x_878_; 
if (v_isShared_876_ == 0)
{
v___x_878_ = v___x_875_;
goto v_reusejp_877_;
}
else
{
lean_object* v_reuseFailAlloc_879_; 
v_reuseFailAlloc_879_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_879_, 0, v_a_873_);
v___x_878_ = v_reuseFailAlloc_879_;
goto v_reusejp_877_;
}
v_reusejp_877_:
{
return v___x_878_;
}
}
}
}
else
{
lean_object* v_a_881_; lean_object* v___x_883_; uint8_t v_isShared_884_; uint8_t v_isSharedCheck_888_; 
lean_dec(v_a_864_);
v_a_881_ = lean_ctor_get(v___x_865_, 0);
v_isSharedCheck_888_ = !lean_is_exclusive(v___x_865_);
if (v_isSharedCheck_888_ == 0)
{
v___x_883_ = v___x_865_;
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
else
{
lean_inc(v_a_881_);
lean_dec(v___x_865_);
v___x_883_ = lean_box(0);
v_isShared_884_ = v_isSharedCheck_888_;
goto v_resetjp_882_;
}
v_resetjp_882_:
{
lean_object* v___x_886_; 
if (v_isShared_884_ == 0)
{
v___x_886_ = v___x_883_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_887_; 
v_reuseFailAlloc_887_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_887_, 0, v_a_881_);
v___x_886_ = v_reuseFailAlloc_887_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
return v___x_886_;
}
}
}
}
else
{
lean_object* v_a_889_; lean_object* v___x_891_; uint8_t v_isShared_892_; uint8_t v_isSharedCheck_896_; 
v_a_889_ = lean_ctor_get(v___x_863_, 0);
v_isSharedCheck_896_ = !lean_is_exclusive(v___x_863_);
if (v_isSharedCheck_896_ == 0)
{
v___x_891_ = v___x_863_;
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
else
{
lean_inc(v_a_889_);
lean_dec(v___x_863_);
v___x_891_ = lean_box(0);
v_isShared_892_ = v_isSharedCheck_896_;
goto v_resetjp_890_;
}
v_resetjp_890_:
{
lean_object* v___x_894_; 
if (v_isShared_892_ == 0)
{
v___x_894_ = v___x_891_;
goto v_reusejp_893_;
}
else
{
lean_object* v_reuseFailAlloc_895_; 
v_reuseFailAlloc_895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_895_, 0, v_a_889_);
v___x_894_ = v_reuseFailAlloc_895_;
goto v_reusejp_893_;
}
v_reusejp_893_:
{
return v___x_894_;
}
}
}
}
else
{
lean_object* v_a_897_; lean_object* v___x_899_; uint8_t v_isShared_900_; uint8_t v_isSharedCheck_904_; 
v_a_897_ = lean_ctor_get(v___x_861_, 0);
v_isSharedCheck_904_ = !lean_is_exclusive(v___x_861_);
if (v_isSharedCheck_904_ == 0)
{
v___x_899_ = v___x_861_;
v_isShared_900_ = v_isSharedCheck_904_;
goto v_resetjp_898_;
}
else
{
lean_inc(v_a_897_);
lean_dec(v___x_861_);
v___x_899_ = lean_box(0);
v_isShared_900_ = v_isSharedCheck_904_;
goto v_resetjp_898_;
}
v_resetjp_898_:
{
lean_object* v___x_902_; 
if (v_isShared_900_ == 0)
{
v___x_902_ = v___x_899_;
goto v_reusejp_901_;
}
else
{
lean_object* v_reuseFailAlloc_903_; 
v_reuseFailAlloc_903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_903_, 0, v_a_897_);
v___x_902_ = v_reuseFailAlloc_903_;
goto v_reusejp_901_;
}
v_reusejp_901_:
{
return v___x_902_;
}
}
}
}
else
{
lean_object* v___x_905_; lean_object* v___x_907_; 
v___x_905_ = lean_box(0);
if (v_isShared_859_ == 0)
{
lean_ctor_set(v___x_858_, 0, v___x_905_);
v___x_907_ = v___x_858_;
goto v_reusejp_906_;
}
else
{
lean_object* v_reuseFailAlloc_908_; 
v_reuseFailAlloc_908_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_908_, 0, v___x_905_);
v___x_907_ = v_reuseFailAlloc_908_;
goto v_reusejp_906_;
}
v_reusejp_906_:
{
return v___x_907_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___boxed(lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_, lean_object* v_a_918_, lean_object* v_a_919_, lean_object* v_a_920_){
_start:
{
lean_object* v_res_921_; 
v_res_921_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_, v_a_917_, v_a_918_, v_a_919_);
lean_dec(v_a_919_);
lean_dec_ref(v_a_918_);
lean_dec(v_a_917_);
lean_dec_ref(v_a_916_);
lean_dec(v_a_915_);
lean_dec_ref(v_a_914_);
lean_dec(v_a_913_);
lean_dec_ref(v_a_912_);
lean_dec(v_a_911_);
lean_dec(v_a_910_);
return v_res_921_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0(lean_object* v_mvarId_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_, lean_object* v___y_931_, lean_object* v___y_932_){
_start:
{
lean_object* v___x_934_; 
v___x_934_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_922_, v___y_930_);
return v___x_934_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___boxed(lean_object* v_mvarId_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_){
_start:
{
lean_object* v_res_947_; 
v_res_947_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0(v_mvarId_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
lean_dec_ref(v___y_940_);
lean_dec(v___y_939_);
lean_dec_ref(v___y_938_);
lean_dec(v___y_937_);
lean_dec(v___y_936_);
lean_dec(v_mvarId_935_);
return v_res_947_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0(lean_object* v_00_u03b2_948_, lean_object* v_x_949_, lean_object* v_x_950_){
_start:
{
uint8_t v___x_951_; 
v___x_951_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_x_949_, v_x_950_);
return v___x_951_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___boxed(lean_object* v_00_u03b2_952_, lean_object* v_x_953_, lean_object* v_x_954_){
_start:
{
uint8_t v_res_955_; lean_object* v_r_956_; 
v_res_955_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0(v_00_u03b2_952_, v_x_953_, v_x_954_);
lean_dec(v_x_954_);
lean_dec_ref(v_x_953_);
v_r_956_ = lean_box(v_res_955_);
return v_r_956_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_957_, lean_object* v_x_958_, size_t v_x_959_, lean_object* v_x_960_){
_start:
{
uint8_t v___x_961_; 
v___x_961_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_958_, v_x_959_, v_x_960_);
return v___x_961_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_962_, lean_object* v_x_963_, lean_object* v_x_964_, lean_object* v_x_965_){
_start:
{
size_t v_x_9218__boxed_966_; uint8_t v_res_967_; lean_object* v_r_968_; 
v_x_9218__boxed_966_ = lean_unbox_usize(v_x_964_);
lean_dec(v_x_964_);
v_res_967_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1(v_00_u03b2_962_, v_x_963_, v_x_9218__boxed_966_, v_x_965_);
lean_dec(v_x_965_);
lean_dec_ref(v_x_963_);
v_r_968_ = lean_box(v_res_967_);
return v_r_968_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_969_, lean_object* v_keys_970_, lean_object* v_vals_971_, lean_object* v_heq_972_, lean_object* v_k_973_, uint8_t v_miss_974_, size_t v_i_975_){
_start:
{
uint8_t v___x_976_; 
v___x_976_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_970_, v_k_973_, v_miss_974_, v_i_975_);
return v___x_976_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_977_, lean_object* v_keys_978_, lean_object* v_vals_979_, lean_object* v_heq_980_, lean_object* v_k_981_, lean_object* v_miss_982_, lean_object* v_i_983_){
_start:
{
uint8_t v_miss_boxed_984_; size_t v_i_boxed_985_; uint8_t v_res_986_; lean_object* v_r_987_; 
v_miss_boxed_984_ = lean_unbox(v_miss_982_);
v_i_boxed_985_ = lean_unbox_usize(v_i_983_);
lean_dec(v_i_983_);
v_res_986_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_977_, v_keys_978_, v_vals_979_, v_heq_980_, v_k_981_, v_miss_boxed_984_, v_i_boxed_985_);
lean_dec(v_k_981_);
lean_dec_ref(v_vals_979_);
lean_dec_ref(v_keys_978_);
v_r_987_ = lean_box(v_res_986_);
return v_r_987_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2(void){
_start:
{
lean_object* v___x_991_; lean_object* v___x_992_; lean_object* v___x_993_; 
v___x_991_ = lean_box(0);
v___x_992_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__1));
v___x_993_ = l_Lean_mkConst(v___x_992_, v___x_991_);
return v___x_993_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(lean_object* v_lhs_994_, lean_object* v_rhs_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_, lean_object* v_a_999_, lean_object* v_a_1000_, lean_object* v_a_1001_, lean_object* v_a_1002_, lean_object* v_a_1003_, lean_object* v_a_1004_, lean_object* v_a_1005_){
_start:
{
lean_object* v___x_1007_; 
lean_inc_ref(v_rhs_995_);
lean_inc_ref(v_lhs_994_);
v___x_1007_ = l_Lean_Meta_mkEq(v_lhs_994_, v_rhs_995_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_);
if (lean_ptr_tag(v___x_1007_) == 0)
{
lean_object* v_a_1008_; lean_object* v___x_1009_; 
v_a_1008_ = lean_ctor_get(v___x_1007_, 0);
lean_inc(v_a_1008_);
lean_dec_ref_known(v___x_1007_, 1);
v___x_1009_ = lean_grind_mk_eq_proof(v_lhs_994_, v_rhs_995_, v_a_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_);
if (lean_ptr_tag(v___x_1009_) == 0)
{
lean_object* v_a_1010_; lean_object* v___x_1011_; 
v_a_1010_ = lean_ctor_get(v___x_1009_, 0);
lean_inc(v_a_1010_);
lean_dec_ref_known(v___x_1009_, 1);
lean_inc(v_a_1008_);
v___x_1011_ = l_Lean_Meta_mkDecide(v_a_1008_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_);
if (lean_ptr_tag(v___x_1011_) == 0)
{
lean_object* v_a_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; 
v_a_1012_ = lean_ctor_get(v___x_1011_, 0);
lean_inc(v_a_1012_);
lean_dec_ref_known(v___x_1011_, 1);
v___x_1013_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2);
v___x_1014_ = l_Lean_Expr_appArg_x21(v_a_1012_);
lean_dec(v_a_1012_);
v___x_1015_ = l_Lean_eagerReflBoolFalse;
lean_inc(v_a_1008_);
v___x_1016_ = l_Lean_mkApp3(v___x_1013_, v_a_1008_, v___x_1014_, v___x_1015_);
v___x_1017_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_1000_);
if (lean_ptr_tag(v___x_1017_) == 0)
{
lean_object* v_a_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; 
v_a_1018_ = lean_ctor_get(v___x_1017_, 0);
lean_inc(v_a_1018_);
lean_dec_ref_known(v___x_1017_, 1);
v___x_1019_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4);
v___x_1020_ = l_Lean_mkApp4(v___x_1019_, v_a_1008_, v_a_1018_, v___x_1016_, v_a_1010_);
v___x_1021_ = l_Lean_Meta_Grind_closeGoal(v___x_1020_, v_a_996_, v_a_997_, v_a_998_, v_a_999_, v_a_1000_, v_a_1001_, v_a_1002_, v_a_1003_, v_a_1004_, v_a_1005_);
return v___x_1021_;
}
else
{
lean_object* v_a_1022_; lean_object* v___x_1024_; uint8_t v_isShared_1025_; uint8_t v_isSharedCheck_1029_; 
lean_dec_ref(v___x_1016_);
lean_dec(v_a_1010_);
lean_dec(v_a_1008_);
v_a_1022_ = lean_ctor_get(v___x_1017_, 0);
v_isSharedCheck_1029_ = !lean_is_exclusive(v___x_1017_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_1024_ = v___x_1017_;
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
else
{
lean_inc(v_a_1022_);
lean_dec(v___x_1017_);
v___x_1024_ = lean_box(0);
v_isShared_1025_ = v_isSharedCheck_1029_;
goto v_resetjp_1023_;
}
v_resetjp_1023_:
{
lean_object* v___x_1027_; 
if (v_isShared_1025_ == 0)
{
v___x_1027_ = v___x_1024_;
goto v_reusejp_1026_;
}
else
{
lean_object* v_reuseFailAlloc_1028_; 
v_reuseFailAlloc_1028_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1028_, 0, v_a_1022_);
v___x_1027_ = v_reuseFailAlloc_1028_;
goto v_reusejp_1026_;
}
v_reusejp_1026_:
{
return v___x_1027_;
}
}
}
}
else
{
lean_object* v_a_1030_; lean_object* v___x_1032_; uint8_t v_isShared_1033_; uint8_t v_isSharedCheck_1037_; 
lean_dec(v_a_1010_);
lean_dec(v_a_1008_);
v_a_1030_ = lean_ctor_get(v___x_1011_, 0);
v_isSharedCheck_1037_ = !lean_is_exclusive(v___x_1011_);
if (v_isSharedCheck_1037_ == 0)
{
v___x_1032_ = v___x_1011_;
v_isShared_1033_ = v_isSharedCheck_1037_;
goto v_resetjp_1031_;
}
else
{
lean_inc(v_a_1030_);
lean_dec(v___x_1011_);
v___x_1032_ = lean_box(0);
v_isShared_1033_ = v_isSharedCheck_1037_;
goto v_resetjp_1031_;
}
v_resetjp_1031_:
{
lean_object* v___x_1035_; 
if (v_isShared_1033_ == 0)
{
v___x_1035_ = v___x_1032_;
goto v_reusejp_1034_;
}
else
{
lean_object* v_reuseFailAlloc_1036_; 
v_reuseFailAlloc_1036_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1036_, 0, v_a_1030_);
v___x_1035_ = v_reuseFailAlloc_1036_;
goto v_reusejp_1034_;
}
v_reusejp_1034_:
{
return v___x_1035_;
}
}
}
}
else
{
lean_object* v_a_1038_; lean_object* v___x_1040_; uint8_t v_isShared_1041_; uint8_t v_isSharedCheck_1045_; 
lean_dec(v_a_1008_);
v_a_1038_ = lean_ctor_get(v___x_1009_, 0);
v_isSharedCheck_1045_ = !lean_is_exclusive(v___x_1009_);
if (v_isSharedCheck_1045_ == 0)
{
v___x_1040_ = v___x_1009_;
v_isShared_1041_ = v_isSharedCheck_1045_;
goto v_resetjp_1039_;
}
else
{
lean_inc(v_a_1038_);
lean_dec(v___x_1009_);
v___x_1040_ = lean_box(0);
v_isShared_1041_ = v_isSharedCheck_1045_;
goto v_resetjp_1039_;
}
v_resetjp_1039_:
{
lean_object* v___x_1043_; 
if (v_isShared_1041_ == 0)
{
v___x_1043_ = v___x_1040_;
goto v_reusejp_1042_;
}
else
{
lean_object* v_reuseFailAlloc_1044_; 
v_reuseFailAlloc_1044_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1044_, 0, v_a_1038_);
v___x_1043_ = v_reuseFailAlloc_1044_;
goto v_reusejp_1042_;
}
v_reusejp_1042_:
{
return v___x_1043_;
}
}
}
}
else
{
lean_object* v_a_1046_; lean_object* v___x_1048_; uint8_t v_isShared_1049_; uint8_t v_isSharedCheck_1053_; 
lean_dec_ref(v_rhs_995_);
lean_dec_ref(v_lhs_994_);
v_a_1046_ = lean_ctor_get(v___x_1007_, 0);
v_isSharedCheck_1053_ = !lean_is_exclusive(v___x_1007_);
if (v_isSharedCheck_1053_ == 0)
{
v___x_1048_ = v___x_1007_;
v_isShared_1049_ = v_isSharedCheck_1053_;
goto v_resetjp_1047_;
}
else
{
lean_inc(v_a_1046_);
lean_dec(v___x_1007_);
v___x_1048_ = lean_box(0);
v_isShared_1049_ = v_isSharedCheck_1053_;
goto v_resetjp_1047_;
}
v_resetjp_1047_:
{
lean_object* v___x_1051_; 
if (v_isShared_1049_ == 0)
{
v___x_1051_ = v___x_1048_;
goto v_reusejp_1050_;
}
else
{
lean_object* v_reuseFailAlloc_1052_; 
v_reuseFailAlloc_1052_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1052_, 0, v_a_1046_);
v___x_1051_ = v_reuseFailAlloc_1052_;
goto v_reusejp_1050_;
}
v_reusejp_1050_:
{
return v___x_1051_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___boxed(lean_object* v_lhs_1054_, lean_object* v_rhs_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_, lean_object* v_a_1060_, lean_object* v_a_1061_, lean_object* v_a_1062_, lean_object* v_a_1063_, lean_object* v_a_1064_, lean_object* v_a_1065_, lean_object* v_a_1066_){
_start:
{
lean_object* v_res_1067_; 
v_res_1067_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(v_lhs_1054_, v_rhs_1055_, v_a_1056_, v_a_1057_, v_a_1058_, v_a_1059_, v_a_1060_, v_a_1061_, v_a_1062_, v_a_1063_, v_a_1064_, v_a_1065_);
lean_dec(v_a_1065_);
lean_dec_ref(v_a_1064_);
lean_dec(v_a_1063_);
lean_dec_ref(v_a_1062_);
lean_dec(v_a_1061_);
lean_dec_ref(v_a_1060_);
lean_dec(v_a_1059_);
lean_dec_ref(v_a_1058_);
lean_dec(v_a_1057_);
lean_dec(v_a_1056_);
return v_res_1067_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(lean_object* v___x_1068_, lean_object* v_as_x27_1069_, lean_object* v_b_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_){
_start:
{
if (!lean_is_scalar(v_as_x27_1069_))
{
lean_object* v_head_1083_; lean_object* v_tail_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; 
v_head_1083_ = lean_ctor_get(v_as_x27_1069_, 0);
v_tail_1084_ = lean_ctor_get(v_as_x27_1069_, 1);
v___x_1085_ = lean_box(0);
v___x_1086_ = lean_st_ref_get(v___y_1071_);
lean_inc(v_head_1083_);
v___x_1087_ = l_Lean_Meta_Grind_Goal_getENode(v___x_1086_, v_head_1083_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
lean_dec(v___x_1086_);
if (lean_ptr_tag(v___x_1087_) == 0)
{
lean_object* v_a_1088_; lean_object* v_self_1089_; lean_object* v_next_1090_; lean_object* v_root_1091_; lean_object* v_congr_1092_; lean_object* v_target_x3f_1093_; lean_object* v_proof_x3f_1094_; uint8_t v_flipped_1095_; lean_object* v_size_1096_; uint8_t v_interpreted_1097_; uint8_t v_ctor_1098_; uint8_t v_hasLambdas_1099_; uint8_t v_heqProofs_1100_; lean_object* v_idx_1101_; lean_object* v_generation_1102_; lean_object* v_mt_1103_; lean_object* v_sTerms_1104_; uint8_t v_funCC_1105_; lean_object* v_ematchDiagSource_1106_; lean_object* v___x_1108_; uint8_t v_isShared_1109_; uint8_t v_isSharedCheck_1118_; 
v_a_1088_ = lean_ctor_get(v___x_1087_, 0);
lean_inc(v_a_1088_);
lean_dec_ref_known(v___x_1087_, 1);
v_self_1089_ = lean_ctor_get(v_a_1088_, 0);
v_next_1090_ = lean_ctor_get(v_a_1088_, 1);
v_root_1091_ = lean_ctor_get(v_a_1088_, 2);
v_congr_1092_ = lean_ctor_get(v_a_1088_, 3);
v_target_x3f_1093_ = lean_ctor_get(v_a_1088_, 4);
v_proof_x3f_1094_ = lean_ctor_get(v_a_1088_, 5);
v_flipped_1095_ = lean_ctor_get_uint8(v_a_1088_, sizeof(void*)*12);
v_size_1096_ = lean_ctor_get(v_a_1088_, 6);
v_interpreted_1097_ = lean_ctor_get_uint8(v_a_1088_, sizeof(void*)*12 + 1);
v_ctor_1098_ = lean_ctor_get_uint8(v_a_1088_, sizeof(void*)*12 + 2);
v_hasLambdas_1099_ = lean_ctor_get_uint8(v_a_1088_, sizeof(void*)*12 + 3);
v_heqProofs_1100_ = lean_ctor_get_uint8(v_a_1088_, sizeof(void*)*12 + 4);
v_idx_1101_ = lean_ctor_get(v_a_1088_, 7);
v_generation_1102_ = lean_ctor_get(v_a_1088_, 8);
v_mt_1103_ = lean_ctor_get(v_a_1088_, 9);
v_sTerms_1104_ = lean_ctor_get(v_a_1088_, 10);
v_funCC_1105_ = lean_ctor_get_uint8(v_a_1088_, sizeof(void*)*12 + 5);
v_ematchDiagSource_1106_ = lean_ctor_get(v_a_1088_, 11);
v_isSharedCheck_1118_ = !lean_is_exclusive(v_a_1088_);
if (v_isSharedCheck_1118_ == 0)
{
v___x_1108_ = v_a_1088_;
v_isShared_1109_ = v_isSharedCheck_1118_;
goto v_resetjp_1107_;
}
else
{
lean_inc(v_ematchDiagSource_1106_);
lean_inc(v_sTerms_1104_);
lean_inc(v_mt_1103_);
lean_inc(v_generation_1102_);
lean_inc(v_idx_1101_);
lean_inc(v_size_1096_);
lean_inc(v_proof_x3f_1094_);
lean_inc(v_target_x3f_1093_);
lean_inc(v_congr_1092_);
lean_inc(v_root_1091_);
lean_inc(v_next_1090_);
lean_inc(v_self_1089_);
lean_dec(v_a_1088_);
v___x_1108_ = lean_box(0);
v_isShared_1109_ = v_isSharedCheck_1118_;
goto v_resetjp_1107_;
}
v_resetjp_1107_:
{
uint8_t v___x_1110_; 
v___x_1110_ = lean_nat_dec_lt(v_mt_1103_, v___x_1068_);
lean_dec(v_mt_1103_);
if (v___x_1110_ == 0)
{
lean_del_object(v___x_1108_);
lean_dec(v_ematchDiagSource_1106_);
lean_dec(v_sTerms_1104_);
lean_dec(v_generation_1102_);
lean_dec(v_idx_1101_);
lean_dec(v_size_1096_);
lean_dec(v_proof_x3f_1094_);
lean_dec(v_target_x3f_1093_);
lean_dec_ref(v_congr_1092_);
lean_dec_ref(v_root_1091_);
lean_dec_ref(v_next_1090_);
lean_dec_ref(v_self_1089_);
v_as_x27_1069_ = v_tail_1084_;
v_b_1070_ = v___x_1085_;
goto _start;
}
else
{
lean_object* v___x_1113_; 
lean_inc(v___x_1068_);
if (v_isShared_1109_ == 0)
{
lean_ctor_set(v___x_1108_, 9, v___x_1068_);
v___x_1113_ = v___x_1108_;
goto v_reusejp_1112_;
}
else
{
lean_object* v_reuseFailAlloc_1117_; 
v_reuseFailAlloc_1117_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_1117_, 0, v_self_1089_);
lean_ctor_set(v_reuseFailAlloc_1117_, 1, v_next_1090_);
lean_ctor_set(v_reuseFailAlloc_1117_, 2, v_root_1091_);
lean_ctor_set(v_reuseFailAlloc_1117_, 3, v_congr_1092_);
lean_ctor_set(v_reuseFailAlloc_1117_, 4, v_target_x3f_1093_);
lean_ctor_set(v_reuseFailAlloc_1117_, 5, v_proof_x3f_1094_);
lean_ctor_set(v_reuseFailAlloc_1117_, 6, v_size_1096_);
lean_ctor_set(v_reuseFailAlloc_1117_, 7, v_idx_1101_);
lean_ctor_set(v_reuseFailAlloc_1117_, 8, v_generation_1102_);
lean_ctor_set(v_reuseFailAlloc_1117_, 9, v___x_1068_);
lean_ctor_set(v_reuseFailAlloc_1117_, 10, v_sTerms_1104_);
lean_ctor_set(v_reuseFailAlloc_1117_, 11, v_ematchDiagSource_1106_);
lean_ctor_set_uint8(v_reuseFailAlloc_1117_, sizeof(void*)*12, v_flipped_1095_);
lean_ctor_set_uint8(v_reuseFailAlloc_1117_, sizeof(void*)*12 + 1, v_interpreted_1097_);
lean_ctor_set_uint8(v_reuseFailAlloc_1117_, sizeof(void*)*12 + 2, v_ctor_1098_);
lean_ctor_set_uint8(v_reuseFailAlloc_1117_, sizeof(void*)*12 + 3, v_hasLambdas_1099_);
lean_ctor_set_uint8(v_reuseFailAlloc_1117_, sizeof(void*)*12 + 4, v_heqProofs_1100_);
lean_ctor_set_uint8(v_reuseFailAlloc_1117_, sizeof(void*)*12 + 5, v_funCC_1105_);
v___x_1113_ = v_reuseFailAlloc_1117_;
goto v_reusejp_1112_;
}
v_reusejp_1112_:
{
lean_object* v___x_1114_; 
lean_inc(v_head_1083_);
v___x_1114_ = l_Lean_Meta_Grind_setENode___redArg(v_head_1083_, v___x_1113_, v___y_1071_);
if (lean_ptr_tag(v___x_1114_) == 0)
{
lean_object* v___x_1115_; 
lean_dec_ref_known(v___x_1114_, 1);
v___x_1115_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v_head_1083_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_, v___y_1078_, v___y_1079_, v___y_1080_);
if (lean_ptr_tag(v___x_1115_) == 0)
{
lean_dec_ref_known(v___x_1115_, 1);
v_as_x27_1069_ = v_tail_1084_;
v_b_1070_ = v___x_1085_;
goto _start;
}
else
{
lean_dec(v___x_1068_);
return v___x_1115_;
}
}
else
{
lean_dec(v___x_1068_);
return v___x_1114_;
}
}
}
}
}
else
{
lean_object* v_a_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1126_; 
lean_dec(v___x_1068_);
v_a_1119_ = lean_ctor_get(v___x_1087_, 0);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1087_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1121_ = v___x_1087_;
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_a_1119_);
lean_dec(v___x_1087_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
if (v_isShared_1122_ == 0)
{
v___x_1124_ = v___x_1121_;
goto v_reusejp_1123_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v_a_1119_);
v___x_1124_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1123_;
}
v_reusejp_1123_:
{
return v___x_1124_;
}
}
}
}
else
{
lean_object* v___x_1082_; 
lean_dec(v___x_1068_);
v___x_1082_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1082_, 0, v_b_1070_);
return v___x_1082_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(lean_object* v_root_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_, lean_object* v_a_1131_, lean_object* v_a_1132_, lean_object* v_a_1133_, lean_object* v_a_1134_, lean_object* v_a_1135_, lean_object* v_a_1136_, lean_object* v_a_1137_){
_start:
{
lean_object* v___x_1139_; lean_object* v_toGoalState_1140_; lean_object* v_ematch_1141_; lean_object* v_gmt_1142_; lean_object* v___x_1143_; 
v___x_1139_ = lean_st_ref_get(v_a_1128_);
v_toGoalState_1140_ = lean_ctor_get(v___x_1139_, 0);
lean_inc_ref(v_toGoalState_1140_);
lean_dec(v___x_1139_);
v_ematch_1141_ = lean_ctor_get(v_toGoalState_1140_, 14);
lean_inc_ref(v_ematch_1141_);
lean_dec_ref(v_toGoalState_1140_);
v_gmt_1142_ = lean_ctor_get(v_ematch_1141_, 1);
lean_inc(v_gmt_1142_);
lean_dec_ref(v_ematch_1141_);
v___x_1143_ = l_Lean_Meta_Grind_getParents___redArg(v_root_1127_, v_a_1128_);
if (lean_ptr_tag(v___x_1143_) == 0)
{
lean_object* v_a_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; 
v_a_1144_ = lean_ctor_get(v___x_1143_, 0);
lean_inc(v_a_1144_);
lean_dec_ref_known(v___x_1143_, 1);
v___x_1145_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1144_);
lean_dec(v_a_1144_);
v___x_1146_ = lean_box(0);
v___x_1147_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v_gmt_1142_, v___x_1145_, v___x_1146_, v_a_1128_, v_a_1129_, v_a_1130_, v_a_1131_, v_a_1132_, v_a_1133_, v_a_1134_, v_a_1135_, v_a_1136_, v_a_1137_);
lean_dec(v___x_1145_);
if (lean_ptr_tag(v___x_1147_) == 0)
{
lean_object* v___x_1149_; uint8_t v_isShared_1150_; uint8_t v_isSharedCheck_1154_; 
v_isSharedCheck_1154_ = !lean_is_exclusive(v___x_1147_);
if (v_isSharedCheck_1154_ == 0)
{
lean_object* v_unused_1155_; 
v_unused_1155_ = lean_ctor_get(v___x_1147_, 0);
lean_dec(v_unused_1155_);
v___x_1149_ = v___x_1147_;
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
else
{
lean_dec(v___x_1147_);
v___x_1149_ = lean_box(0);
v_isShared_1150_ = v_isSharedCheck_1154_;
goto v_resetjp_1148_;
}
v_resetjp_1148_:
{
lean_object* v___x_1152_; 
if (v_isShared_1150_ == 0)
{
lean_ctor_set(v___x_1149_, 0, v___x_1146_);
v___x_1152_ = v___x_1149_;
goto v_reusejp_1151_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v___x_1146_);
v___x_1152_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1151_;
}
v_reusejp_1151_:
{
return v___x_1152_;
}
}
}
else
{
return v___x_1147_;
}
}
else
{
lean_object* v_a_1156_; lean_object* v___x_1158_; uint8_t v_isShared_1159_; uint8_t v_isSharedCheck_1163_; 
lean_dec(v_gmt_1142_);
v_a_1156_ = lean_ctor_get(v___x_1143_, 0);
v_isSharedCheck_1163_ = !lean_is_exclusive(v___x_1143_);
if (v_isSharedCheck_1163_ == 0)
{
v___x_1158_ = v___x_1143_;
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
else
{
lean_inc(v_a_1156_);
lean_dec(v___x_1143_);
v___x_1158_ = lean_box(0);
v_isShared_1159_ = v_isSharedCheck_1163_;
goto v_resetjp_1157_;
}
v_resetjp_1157_:
{
lean_object* v___x_1161_; 
if (v_isShared_1159_ == 0)
{
v___x_1161_ = v___x_1158_;
goto v_reusejp_1160_;
}
else
{
lean_object* v_reuseFailAlloc_1162_; 
v_reuseFailAlloc_1162_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1162_, 0, v_a_1156_);
v___x_1161_ = v_reuseFailAlloc_1162_;
goto v_reusejp_1160_;
}
v_reusejp_1160_:
{
return v___x_1161_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT___boxed(lean_object* v_root_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_, lean_object* v_a_1169_, lean_object* v_a_1170_, lean_object* v_a_1171_, lean_object* v_a_1172_, lean_object* v_a_1173_, lean_object* v_a_1174_, lean_object* v_a_1175_){
_start:
{
lean_object* v_res_1176_; 
v_res_1176_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v_root_1164_, v_a_1165_, v_a_1166_, v_a_1167_, v_a_1168_, v_a_1169_, v_a_1170_, v_a_1171_, v_a_1172_, v_a_1173_, v_a_1174_);
lean_dec(v_a_1174_);
lean_dec_ref(v_a_1173_);
lean_dec(v_a_1172_);
lean_dec_ref(v_a_1171_);
lean_dec(v_a_1170_);
lean_dec_ref(v_a_1169_);
lean_dec(v_a_1168_);
lean_dec_ref(v_a_1167_);
lean_dec(v_a_1166_);
lean_dec(v_a_1165_);
lean_dec_ref(v_root_1164_);
return v_res_1176_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg___boxed(lean_object* v___x_1177_, lean_object* v_as_x27_1178_, lean_object* v_b_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_, lean_object* v___y_1185_, lean_object* v___y_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_){
_start:
{
lean_object* v_res_1191_; 
v_res_1191_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v___x_1177_, v_as_x27_1178_, v_b_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_, v___y_1184_, v___y_1185_, v___y_1186_, v___y_1187_, v___y_1188_, v___y_1189_);
lean_dec(v___y_1189_);
lean_dec_ref(v___y_1188_);
lean_dec(v___y_1187_);
lean_dec_ref(v___y_1186_);
lean_dec(v___y_1185_);
lean_dec_ref(v___y_1184_);
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec(v___y_1180_);
lean_dec(v_as_x27_1178_);
return v_res_1191_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0(lean_object* v___x_1192_, lean_object* v_as_1193_, lean_object* v_as_x27_1194_, lean_object* v_b_1195_, lean_object* v_a_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_, lean_object* v___y_1205_, lean_object* v___y_1206_){
_start:
{
lean_object* v___x_1208_; 
v___x_1208_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v___x_1192_, v_as_x27_1194_, v_b_1195_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_, v___y_1205_, v___y_1206_);
return v___x_1208_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___boxed(lean_object* v___x_1209_, lean_object* v_as_1210_, lean_object* v_as_x27_1211_, lean_object* v_b_1212_, lean_object* v_a_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_){
_start:
{
lean_object* v_res_1225_; 
v_res_1225_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0(v___x_1209_, v_as_1210_, v_as_x27_1211_, v_b_1212_, v_a_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_);
lean_dec(v___y_1223_);
lean_dec_ref(v___y_1222_);
lean_dec(v___y_1221_);
lean_dec_ref(v___y_1220_);
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec(v___y_1214_);
lean_dec(v_as_x27_1211_);
lean_dec(v_as_1210_);
return v_res_1225_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(lean_object* v_a_1226_, lean_object* v_a_1227_){
_start:
{
if (!lean_is_scalar(v_a_1226_))
{
lean_object* v_head_1229_; lean_object* v_tail_1230_; lean_object* v___x_1232_; uint8_t v_isShared_1233_; uint8_t v_isSharedCheck_1239_; 
v_head_1229_ = lean_ctor_get(v_a_1226_, 0);
v_tail_1230_ = lean_ctor_get(v_a_1226_, 1);
v_isSharedCheck_1239_ = !lean_is_exclusive(v_a_1226_);
if (v_isSharedCheck_1239_ == 0)
{
v___x_1232_ = v_a_1226_;
v_isShared_1233_ = v_isSharedCheck_1239_;
goto v_resetjp_1231_;
}
else
{
lean_inc(v_tail_1230_);
lean_inc(v_head_1229_);
lean_dec(v_a_1226_);
v___x_1232_ = lean_box(0);
v_isShared_1233_ = v_isSharedCheck_1239_;
goto v_resetjp_1231_;
}
v_resetjp_1231_:
{
lean_object* v___x_1234_; lean_object* v___x_1236_; 
v___x_1234_ = l_Lean_MessageData_ofExpr(v_head_1229_);
if (v_isShared_1233_ == 0)
{
lean_ctor_set(v___x_1232_, 1, v_a_1227_);
lean_ctor_set(v___x_1232_, 0, v___x_1234_);
v___x_1236_ = v___x_1232_;
goto v_reusejp_1235_;
}
else
{
lean_object* v_reuseFailAlloc_1238_; 
v_reuseFailAlloc_1238_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1238_, 0, v___x_1234_);
lean_ctor_set(v_reuseFailAlloc_1238_, 1, v_a_1227_);
v___x_1236_ = v_reuseFailAlloc_1238_;
goto v_reusejp_1235_;
}
v_reusejp_1235_:
{
v_a_1226_ = v_tail_1230_;
v_a_1227_ = v___x_1236_;
goto _start;
}
}
}
else
{
lean_object* v___x_1228_; 
v___x_1228_ = l_List_reverse___redArg(v_a_1227_);
return v___x_1228_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(lean_object* v_snd_1240_, lean_object* v_a_1241_, lean_object* v_fst_1242_, lean_object* v_a_1243_, lean_object* v_lams_1244_, lean_object* v_____r_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_){
_start:
{
lean_object* v___x_1294_; 
v___x_1294_ = l_Lean_Meta_Grind_isEqv___redArg(v_snd_1240_, v_a_1243_, v___y_1246_);
if (lean_ptr_tag(v___x_1294_) == 0)
{
lean_object* v_a_1295_; uint8_t v___x_1296_; 
v_a_1295_ = lean_ctor_get(v___x_1294_, 0);
lean_inc(v_a_1295_);
lean_dec_ref_known(v___x_1294_, 1);
v___x_1296_ = lean_unbox(v_a_1295_);
lean_dec(v_a_1295_);
if (v___x_1296_ == 0)
{
goto v___jp_1257_;
}
else
{
lean_object* v___x_1297_; lean_object* v___x_1298_; 
lean_inc(v_fst_1242_);
v___x_1297_ = l_Array_reverse___redArg(v_fst_1242_);
lean_inc(v_snd_1240_);
v___x_1298_ = l_Lean_Meta_Grind_propagateBetaEqs(v_lams_1244_, v_snd_1240_, v___x_1297_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_);
if (lean_ptr_tag(v___x_1298_) == 0)
{
lean_dec_ref_known(v___x_1298_, 1);
goto v___jp_1257_;
}
else
{
lean_object* v_a_1299_; lean_object* v___x_1301_; uint8_t v_isShared_1302_; uint8_t v_isSharedCheck_1306_; 
lean_dec(v_fst_1242_);
lean_dec(v_snd_1240_);
v_a_1299_ = lean_ctor_get(v___x_1298_, 0);
v_isSharedCheck_1306_ = !lean_is_exclusive(v___x_1298_);
if (v_isSharedCheck_1306_ == 0)
{
v___x_1301_ = v___x_1298_;
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
else
{
lean_inc(v_a_1299_);
lean_dec(v___x_1298_);
v___x_1301_ = lean_box(0);
v_isShared_1302_ = v_isSharedCheck_1306_;
goto v_resetjp_1300_;
}
v_resetjp_1300_:
{
lean_object* v___x_1304_; 
if (v_isShared_1302_ == 0)
{
v___x_1304_ = v___x_1301_;
goto v_reusejp_1303_;
}
else
{
lean_object* v_reuseFailAlloc_1305_; 
v_reuseFailAlloc_1305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1305_, 0, v_a_1299_);
v___x_1304_ = v_reuseFailAlloc_1305_;
goto v_reusejp_1303_;
}
v_reusejp_1303_:
{
return v___x_1304_;
}
}
}
}
}
else
{
lean_object* v_a_1307_; lean_object* v___x_1309_; uint8_t v_isShared_1310_; uint8_t v_isSharedCheck_1314_; 
lean_dec(v_fst_1242_);
lean_dec(v_snd_1240_);
v_a_1307_ = lean_ctor_get(v___x_1294_, 0);
v_isSharedCheck_1314_ = !lean_is_exclusive(v___x_1294_);
if (v_isSharedCheck_1314_ == 0)
{
v___x_1309_ = v___x_1294_;
v_isShared_1310_ = v_isSharedCheck_1314_;
goto v_resetjp_1308_;
}
else
{
lean_inc(v_a_1307_);
lean_dec(v___x_1294_);
v___x_1309_ = lean_box(0);
v_isShared_1310_ = v_isSharedCheck_1314_;
goto v_resetjp_1308_;
}
v_resetjp_1308_:
{
lean_object* v___x_1312_; 
if (v_isShared_1310_ == 0)
{
v___x_1312_ = v___x_1309_;
goto v_reusejp_1311_;
}
else
{
lean_object* v_reuseFailAlloc_1313_; 
v_reuseFailAlloc_1313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1313_, 0, v_a_1307_);
v___x_1312_ = v_reuseFailAlloc_1313_;
goto v_reusejp_1311_;
}
v_reusejp_1311_:
{
return v___x_1312_;
}
}
}
v___jp_1257_:
{
if (lean_obj_tag(v_snd_1240_) == 5)
{
lean_object* v_fn_1258_; lean_object* v_arg_1259_; lean_object* v___x_1260_; 
v_fn_1258_ = lean_ctor_get(v_snd_1240_, 0);
lean_inc_ref(v_fn_1258_);
v_arg_1259_ = lean_ctor_get(v_snd_1240_, 1);
lean_inc_ref(v_arg_1259_);
v___x_1260_ = l_Lean_Meta_Grind_getGeneration___redArg(v_a_1241_, v___y_1246_);
if (lean_ptr_tag(v___x_1260_) == 0)
{
lean_object* v_a_1261_; lean_object* v___x_1262_; lean_object* v___x_1263_; 
v_a_1261_ = lean_ctor_get(v___x_1260_, 0);
lean_inc(v_a_1261_);
lean_dec_ref_known(v___x_1260_, 1);
v___x_1262_ = lean_box(0);
v___x_1263_ = lean_grind_internalize(v_snd_1240_, v_a_1261_, v___x_1262_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_);
if (lean_ptr_tag(v___x_1263_) == 0)
{
lean_object* v___x_1265_; uint8_t v_isShared_1266_; uint8_t v_isSharedCheck_1273_; 
v_isSharedCheck_1273_ = !lean_is_exclusive(v___x_1263_);
if (v_isSharedCheck_1273_ == 0)
{
lean_object* v_unused_1274_; 
v_unused_1274_ = lean_ctor_get(v___x_1263_, 0);
lean_dec(v_unused_1274_);
v___x_1265_ = v___x_1263_;
v_isShared_1266_ = v_isSharedCheck_1273_;
goto v_resetjp_1264_;
}
else
{
lean_dec(v___x_1263_);
v___x_1265_ = lean_box(0);
v_isShared_1266_ = v_isSharedCheck_1273_;
goto v_resetjp_1264_;
}
v_resetjp_1264_:
{
lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1271_; 
v___x_1267_ = lean_array_push(v_fst_1242_, v_arg_1259_);
v___x_1268_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1267_);
lean_ctor_set(v___x_1268_, 1, v_fn_1258_);
v___x_1269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1269_, 0, v___x_1268_);
if (v_isShared_1266_ == 0)
{
lean_ctor_set(v___x_1265_, 0, v___x_1269_);
v___x_1271_ = v___x_1265_;
goto v_reusejp_1270_;
}
else
{
lean_object* v_reuseFailAlloc_1272_; 
v_reuseFailAlloc_1272_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1272_, 0, v___x_1269_);
v___x_1271_ = v_reuseFailAlloc_1272_;
goto v_reusejp_1270_;
}
v_reusejp_1270_:
{
return v___x_1271_;
}
}
}
else
{
lean_object* v_a_1275_; lean_object* v___x_1277_; uint8_t v_isShared_1278_; uint8_t v_isSharedCheck_1282_; 
lean_dec_ref(v_arg_1259_);
lean_dec_ref(v_fn_1258_);
lean_dec(v_fst_1242_);
v_a_1275_ = lean_ctor_get(v___x_1263_, 0);
v_isSharedCheck_1282_ = !lean_is_exclusive(v___x_1263_);
if (v_isSharedCheck_1282_ == 0)
{
v___x_1277_ = v___x_1263_;
v_isShared_1278_ = v_isSharedCheck_1282_;
goto v_resetjp_1276_;
}
else
{
lean_inc(v_a_1275_);
lean_dec(v___x_1263_);
v___x_1277_ = lean_box(0);
v_isShared_1278_ = v_isSharedCheck_1282_;
goto v_resetjp_1276_;
}
v_resetjp_1276_:
{
lean_object* v___x_1280_; 
if (v_isShared_1278_ == 0)
{
v___x_1280_ = v___x_1277_;
goto v_reusejp_1279_;
}
else
{
lean_object* v_reuseFailAlloc_1281_; 
v_reuseFailAlloc_1281_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1281_, 0, v_a_1275_);
v___x_1280_ = v_reuseFailAlloc_1281_;
goto v_reusejp_1279_;
}
v_reusejp_1279_:
{
return v___x_1280_;
}
}
}
}
else
{
lean_object* v_a_1283_; lean_object* v___x_1285_; uint8_t v_isShared_1286_; uint8_t v_isSharedCheck_1290_; 
lean_dec_ref(v_arg_1259_);
lean_dec_ref(v_fn_1258_);
lean_dec_ref_known(v_snd_1240_, 2);
lean_dec(v_fst_1242_);
v_a_1283_ = lean_ctor_get(v___x_1260_, 0);
v_isSharedCheck_1290_ = !lean_is_exclusive(v___x_1260_);
if (v_isSharedCheck_1290_ == 0)
{
v___x_1285_ = v___x_1260_;
v_isShared_1286_ = v_isSharedCheck_1290_;
goto v_resetjp_1284_;
}
else
{
lean_inc(v_a_1283_);
lean_dec(v___x_1260_);
v___x_1285_ = lean_box(0);
v_isShared_1286_ = v_isSharedCheck_1290_;
goto v_resetjp_1284_;
}
v_resetjp_1284_:
{
lean_object* v___x_1288_; 
if (v_isShared_1286_ == 0)
{
v___x_1288_ = v___x_1285_;
goto v_reusejp_1287_;
}
else
{
lean_object* v_reuseFailAlloc_1289_; 
v_reuseFailAlloc_1289_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1289_, 0, v_a_1283_);
v___x_1288_ = v_reuseFailAlloc_1289_;
goto v_reusejp_1287_;
}
v_reusejp_1287_:
{
return v___x_1288_;
}
}
}
}
else
{
lean_object* v___x_1291_; lean_object* v___x_1292_; lean_object* v___x_1293_; 
v___x_1291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1291_, 0, v_fst_1242_);
lean_ctor_set(v___x_1291_, 1, v_snd_1240_);
v___x_1292_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1292_, 0, v___x_1291_);
v___x_1293_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1293_, 0, v___x_1292_);
return v___x_1293_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_snd_1315_ = _args[0];
lean_object* v_a_1316_ = _args[1];
lean_object* v_fst_1317_ = _args[2];
lean_object* v_a_1318_ = _args[3];
lean_object* v_lams_1319_ = _args[4];
lean_object* v_____r_1320_ = _args[5];
lean_object* v___y_1321_ = _args[6];
lean_object* v___y_1322_ = _args[7];
lean_object* v___y_1323_ = _args[8];
lean_object* v___y_1324_ = _args[9];
lean_object* v___y_1325_ = _args[10];
lean_object* v___y_1326_ = _args[11];
lean_object* v___y_1327_ = _args[12];
lean_object* v___y_1328_ = _args[13];
lean_object* v___y_1329_ = _args[14];
lean_object* v___y_1330_ = _args[15];
lean_object* v___y_1331_ = _args[16];
_start:
{
lean_object* v_res_1332_; 
v_res_1332_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1315_, v_a_1316_, v_fst_1317_, v_a_1318_, v_lams_1319_, v_____r_1320_, v___y_1321_, v___y_1322_, v___y_1323_, v___y_1324_, v___y_1325_, v___y_1326_, v___y_1327_, v___y_1328_, v___y_1329_, v___y_1330_);
lean_dec(v___y_1330_);
lean_dec_ref(v___y_1329_);
lean_dec(v___y_1328_);
lean_dec_ref(v___y_1327_);
lean_dec(v___y_1326_);
lean_dec_ref(v___y_1325_);
lean_dec(v___y_1324_);
lean_dec_ref(v___y_1323_);
lean_dec(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v_lams_1319_);
lean_dec_ref(v_a_1318_);
lean_dec_ref(v_a_1316_);
return v_res_1332_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1338_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1339_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_1340_ = l_Lean_Name_append(v___x_1339_, v___x_1338_);
return v___x_1340_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1342_; lean_object* v___x_1343_; 
v___x_1342_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__3));
v___x_1343_ = l_Lean_stringToMessageData(v___x_1342_);
return v___x_1343_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(lean_object* v_a_1344_, lean_object* v_a_1345_, lean_object* v_lams_1346_, lean_object* v_a_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v___y_1360_; lean_object* v_toCold_1380_; lean_object* v_options_1381_; lean_object* v_fst_1382_; lean_object* v_snd_1383_; lean_object* v___x_1385_; uint8_t v_isShared_1386_; uint8_t v_isSharedCheck_1420_; 
v_toCold_1380_ = lean_ctor_get(v___y_1356_, 0);
v_options_1381_ = lean_ctor_get(v_toCold_1380_, 2);
v_fst_1382_ = lean_ctor_get(v_a_1347_, 0);
v_snd_1383_ = lean_ctor_get(v_a_1347_, 1);
v_isSharedCheck_1420_ = !lean_is_exclusive(v_a_1347_);
if (v_isSharedCheck_1420_ == 0)
{
v___x_1385_ = v_a_1347_;
v_isShared_1386_ = v_isSharedCheck_1420_;
goto v_resetjp_1384_;
}
else
{
lean_inc(v_snd_1383_);
lean_inc(v_fst_1382_);
lean_dec(v_a_1347_);
v___x_1385_ = lean_box(0);
v_isShared_1386_ = v_isSharedCheck_1420_;
goto v_resetjp_1384_;
}
v___jp_1359_:
{
if (lean_ptr_tag(v___y_1360_) == 0)
{
lean_object* v_a_1361_; lean_object* v___x_1363_; uint8_t v_isShared_1364_; uint8_t v_isSharedCheck_1371_; 
v_a_1361_ = lean_ctor_get(v___y_1360_, 0);
v_isSharedCheck_1371_ = !lean_is_exclusive(v___y_1360_);
if (v_isSharedCheck_1371_ == 0)
{
v___x_1363_ = v___y_1360_;
v_isShared_1364_ = v_isSharedCheck_1371_;
goto v_resetjp_1362_;
}
else
{
lean_inc(v_a_1361_);
lean_dec(v___y_1360_);
v___x_1363_ = lean_box(0);
v_isShared_1364_ = v_isSharedCheck_1371_;
goto v_resetjp_1362_;
}
v_resetjp_1362_:
{
if (lean_obj_tag(v_a_1361_) == 0)
{
lean_object* v_a_1365_; lean_object* v___x_1367_; 
v_a_1365_ = lean_ctor_get(v_a_1361_, 0);
lean_inc(v_a_1365_);
lean_dec_ref_known(v_a_1361_, 1);
if (v_isShared_1364_ == 0)
{
lean_ctor_set(v___x_1363_, 0, v_a_1365_);
v___x_1367_ = v___x_1363_;
goto v_reusejp_1366_;
}
else
{
lean_object* v_reuseFailAlloc_1368_; 
v_reuseFailAlloc_1368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1368_, 0, v_a_1365_);
v___x_1367_ = v_reuseFailAlloc_1368_;
goto v_reusejp_1366_;
}
v_reusejp_1366_:
{
return v___x_1367_;
}
}
else
{
lean_object* v_a_1369_; 
lean_del_object(v___x_1363_);
v_a_1369_ = lean_ctor_get(v_a_1361_, 0);
lean_inc(v_a_1369_);
lean_dec_ref_known(v_a_1361_, 1);
v_a_1347_ = v_a_1369_;
goto _start;
}
}
}
else
{
lean_object* v_a_1372_; lean_object* v___x_1374_; uint8_t v_isShared_1375_; uint8_t v_isSharedCheck_1379_; 
v_a_1372_ = lean_ctor_get(v___y_1360_, 0);
v_isSharedCheck_1379_ = !lean_is_exclusive(v___y_1360_);
if (v_isSharedCheck_1379_ == 0)
{
v___x_1374_ = v___y_1360_;
v_isShared_1375_ = v_isSharedCheck_1379_;
goto v_resetjp_1373_;
}
else
{
lean_inc(v_a_1372_);
lean_dec(v___y_1360_);
v___x_1374_ = lean_box(0);
v_isShared_1375_ = v_isSharedCheck_1379_;
goto v_resetjp_1373_;
}
v_resetjp_1373_:
{
lean_object* v___x_1377_; 
if (v_isShared_1375_ == 0)
{
v___x_1377_ = v___x_1374_;
goto v_reusejp_1376_;
}
else
{
lean_object* v_reuseFailAlloc_1378_; 
v_reuseFailAlloc_1378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1378_, 0, v_a_1372_);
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
v_resetjp_1384_:
{
lean_object* v_inheritedTraceOptions_1387_; uint8_t v_hasTrace_1388_; 
v_inheritedTraceOptions_1387_ = lean_ctor_get(v_toCold_1380_, 11);
v_hasTrace_1388_ = lean_ctor_get_uint8(v_options_1381_, sizeof(void*)*1);
if (v_hasTrace_1388_ == 0)
{
lean_del_object(v___x_1385_);
goto v___jp_1389_;
}
else
{
lean_object* v___x_1392_; lean_object* v___x_1393_; uint8_t v___x_1394_; 
v___x_1392_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1393_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1394_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1387_, v_options_1381_, v___x_1393_);
if (v___x_1394_ == 0)
{
lean_del_object(v___x_1385_);
goto v___jp_1389_;
}
else
{
lean_object* v___x_1395_; 
v___x_1395_ = l_Lean_Meta_Grind_updateLastTag(v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1395_) == 0)
{
lean_object* v___x_1396_; lean_object* v___x_1397_; lean_object* v___x_1399_; 
lean_dec_ref_known(v___x_1395_, 1);
v___x_1396_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4);
lean_inc(v_snd_1383_);
v___x_1397_ = l_Lean_MessageData_ofExpr(v_snd_1383_);
if (v_isShared_1386_ == 0)
{
lean_ctor_set_tag(v___x_1385_, 8);
lean_ctor_set(v___x_1385_, 1, v___x_1397_);
lean_ctor_set(v___x_1385_, 0, v___x_1396_);
v___x_1399_ = v___x_1385_;
goto v_reusejp_1398_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v___x_1396_);
lean_ctor_set(v_reuseFailAlloc_1411_, 1, v___x_1397_);
v___x_1399_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1398_;
}
v_reusejp_1398_:
{
lean_object* v___x_1400_; 
v___x_1400_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1392_, v___x_1399_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
if (lean_ptr_tag(v___x_1400_) == 0)
{
lean_object* v_a_1401_; lean_object* v___x_1402_; 
v_a_1401_ = lean_ctor_get(v___x_1400_, 0);
lean_inc(v_a_1401_);
lean_dec_ref_known(v___x_1400_, 1);
v___x_1402_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1383_, v_a_1344_, v_fst_1382_, v_a_1345_, v_lams_1346_, v_a_1401_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
v___y_1360_ = v___x_1402_;
goto v___jp_1359_;
}
else
{
lean_object* v_a_1403_; lean_object* v___x_1405_; uint8_t v_isShared_1406_; uint8_t v_isSharedCheck_1410_; 
lean_dec(v_snd_1383_);
lean_dec(v_fst_1382_);
v_a_1403_ = lean_ctor_get(v___x_1400_, 0);
v_isSharedCheck_1410_ = !lean_is_exclusive(v___x_1400_);
if (v_isSharedCheck_1410_ == 0)
{
v___x_1405_ = v___x_1400_;
v_isShared_1406_ = v_isSharedCheck_1410_;
goto v_resetjp_1404_;
}
else
{
lean_inc(v_a_1403_);
lean_dec(v___x_1400_);
v___x_1405_ = lean_box(0);
v_isShared_1406_ = v_isSharedCheck_1410_;
goto v_resetjp_1404_;
}
v_resetjp_1404_:
{
lean_object* v___x_1408_; 
if (v_isShared_1406_ == 0)
{
v___x_1408_ = v___x_1405_;
goto v_reusejp_1407_;
}
else
{
lean_object* v_reuseFailAlloc_1409_; 
v_reuseFailAlloc_1409_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1409_, 0, v_a_1403_);
v___x_1408_ = v_reuseFailAlloc_1409_;
goto v_reusejp_1407_;
}
v_reusejp_1407_:
{
return v___x_1408_;
}
}
}
}
}
else
{
lean_object* v_a_1412_; lean_object* v___x_1414_; uint8_t v_isShared_1415_; uint8_t v_isSharedCheck_1419_; 
lean_del_object(v___x_1385_);
lean_dec(v_snd_1383_);
lean_dec(v_fst_1382_);
v_a_1412_ = lean_ctor_get(v___x_1395_, 0);
v_isSharedCheck_1419_ = !lean_is_exclusive(v___x_1395_);
if (v_isSharedCheck_1419_ == 0)
{
v___x_1414_ = v___x_1395_;
v_isShared_1415_ = v_isSharedCheck_1419_;
goto v_resetjp_1413_;
}
else
{
lean_inc(v_a_1412_);
lean_dec(v___x_1395_);
v___x_1414_ = lean_box(0);
v_isShared_1415_ = v_isSharedCheck_1419_;
goto v_resetjp_1413_;
}
v_resetjp_1413_:
{
lean_object* v___x_1417_; 
if (v_isShared_1415_ == 0)
{
v___x_1417_ = v___x_1414_;
goto v_reusejp_1416_;
}
else
{
lean_object* v_reuseFailAlloc_1418_; 
v_reuseFailAlloc_1418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1418_, 0, v_a_1412_);
v___x_1417_ = v_reuseFailAlloc_1418_;
goto v_reusejp_1416_;
}
v_reusejp_1416_:
{
return v___x_1417_;
}
}
}
}
}
v___jp_1389_:
{
lean_object* v___x_1390_; lean_object* v___x_1391_; 
v___x_1390_ = lean_box(0);
v___x_1391_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1383_, v_a_1344_, v_fst_1382_, v_a_1345_, v_lams_1346_, v___x_1390_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_, v___y_1357_);
v___y_1360_ = v___x_1391_;
goto v___jp_1359_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___boxed(lean_object* v_a_1421_, lean_object* v_a_1422_, lean_object* v_lams_1423_, lean_object* v_a_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_){
_start:
{
lean_object* v_res_1436_; 
v_res_1436_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_a_1421_, v_a_1422_, v_lams_1423_, v_a_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_, v___y_1430_, v___y_1431_, v___y_1432_, v___y_1433_, v___y_1434_);
lean_dec(v___y_1434_);
lean_dec_ref(v___y_1433_);
lean_dec(v___y_1432_);
lean_dec_ref(v___y_1431_);
lean_dec(v___y_1430_);
lean_dec_ref(v___y_1429_);
lean_dec(v___y_1428_);
lean_dec_ref(v___y_1427_);
lean_dec(v___y_1426_);
lean_dec(v___y_1425_);
lean_dec_ref(v_lams_1423_);
lean_dec_ref(v_a_1422_);
lean_dec_ref(v_a_1421_);
return v_res_1436_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_1440_; lean_object* v___x_1441_; 
v___x_1440_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1));
v___x_1441_ = l_Lean_stringToMessageData(v___x_1440_);
return v___x_1441_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(lean_object* v_a_1442_, lean_object* v_lams_1443_, lean_object* v_as_x27_1444_, lean_object* v_b_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_){
_start:
{
if (!lean_is_scalar(v_as_x27_1444_))
{
lean_object* v_toCold_1458_; lean_object* v_options_1459_; lean_object* v_head_1460_; lean_object* v_tail_1461_; lean_object* v_inheritedTraceOptions_1462_; uint8_t v_hasTrace_1463_; lean_object* v___x_1464_; lean_object* v___x_1465_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; lean_object* v___y_1470_; lean_object* v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1476_; 
v_toCold_1458_ = lean_ctor_get(v___y_1454_, 0);
v_options_1459_ = lean_ctor_get(v_toCold_1458_, 2);
v_head_1460_ = lean_ctor_get(v_as_x27_1444_, 0);
v_tail_1461_ = lean_ctor_get(v_as_x27_1444_, 1);
v_inheritedTraceOptions_1462_ = lean_ctor_get(v_toCold_1458_, 11);
v_hasTrace_1463_ = lean_ctor_get_uint8(v_options_1459_, sizeof(void*)*1);
v___x_1464_ = lean_box(0);
v___x_1465_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
if (v_hasTrace_1463_ == 0)
{
v___y_1467_ = v___y_1446_;
v___y_1468_ = v___y_1447_;
v___y_1469_ = v___y_1448_;
v___y_1470_ = v___y_1449_;
v___y_1471_ = v___y_1450_;
v___y_1472_ = v___y_1451_;
v___y_1473_ = v___y_1452_;
v___y_1474_ = v___y_1453_;
v___y_1475_ = v___y_1454_;
v___y_1476_ = v___y_1455_;
goto v___jp_1466_;
}
else
{
lean_object* v___x_1488_; lean_object* v___x_1489_; uint8_t v___x_1490_; 
v___x_1488_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1489_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1490_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1462_, v_options_1459_, v___x_1489_);
if (v___x_1490_ == 0)
{
v___y_1467_ = v___y_1446_;
v___y_1468_ = v___y_1447_;
v___y_1469_ = v___y_1448_;
v___y_1470_ = v___y_1449_;
v___y_1471_ = v___y_1450_;
v___y_1472_ = v___y_1451_;
v___y_1473_ = v___y_1452_;
v___y_1474_ = v___y_1453_;
v___y_1475_ = v___y_1454_;
v___y_1476_ = v___y_1455_;
goto v___jp_1466_;
}
else
{
lean_object* v___x_1491_; 
v___x_1491_ = l_Lean_Meta_Grind_updateLastTag(v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
if (lean_ptr_tag(v___x_1491_) == 0)
{
lean_object* v___x_1492_; lean_object* v___x_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; 
lean_dec_ref_known(v___x_1491_, 1);
v___x_1492_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2);
lean_inc(v_head_1460_);
v___x_1493_ = l_Lean_MessageData_ofExpr(v_head_1460_);
v___x_1494_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1494_, 0, v___x_1492_);
lean_ctor_set(v___x_1494_, 1, v___x_1493_);
v___x_1495_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1488_, v___x_1494_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
if (lean_ptr_tag(v___x_1495_) == 0)
{
lean_dec_ref_known(v___x_1495_, 1);
v___y_1467_ = v___y_1446_;
v___y_1468_ = v___y_1447_;
v___y_1469_ = v___y_1448_;
v___y_1470_ = v___y_1449_;
v___y_1471_ = v___y_1450_;
v___y_1472_ = v___y_1451_;
v___y_1473_ = v___y_1452_;
v___y_1474_ = v___y_1453_;
v___y_1475_ = v___y_1454_;
v___y_1476_ = v___y_1455_;
goto v___jp_1466_;
}
else
{
return v___x_1495_;
}
}
else
{
return v___x_1491_;
}
}
}
v___jp_1466_:
{
lean_object* v___x_1477_; lean_object* v___x_1478_; 
lean_inc(v_head_1460_);
v___x_1477_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1477_, 0, v___x_1465_);
lean_ctor_set(v___x_1477_, 1, v_head_1460_);
v___x_1478_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_head_1460_, v_a_1442_, v_lams_1443_, v___x_1477_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
if (lean_ptr_tag(v___x_1478_) == 0)
{
lean_dec_ref_known(v___x_1478_, 1);
v_as_x27_1444_ = v_tail_1461_;
v_b_1445_ = v___x_1464_;
goto _start;
}
else
{
lean_object* v_a_1480_; lean_object* v___x_1482_; uint8_t v_isShared_1483_; uint8_t v_isSharedCheck_1487_; 
v_a_1480_ = lean_ctor_get(v___x_1478_, 0);
v_isSharedCheck_1487_ = !lean_is_exclusive(v___x_1478_);
if (v_isSharedCheck_1487_ == 0)
{
v___x_1482_ = v___x_1478_;
v_isShared_1483_ = v_isSharedCheck_1487_;
goto v_resetjp_1481_;
}
else
{
lean_inc(v_a_1480_);
lean_dec(v___x_1478_);
v___x_1482_ = lean_box(0);
v_isShared_1483_ = v_isSharedCheck_1487_;
goto v_resetjp_1481_;
}
v_resetjp_1481_:
{
lean_object* v___x_1485_; 
if (v_isShared_1483_ == 0)
{
v___x_1485_ = v___x_1482_;
goto v_reusejp_1484_;
}
else
{
lean_object* v_reuseFailAlloc_1486_; 
v_reuseFailAlloc_1486_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1486_, 0, v_a_1480_);
v___x_1485_ = v_reuseFailAlloc_1486_;
goto v_reusejp_1484_;
}
v_reusejp_1484_:
{
return v___x_1485_;
}
}
}
}
}
else
{
lean_object* v___x_1457_; 
v___x_1457_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1457_, 0, v_b_1445_);
return v___x_1457_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___boxed(lean_object* v_a_1496_, lean_object* v_lams_1497_, lean_object* v_as_x27_1498_, lean_object* v_b_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_){
_start:
{
lean_object* v_res_1511_; 
v_res_1511_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1496_, v_lams_1497_, v_as_x27_1498_, v_b_1499_, v___y_1500_, v___y_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_);
lean_dec(v___y_1509_);
lean_dec_ref(v___y_1508_);
lean_dec(v___y_1507_);
lean_dec_ref(v___y_1506_);
lean_dec(v___y_1505_);
lean_dec_ref(v___y_1504_);
lean_dec(v___y_1503_);
lean_dec_ref(v___y_1502_);
lean_dec(v___y_1501_);
lean_dec(v___y_1500_);
lean_dec(v_as_x27_1498_);
lean_dec_ref(v_lams_1497_);
lean_dec_ref(v_a_1496_);
return v_res_1511_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(lean_object* v_a_1512_, lean_object* v_lams_1513_, lean_object* v_as_1514_, lean_object* v_as_x27_1515_, lean_object* v_b_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_, lean_object* v___y_1525_, lean_object* v___y_1526_){
_start:
{
if (!lean_is_scalar(v_as_x27_1515_))
{
lean_object* v_toCold_1529_; lean_object* v_options_1530_; lean_object* v_head_1531_; lean_object* v_tail_1532_; lean_object* v_inheritedTraceOptions_1533_; uint8_t v_hasTrace_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___y_1538_; lean_object* v___y_1539_; lean_object* v___y_1540_; lean_object* v___y_1541_; lean_object* v___y_1542_; lean_object* v___y_1543_; lean_object* v___y_1544_; lean_object* v___y_1545_; lean_object* v___y_1546_; lean_object* v___y_1547_; 
v_toCold_1529_ = lean_ctor_get(v___y_1525_, 0);
v_options_1530_ = lean_ctor_get(v_toCold_1529_, 2);
v_head_1531_ = lean_ctor_get(v_as_x27_1515_, 0);
v_tail_1532_ = lean_ctor_get(v_as_x27_1515_, 1);
v_inheritedTraceOptions_1533_ = lean_ctor_get(v_toCold_1529_, 11);
v_hasTrace_1534_ = lean_ctor_get_uint8(v_options_1530_, sizeof(void*)*1);
v___x_1535_ = lean_box(0);
v___x_1536_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
if (v_hasTrace_1534_ == 0)
{
v___y_1538_ = v___y_1517_;
v___y_1539_ = v___y_1518_;
v___y_1540_ = v___y_1519_;
v___y_1541_ = v___y_1520_;
v___y_1542_ = v___y_1521_;
v___y_1543_ = v___y_1522_;
v___y_1544_ = v___y_1523_;
v___y_1545_ = v___y_1524_;
v___y_1546_ = v___y_1525_;
v___y_1547_ = v___y_1526_;
goto v___jp_1537_;
}
else
{
lean_object* v___x_1559_; lean_object* v___x_1560_; uint8_t v___x_1561_; 
v___x_1559_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1560_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1561_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1533_, v_options_1530_, v___x_1560_);
if (v___x_1561_ == 0)
{
v___y_1538_ = v___y_1517_;
v___y_1539_ = v___y_1518_;
v___y_1540_ = v___y_1519_;
v___y_1541_ = v___y_1520_;
v___y_1542_ = v___y_1521_;
v___y_1543_ = v___y_1522_;
v___y_1544_ = v___y_1523_;
v___y_1545_ = v___y_1524_;
v___y_1546_ = v___y_1525_;
v___y_1547_ = v___y_1526_;
goto v___jp_1537_;
}
else
{
lean_object* v___x_1562_; 
v___x_1562_ = l_Lean_Meta_Grind_updateLastTag(v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
if (lean_ptr_tag(v___x_1562_) == 0)
{
lean_object* v___x_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; lean_object* v___x_1566_; 
lean_dec_ref_known(v___x_1562_, 1);
v___x_1563_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2);
lean_inc(v_head_1531_);
v___x_1564_ = l_Lean_MessageData_ofExpr(v_head_1531_);
v___x_1565_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1563_);
lean_ctor_set(v___x_1565_, 1, v___x_1564_);
v___x_1566_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1559_, v___x_1565_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
if (lean_ptr_tag(v___x_1566_) == 0)
{
lean_dec_ref_known(v___x_1566_, 1);
v___y_1538_ = v___y_1517_;
v___y_1539_ = v___y_1518_;
v___y_1540_ = v___y_1519_;
v___y_1541_ = v___y_1520_;
v___y_1542_ = v___y_1521_;
v___y_1543_ = v___y_1522_;
v___y_1544_ = v___y_1523_;
v___y_1545_ = v___y_1524_;
v___y_1546_ = v___y_1525_;
v___y_1547_ = v___y_1526_;
goto v___jp_1537_;
}
else
{
return v___x_1566_;
}
}
else
{
return v___x_1562_;
}
}
}
v___jp_1537_:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; 
lean_inc(v_head_1531_);
v___x_1548_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1548_, 0, v___x_1536_);
lean_ctor_set(v___x_1548_, 1, v_head_1531_);
v___x_1549_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_head_1531_, v_a_1512_, v_lams_1513_, v___x_1548_, v___y_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_, v___y_1543_, v___y_1544_, v___y_1545_, v___y_1546_, v___y_1547_);
if (lean_ptr_tag(v___x_1549_) == 0)
{
lean_object* v___x_1550_; 
lean_dec_ref_known(v___x_1549_, 1);
v___x_1550_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1512_, v_lams_1513_, v_tail_1532_, v___x_1535_, v___y_1517_, v___y_1518_, v___y_1519_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_, v___y_1524_, v___y_1525_, v___y_1526_);
return v___x_1550_;
}
else
{
lean_object* v_a_1551_; lean_object* v___x_1553_; uint8_t v_isShared_1554_; uint8_t v_isSharedCheck_1558_; 
v_a_1551_ = lean_ctor_get(v___x_1549_, 0);
v_isSharedCheck_1558_ = !lean_is_exclusive(v___x_1549_);
if (v_isSharedCheck_1558_ == 0)
{
v___x_1553_ = v___x_1549_;
v_isShared_1554_ = v_isSharedCheck_1558_;
goto v_resetjp_1552_;
}
else
{
lean_inc(v_a_1551_);
lean_dec(v___x_1549_);
v___x_1553_ = lean_box(0);
v_isShared_1554_ = v_isSharedCheck_1558_;
goto v_resetjp_1552_;
}
v_resetjp_1552_:
{
lean_object* v___x_1556_; 
if (v_isShared_1554_ == 0)
{
v___x_1556_ = v___x_1553_;
goto v_reusejp_1555_;
}
else
{
lean_object* v_reuseFailAlloc_1557_; 
v_reuseFailAlloc_1557_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1557_, 0, v_a_1551_);
v___x_1556_ = v_reuseFailAlloc_1557_;
goto v_reusejp_1555_;
}
v_reusejp_1555_:
{
return v___x_1556_;
}
}
}
}
}
else
{
lean_object* v___x_1528_; 
v___x_1528_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1528_, 0, v_b_1516_);
return v___x_1528_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg___boxed(lean_object* v_a_1567_, lean_object* v_lams_1568_, lean_object* v_as_1569_, lean_object* v_as_x27_1570_, lean_object* v_b_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v_res_1583_; 
v_res_1583_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1567_, v_lams_1568_, v_as_1569_, v_as_x27_1570_, v_b_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_);
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
lean_dec(v___y_1579_);
lean_dec_ref(v___y_1578_);
lean_dec(v___y_1577_);
lean_dec_ref(v___y_1576_);
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec(v___y_1572_);
lean_dec(v_as_x27_1570_);
lean_dec(v_as_1569_);
lean_dec_ref(v_lams_1568_);
lean_dec_ref(v_a_1567_);
return v_res_1583_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1585_; lean_object* v___x_1586_; 
v___x_1585_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0));
v___x_1586_ = l_Lean_stringToMessageData(v___x_1585_);
return v___x_1586_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1588_; lean_object* v___x_1589_; 
v___x_1588_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2));
v___x_1589_ = l_Lean_stringToMessageData(v___x_1588_);
return v___x_1589_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(lean_object* v_a_1590_, lean_object* v_lams_1591_, lean_object* v_as_1592_, size_t v_sz_1593_, size_t v_i_1594_, lean_object* v_b_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_){
_start:
{
uint8_t v___x_1607_; 
v___x_1607_ = lean_usize_dec_lt(v_i_1594_, v_sz_1593_);
if (v___x_1607_ == 0)
{
lean_object* v___x_1608_; 
v___x_1608_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1608_, 0, v_b_1595_);
return v___x_1608_;
}
else
{
lean_object* v_toCold_1609_; lean_object* v_options_1610_; lean_object* v_inheritedTraceOptions_1611_; uint8_t v_hasTrace_1612_; lean_object* v___x_1613_; lean_object* v_a_1614_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; lean_object* v___y_1619_; lean_object* v___y_1620_; lean_object* v___y_1621_; lean_object* v___y_1622_; lean_object* v___y_1623_; lean_object* v___y_1624_; lean_object* v___y_1625_; 
v_toCold_1609_ = lean_ctor_get(v___y_1604_, 0);
v_options_1610_ = lean_ctor_get(v_toCold_1609_, 2);
v_inheritedTraceOptions_1611_ = lean_ctor_get(v_toCold_1609_, 11);
v_hasTrace_1612_ = lean_ctor_get_uint8(v_options_1610_, sizeof(void*)*1);
v___x_1613_ = lean_box(0);
v_a_1614_ = lean_array_uget_borrowed(v_as_1592_, v_i_1594_);
if (v_hasTrace_1612_ == 0)
{
v___y_1616_ = v___y_1596_;
v___y_1617_ = v___y_1597_;
v___y_1618_ = v___y_1598_;
v___y_1619_ = v___y_1599_;
v___y_1620_ = v___y_1600_;
v___y_1621_ = v___y_1601_;
v___y_1622_ = v___y_1602_;
v___y_1623_ = v___y_1603_;
v___y_1624_ = v___y_1604_;
v___y_1625_ = v___y_1605_;
goto v___jp_1615_;
}
else
{
lean_object* v___x_1641_; lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1641_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1642_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1643_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1611_, v_options_1610_, v___x_1642_);
if (v___x_1643_ == 0)
{
v___y_1616_ = v___y_1596_;
v___y_1617_ = v___y_1597_;
v___y_1618_ = v___y_1598_;
v___y_1619_ = v___y_1599_;
v___y_1620_ = v___y_1600_;
v___y_1621_ = v___y_1601_;
v___y_1622_ = v___y_1602_;
v___y_1623_ = v___y_1603_;
v___y_1624_ = v___y_1604_;
v___y_1625_ = v___y_1605_;
goto v___jp_1615_;
}
else
{
lean_object* v___x_1644_; 
v___x_1644_ = l_Lean_Meta_Grind_updateLastTag(v___y_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_);
if (lean_ptr_tag(v___x_1644_) == 0)
{
lean_object* v___x_1645_; 
lean_dec_ref_known(v___x_1644_, 1);
v___x_1645_ = l_Lean_Meta_Grind_getParents___redArg(v_a_1614_, v___y_1596_);
if (lean_ptr_tag(v___x_1645_) == 0)
{
lean_object* v_a_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; 
v_a_1646_ = lean_ctor_get(v___x_1645_, 0);
lean_inc(v_a_1646_);
lean_dec_ref_known(v___x_1645_, 1);
v___x_1647_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1);
lean_inc(v_a_1614_);
v___x_1648_ = l_Lean_MessageData_ofExpr(v_a_1614_);
v___x_1649_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1647_);
lean_ctor_set(v___x_1649_, 1, v___x_1648_);
v___x_1650_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3);
v___x_1651_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1651_, 0, v___x_1649_);
lean_ctor_set(v___x_1651_, 1, v___x_1650_);
v___x_1652_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1646_);
lean_dec(v_a_1646_);
v___x_1653_ = lean_box(0);
v___x_1654_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1652_, v___x_1653_);
v___x_1655_ = l_Lean_MessageData_ofList(v___x_1654_);
v___x_1656_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1656_, 0, v___x_1651_);
lean_ctor_set(v___x_1656_, 1, v___x_1655_);
v___x_1657_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1641_, v___x_1656_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_);
if (lean_ptr_tag(v___x_1657_) == 0)
{
lean_dec_ref_known(v___x_1657_, 1);
v___y_1616_ = v___y_1596_;
v___y_1617_ = v___y_1597_;
v___y_1618_ = v___y_1598_;
v___y_1619_ = v___y_1599_;
v___y_1620_ = v___y_1600_;
v___y_1621_ = v___y_1601_;
v___y_1622_ = v___y_1602_;
v___y_1623_ = v___y_1603_;
v___y_1624_ = v___y_1604_;
v___y_1625_ = v___y_1605_;
goto v___jp_1615_;
}
else
{
return v___x_1657_;
}
}
else
{
lean_object* v_a_1658_; lean_object* v___x_1660_; uint8_t v_isShared_1661_; uint8_t v_isSharedCheck_1665_; 
v_a_1658_ = lean_ctor_get(v___x_1645_, 0);
v_isSharedCheck_1665_ = !lean_is_exclusive(v___x_1645_);
if (v_isSharedCheck_1665_ == 0)
{
v___x_1660_ = v___x_1645_;
v_isShared_1661_ = v_isSharedCheck_1665_;
goto v_resetjp_1659_;
}
else
{
lean_inc(v_a_1658_);
lean_dec(v___x_1645_);
v___x_1660_ = lean_box(0);
v_isShared_1661_ = v_isSharedCheck_1665_;
goto v_resetjp_1659_;
}
v_resetjp_1659_:
{
lean_object* v___x_1663_; 
if (v_isShared_1661_ == 0)
{
v___x_1663_ = v___x_1660_;
goto v_reusejp_1662_;
}
else
{
lean_object* v_reuseFailAlloc_1664_; 
v_reuseFailAlloc_1664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1664_, 0, v_a_1658_);
v___x_1663_ = v_reuseFailAlloc_1664_;
goto v_reusejp_1662_;
}
v_reusejp_1662_:
{
return v___x_1663_;
}
}
}
}
else
{
return v___x_1644_;
}
}
}
v___jp_1615_:
{
lean_object* v___x_1626_; 
v___x_1626_ = l_Lean_Meta_Grind_getParents___redArg(v_a_1614_, v___y_1616_);
if (lean_ptr_tag(v___x_1626_) == 0)
{
lean_object* v_a_1627_; lean_object* v___x_1628_; lean_object* v___x_1629_; 
v_a_1627_ = lean_ctor_get(v___x_1626_, 0);
lean_inc(v_a_1627_);
lean_dec_ref_known(v___x_1626_, 1);
v___x_1628_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1627_);
lean_dec(v_a_1627_);
v___x_1629_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1590_, v_lams_1591_, v___x_1628_, v___x_1628_, v___x_1613_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_);
lean_dec(v___x_1628_);
if (lean_ptr_tag(v___x_1629_) == 0)
{
size_t v___x_1630_; size_t v___x_1631_; 
lean_dec_ref_known(v___x_1629_, 1);
v___x_1630_ = ((size_t)1ULL);
v___x_1631_ = lean_usize_add(v_i_1594_, v___x_1630_);
v_i_1594_ = v___x_1631_;
v_b_1595_ = v___x_1613_;
goto _start;
}
else
{
return v___x_1629_;
}
}
else
{
lean_object* v_a_1633_; lean_object* v___x_1635_; uint8_t v_isShared_1636_; uint8_t v_isSharedCheck_1640_; 
v_a_1633_ = lean_ctor_get(v___x_1626_, 0);
v_isSharedCheck_1640_ = !lean_is_exclusive(v___x_1626_);
if (v_isSharedCheck_1640_ == 0)
{
v___x_1635_ = v___x_1626_;
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
else
{
lean_inc(v_a_1633_);
lean_dec(v___x_1626_);
v___x_1635_ = lean_box(0);
v_isShared_1636_ = v_isSharedCheck_1640_;
goto v_resetjp_1634_;
}
v_resetjp_1634_:
{
lean_object* v___x_1638_; 
if (v_isShared_1636_ == 0)
{
v___x_1638_ = v___x_1635_;
goto v_reusejp_1637_;
}
else
{
lean_object* v_reuseFailAlloc_1639_; 
v_reuseFailAlloc_1639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1639_, 0, v_a_1633_);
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
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___boxed(lean_object** _args){
lean_object* v_a_1666_ = _args[0];
lean_object* v_lams_1667_ = _args[1];
lean_object* v_as_1668_ = _args[2];
lean_object* v_sz_1669_ = _args[3];
lean_object* v_i_1670_ = _args[4];
lean_object* v_b_1671_ = _args[5];
lean_object* v___y_1672_ = _args[6];
lean_object* v___y_1673_ = _args[7];
lean_object* v___y_1674_ = _args[8];
lean_object* v___y_1675_ = _args[9];
lean_object* v___y_1676_ = _args[10];
lean_object* v___y_1677_ = _args[11];
lean_object* v___y_1678_ = _args[12];
lean_object* v___y_1679_ = _args[13];
lean_object* v___y_1680_ = _args[14];
lean_object* v___y_1681_ = _args[15];
lean_object* v___y_1682_ = _args[16];
_start:
{
size_t v_sz_boxed_1683_; size_t v_i_boxed_1684_; lean_object* v_res_1685_; 
v_sz_boxed_1683_ = lean_unbox_usize(v_sz_1669_);
lean_dec(v_sz_1669_);
v_i_boxed_1684_ = lean_unbox_usize(v_i_1670_);
lean_dec(v_i_1670_);
v_res_1685_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(v_a_1666_, v_lams_1667_, v_as_1668_, v_sz_boxed_1683_, v_i_boxed_1684_, v_b_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
lean_dec(v___y_1681_);
lean_dec_ref(v___y_1680_);
lean_dec(v___y_1679_);
lean_dec_ref(v___y_1678_);
lean_dec(v___y_1677_);
lean_dec_ref(v___y_1676_);
lean_dec(v___y_1675_);
lean_dec_ref(v___y_1674_);
lean_dec(v___y_1673_);
lean_dec(v___y_1672_);
lean_dec_ref(v_as_1668_);
lean_dec_ref(v_lams_1667_);
lean_dec_ref(v_a_1666_);
return v_res_1685_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(lean_object* v_a_1686_, lean_object* v_lams_1687_, lean_object* v_as_1688_, size_t v_sz_1689_, size_t v_i_1690_, lean_object* v_b_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_){
_start:
{
uint8_t v___x_1703_; 
v___x_1703_ = lean_usize_dec_lt(v_i_1690_, v_sz_1689_);
if (v___x_1703_ == 0)
{
lean_object* v___x_1704_; 
v___x_1704_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1704_, 0, v_b_1691_);
return v___x_1704_;
}
else
{
lean_object* v_toCold_1705_; lean_object* v_options_1706_; lean_object* v_inheritedTraceOptions_1707_; uint8_t v_hasTrace_1708_; lean_object* v___x_1709_; lean_object* v_a_1710_; lean_object* v___y_1712_; lean_object* v___y_1713_; lean_object* v___y_1714_; lean_object* v___y_1715_; lean_object* v___y_1716_; lean_object* v___y_1717_; lean_object* v___y_1718_; lean_object* v___y_1719_; lean_object* v___y_1720_; lean_object* v___y_1721_; 
v_toCold_1705_ = lean_ctor_get(v___y_1700_, 0);
v_options_1706_ = lean_ctor_get(v_toCold_1705_, 2);
v_inheritedTraceOptions_1707_ = lean_ctor_get(v_toCold_1705_, 11);
v_hasTrace_1708_ = lean_ctor_get_uint8(v_options_1706_, sizeof(void*)*1);
v___x_1709_ = lean_box(0);
v_a_1710_ = lean_array_uget_borrowed(v_as_1688_, v_i_1690_);
if (v_hasTrace_1708_ == 0)
{
v___y_1712_ = v___y_1692_;
v___y_1713_ = v___y_1693_;
v___y_1714_ = v___y_1694_;
v___y_1715_ = v___y_1695_;
v___y_1716_ = v___y_1696_;
v___y_1717_ = v___y_1697_;
v___y_1718_ = v___y_1698_;
v___y_1719_ = v___y_1699_;
v___y_1720_ = v___y_1700_;
v___y_1721_ = v___y_1701_;
goto v___jp_1711_;
}
else
{
lean_object* v___x_1737_; lean_object* v___x_1738_; uint8_t v___x_1739_; 
v___x_1737_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1738_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1739_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1707_, v_options_1706_, v___x_1738_);
if (v___x_1739_ == 0)
{
v___y_1712_ = v___y_1692_;
v___y_1713_ = v___y_1693_;
v___y_1714_ = v___y_1694_;
v___y_1715_ = v___y_1695_;
v___y_1716_ = v___y_1696_;
v___y_1717_ = v___y_1697_;
v___y_1718_ = v___y_1698_;
v___y_1719_ = v___y_1699_;
v___y_1720_ = v___y_1700_;
v___y_1721_ = v___y_1701_;
goto v___jp_1711_;
}
else
{
lean_object* v___x_1740_; 
v___x_1740_ = l_Lean_Meta_Grind_updateLastTag(v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
if (lean_ptr_tag(v___x_1740_) == 0)
{
lean_object* v___x_1741_; 
lean_dec_ref_known(v___x_1740_, 1);
v___x_1741_ = l_Lean_Meta_Grind_getParents___redArg(v_a_1710_, v___y_1692_);
if (lean_ptr_tag(v___x_1741_) == 0)
{
lean_object* v_a_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; lean_object* v___x_1747_; lean_object* v___x_1748_; lean_object* v___x_1749_; lean_object* v___x_1750_; lean_object* v___x_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; 
v_a_1742_ = lean_ctor_get(v___x_1741_, 0);
lean_inc(v_a_1742_);
lean_dec_ref_known(v___x_1741_, 1);
v___x_1743_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1);
lean_inc(v_a_1710_);
v___x_1744_ = l_Lean_MessageData_ofExpr(v_a_1710_);
v___x_1745_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1743_);
lean_ctor_set(v___x_1745_, 1, v___x_1744_);
v___x_1746_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3);
v___x_1747_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1747_, 0, v___x_1745_);
lean_ctor_set(v___x_1747_, 1, v___x_1746_);
v___x_1748_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1742_);
lean_dec(v_a_1742_);
v___x_1749_ = lean_box(0);
v___x_1750_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1748_, v___x_1749_);
v___x_1751_ = l_Lean_MessageData_ofList(v___x_1750_);
v___x_1752_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1752_, 0, v___x_1747_);
lean_ctor_set(v___x_1752_, 1, v___x_1751_);
v___x_1753_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1737_, v___x_1752_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
if (lean_ptr_tag(v___x_1753_) == 0)
{
lean_dec_ref_known(v___x_1753_, 1);
v___y_1712_ = v___y_1692_;
v___y_1713_ = v___y_1693_;
v___y_1714_ = v___y_1694_;
v___y_1715_ = v___y_1695_;
v___y_1716_ = v___y_1696_;
v___y_1717_ = v___y_1697_;
v___y_1718_ = v___y_1698_;
v___y_1719_ = v___y_1699_;
v___y_1720_ = v___y_1700_;
v___y_1721_ = v___y_1701_;
goto v___jp_1711_;
}
else
{
return v___x_1753_;
}
}
else
{
lean_object* v_a_1754_; lean_object* v___x_1756_; uint8_t v_isShared_1757_; uint8_t v_isSharedCheck_1761_; 
v_a_1754_ = lean_ctor_get(v___x_1741_, 0);
v_isSharedCheck_1761_ = !lean_is_exclusive(v___x_1741_);
if (v_isSharedCheck_1761_ == 0)
{
v___x_1756_ = v___x_1741_;
v_isShared_1757_ = v_isSharedCheck_1761_;
goto v_resetjp_1755_;
}
else
{
lean_inc(v_a_1754_);
lean_dec(v___x_1741_);
v___x_1756_ = lean_box(0);
v_isShared_1757_ = v_isSharedCheck_1761_;
goto v_resetjp_1755_;
}
v_resetjp_1755_:
{
lean_object* v___x_1759_; 
if (v_isShared_1757_ == 0)
{
v___x_1759_ = v___x_1756_;
goto v_reusejp_1758_;
}
else
{
lean_object* v_reuseFailAlloc_1760_; 
v_reuseFailAlloc_1760_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1760_, 0, v_a_1754_);
v___x_1759_ = v_reuseFailAlloc_1760_;
goto v_reusejp_1758_;
}
v_reusejp_1758_:
{
return v___x_1759_;
}
}
}
}
else
{
return v___x_1740_;
}
}
}
v___jp_1711_:
{
lean_object* v___x_1722_; 
v___x_1722_ = l_Lean_Meta_Grind_getParents___redArg(v_a_1710_, v___y_1712_);
if (lean_ptr_tag(v___x_1722_) == 0)
{
lean_object* v_a_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; 
v_a_1723_ = lean_ctor_get(v___x_1722_, 0);
lean_inc(v_a_1723_);
lean_dec_ref_known(v___x_1722_, 1);
v___x_1724_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1723_);
lean_dec(v_a_1723_);
v___x_1725_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1686_, v_lams_1687_, v___x_1724_, v___x_1724_, v___x_1709_, v___y_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_);
lean_dec(v___x_1724_);
if (lean_ptr_tag(v___x_1725_) == 0)
{
size_t v___x_1726_; size_t v___x_1727_; lean_object* v___x_1728_; 
lean_dec_ref_known(v___x_1725_, 1);
v___x_1726_ = ((size_t)1ULL);
v___x_1727_ = lean_usize_add(v_i_1690_, v___x_1726_);
v___x_1728_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(v_a_1686_, v_lams_1687_, v_as_1688_, v_sz_1689_, v___x_1727_, v___x_1709_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_);
return v___x_1728_;
}
else
{
return v___x_1725_;
}
}
else
{
lean_object* v_a_1729_; lean_object* v___x_1731_; uint8_t v_isShared_1732_; uint8_t v_isSharedCheck_1736_; 
v_a_1729_ = lean_ctor_get(v___x_1722_, 0);
v_isSharedCheck_1736_ = !lean_is_exclusive(v___x_1722_);
if (v_isSharedCheck_1736_ == 0)
{
v___x_1731_ = v___x_1722_;
v_isShared_1732_ = v_isSharedCheck_1736_;
goto v_resetjp_1730_;
}
else
{
lean_inc(v_a_1729_);
lean_dec(v___x_1722_);
v___x_1731_ = lean_box(0);
v_isShared_1732_ = v_isSharedCheck_1736_;
goto v_resetjp_1730_;
}
v_resetjp_1730_:
{
lean_object* v___x_1734_; 
if (v_isShared_1732_ == 0)
{
v___x_1734_ = v___x_1731_;
goto v_reusejp_1733_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v_a_1729_);
v___x_1734_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1733_;
}
v_reusejp_1733_:
{
return v___x_1734_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3___boxed(lean_object** _args){
lean_object* v_a_1762_ = _args[0];
lean_object* v_lams_1763_ = _args[1];
lean_object* v_as_1764_ = _args[2];
lean_object* v_sz_1765_ = _args[3];
lean_object* v_i_1766_ = _args[4];
lean_object* v_b_1767_ = _args[5];
lean_object* v___y_1768_ = _args[6];
lean_object* v___y_1769_ = _args[7];
lean_object* v___y_1770_ = _args[8];
lean_object* v___y_1771_ = _args[9];
lean_object* v___y_1772_ = _args[10];
lean_object* v___y_1773_ = _args[11];
lean_object* v___y_1774_ = _args[12];
lean_object* v___y_1775_ = _args[13];
lean_object* v___y_1776_ = _args[14];
lean_object* v___y_1777_ = _args[15];
lean_object* v___y_1778_ = _args[16];
_start:
{
size_t v_sz_boxed_1779_; size_t v_i_boxed_1780_; lean_object* v_res_1781_; 
v_sz_boxed_1779_ = lean_unbox_usize(v_sz_1765_);
lean_dec(v_sz_1765_);
v_i_boxed_1780_ = lean_unbox_usize(v_i_1766_);
lean_dec(v_i_1766_);
v_res_1781_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(v_a_1762_, v_lams_1763_, v_as_1764_, v_sz_boxed_1779_, v_i_boxed_1780_, v_b_1767_, v___y_1768_, v___y_1769_, v___y_1770_, v___y_1771_, v___y_1772_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_, v___y_1777_);
lean_dec(v___y_1777_);
lean_dec_ref(v___y_1776_);
lean_dec(v___y_1775_);
lean_dec_ref(v___y_1774_);
lean_dec(v___y_1773_);
lean_dec_ref(v___y_1772_);
lean_dec(v___y_1771_);
lean_dec_ref(v___y_1770_);
lean_dec(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v_as_1764_);
lean_dec_ref(v_lams_1763_);
lean_dec_ref(v_a_1762_);
return v_res_1781_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBeta___closed__1(void){
_start:
{
lean_object* v___x_1783_; lean_object* v___x_1784_; 
v___x_1783_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBeta___closed__0));
v___x_1784_ = l_Lean_stringToMessageData(v___x_1783_);
return v___x_1784_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBeta___closed__3(void){
_start:
{
lean_object* v___x_1786_; lean_object* v___x_1787_; 
v___x_1786_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBeta___closed__2));
v___x_1787_ = l_Lean_stringToMessageData(v___x_1786_);
return v___x_1787_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBeta(lean_object* v_lams_1788_, lean_object* v_fns_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_, lean_object* v_a_1798_, lean_object* v_a_1799_){
_start:
{
lean_object* v___x_1801_; lean_object* v___x_1802_; uint8_t v___x_1803_; 
v___x_1801_ = lean_array_get_size(v_lams_1788_);
v___x_1802_ = lean_unsigned_to_nat(0u);
v___x_1803_ = lean_nat_dec_eq(v___x_1801_, v___x_1802_);
if (v___x_1803_ == 0)
{
lean_object* v___x_1804_; lean_object* v___x_1805_; lean_object* v___x_1806_; lean_object* v___x_1807_; lean_object* v___x_1808_; lean_object* v___x_1809_; 
v___x_1804_ = l_Lean_instInhabitedExpr;
v___x_1805_ = lean_unsigned_to_nat(1u);
v___x_1806_ = lean_nat_sub(v___x_1801_, v___x_1805_);
v___x_1807_ = lean_array_get_borrowed(v___x_1804_, v_lams_1788_, v___x_1806_);
lean_dec(v___x_1806_);
v___x_1808_ = lean_st_ref_get(v_a_1790_);
lean_inc(v___x_1807_);
v___x_1809_ = l_Lean_Meta_Grind_Goal_getRoot(v___x_1808_, v___x_1807_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_);
lean_dec(v___x_1808_);
if (lean_ptr_tag(v___x_1809_) == 0)
{
lean_object* v_a_1810_; lean_object* v___y_1812_; lean_object* v___y_1813_; lean_object* v___y_1814_; lean_object* v___y_1815_; lean_object* v___y_1816_; lean_object* v___y_1817_; lean_object* v___y_1818_; lean_object* v___y_1819_; lean_object* v___y_1820_; lean_object* v___y_1821_; lean_object* v_toCold_1834_; lean_object* v_options_1835_; uint8_t v_hasTrace_1836_; 
v_a_1810_ = lean_ctor_get(v___x_1809_, 0);
lean_inc(v_a_1810_);
lean_dec_ref_known(v___x_1809_, 1);
v_toCold_1834_ = lean_ctor_get(v_a_1798_, 0);
v_options_1835_ = lean_ctor_get(v_toCold_1834_, 2);
v_hasTrace_1836_ = lean_ctor_get_uint8(v_options_1835_, sizeof(void*)*1);
if (v_hasTrace_1836_ == 0)
{
v___y_1812_ = v_a_1790_;
v___y_1813_ = v_a_1791_;
v___y_1814_ = v_a_1792_;
v___y_1815_ = v_a_1793_;
v___y_1816_ = v_a_1794_;
v___y_1817_ = v_a_1795_;
v___y_1818_ = v_a_1796_;
v___y_1819_ = v_a_1797_;
v___y_1820_ = v_a_1798_;
v___y_1821_ = v_a_1799_;
goto v___jp_1811_;
}
else
{
lean_object* v_inheritedTraceOptions_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; uint8_t v___x_1840_; 
v_inheritedTraceOptions_1837_ = lean_ctor_get(v_toCold_1834_, 11);
v___x_1838_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1839_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1840_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1837_, v_options_1835_, v___x_1839_);
if (v___x_1840_ == 0)
{
v___y_1812_ = v_a_1790_;
v___y_1813_ = v_a_1791_;
v___y_1814_ = v_a_1792_;
v___y_1815_ = v_a_1793_;
v___y_1816_ = v_a_1794_;
v___y_1817_ = v_a_1795_;
v___y_1818_ = v_a_1796_;
v___y_1819_ = v_a_1797_;
v___y_1820_ = v_a_1798_;
v___y_1821_ = v_a_1799_;
goto v___jp_1811_;
}
else
{
lean_object* v___x_1841_; 
v___x_1841_ = l_Lean_Meta_Grind_updateLastTag(v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_);
if (lean_ptr_tag(v___x_1841_) == 0)
{
lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; lean_object* v___x_1848_; lean_object* v___x_1849_; lean_object* v___x_1850_; lean_object* v___x_1851_; lean_object* v___x_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; 
lean_dec_ref_known(v___x_1841_, 1);
v___x_1842_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBeta___closed__1, &l_Lean_Meta_Grind_propagateBeta___closed__1_once, _init_l_Lean_Meta_Grind_propagateBeta___closed__1);
lean_inc_ref(v_fns_1789_);
v___x_1843_ = lean_array_to_list(v_fns_1789_);
v___x_1844_ = lean_box(0);
v___x_1845_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1843_, v___x_1844_);
v___x_1846_ = l_Lean_MessageData_ofList(v___x_1845_);
v___x_1847_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1847_, 0, v___x_1842_);
lean_ctor_set(v___x_1847_, 1, v___x_1846_);
v___x_1848_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBeta___closed__3, &l_Lean_Meta_Grind_propagateBeta___closed__3_once, _init_l_Lean_Meta_Grind_propagateBeta___closed__3);
v___x_1849_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1849_, 0, v___x_1847_);
lean_ctor_set(v___x_1849_, 1, v___x_1848_);
lean_inc_ref(v_lams_1788_);
v___x_1850_ = lean_array_to_list(v_lams_1788_);
v___x_1851_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1850_, v___x_1844_);
v___x_1852_ = l_Lean_MessageData_ofList(v___x_1851_);
v___x_1853_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1853_, 0, v___x_1849_);
lean_ctor_set(v___x_1853_, 1, v___x_1852_);
v___x_1854_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1838_, v___x_1853_, v_a_1796_, v_a_1797_, v_a_1798_, v_a_1799_);
if (lean_ptr_tag(v___x_1854_) == 0)
{
lean_dec_ref_known(v___x_1854_, 1);
v___y_1812_ = v_a_1790_;
v___y_1813_ = v_a_1791_;
v___y_1814_ = v_a_1792_;
v___y_1815_ = v_a_1793_;
v___y_1816_ = v_a_1794_;
v___y_1817_ = v_a_1795_;
v___y_1818_ = v_a_1796_;
v___y_1819_ = v_a_1797_;
v___y_1820_ = v_a_1798_;
v___y_1821_ = v_a_1799_;
goto v___jp_1811_;
}
else
{
lean_dec(v_a_1810_);
lean_dec_ref(v_fns_1789_);
lean_dec_ref(v_lams_1788_);
return v___x_1854_;
}
}
else
{
lean_dec(v_a_1810_);
lean_dec_ref(v_fns_1789_);
lean_dec_ref(v_lams_1788_);
return v___x_1841_;
}
}
}
v___jp_1811_:
{
lean_object* v___x_1822_; size_t v_sz_1823_; size_t v___x_1824_; lean_object* v___x_1825_; 
v___x_1822_ = lean_box(0);
v_sz_1823_ = lean_array_size(v_fns_1789_);
v___x_1824_ = ((size_t)0ULL);
v___x_1825_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(v_a_1810_, v_lams_1788_, v_fns_1789_, v_sz_1823_, v___x_1824_, v___x_1822_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_, v___y_1816_, v___y_1817_, v___y_1818_, v___y_1819_, v___y_1820_, v___y_1821_);
lean_dec_ref(v_fns_1789_);
lean_dec_ref(v_lams_1788_);
lean_dec(v_a_1810_);
if (lean_ptr_tag(v___x_1825_) == 0)
{
lean_object* v___x_1827_; uint8_t v_isShared_1828_; uint8_t v_isSharedCheck_1832_; 
v_isSharedCheck_1832_ = !lean_is_exclusive(v___x_1825_);
if (v_isSharedCheck_1832_ == 0)
{
lean_object* v_unused_1833_; 
v_unused_1833_ = lean_ctor_get(v___x_1825_, 0);
lean_dec(v_unused_1833_);
v___x_1827_ = v___x_1825_;
v_isShared_1828_ = v_isSharedCheck_1832_;
goto v_resetjp_1826_;
}
else
{
lean_dec(v___x_1825_);
v___x_1827_ = lean_box(0);
v_isShared_1828_ = v_isSharedCheck_1832_;
goto v_resetjp_1826_;
}
v_resetjp_1826_:
{
lean_object* v___x_1830_; 
if (v_isShared_1828_ == 0)
{
lean_ctor_set(v___x_1827_, 0, v___x_1822_);
v___x_1830_ = v___x_1827_;
goto v_reusejp_1829_;
}
else
{
lean_object* v_reuseFailAlloc_1831_; 
v_reuseFailAlloc_1831_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1831_, 0, v___x_1822_);
v___x_1830_ = v_reuseFailAlloc_1831_;
goto v_reusejp_1829_;
}
v_reusejp_1829_:
{
return v___x_1830_;
}
}
}
else
{
return v___x_1825_;
}
}
}
else
{
lean_object* v_a_1855_; lean_object* v___x_1857_; uint8_t v_isShared_1858_; uint8_t v_isSharedCheck_1862_; 
lean_dec_ref(v_fns_1789_);
lean_dec_ref(v_lams_1788_);
v_a_1855_ = lean_ctor_get(v___x_1809_, 0);
v_isSharedCheck_1862_ = !lean_is_exclusive(v___x_1809_);
if (v_isSharedCheck_1862_ == 0)
{
v___x_1857_ = v___x_1809_;
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
else
{
lean_inc(v_a_1855_);
lean_dec(v___x_1809_);
v___x_1857_ = lean_box(0);
v_isShared_1858_ = v_isSharedCheck_1862_;
goto v_resetjp_1856_;
}
v_resetjp_1856_:
{
lean_object* v___x_1860_; 
if (v_isShared_1858_ == 0)
{
v___x_1860_ = v___x_1857_;
goto v_reusejp_1859_;
}
else
{
lean_object* v_reuseFailAlloc_1861_; 
v_reuseFailAlloc_1861_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1861_, 0, v_a_1855_);
v___x_1860_ = v_reuseFailAlloc_1861_;
goto v_reusejp_1859_;
}
v_reusejp_1859_:
{
return v___x_1860_;
}
}
}
}
else
{
lean_object* v___x_1863_; lean_object* v___x_1864_; 
lean_dec_ref(v_fns_1789_);
lean_dec_ref(v_lams_1788_);
v___x_1863_ = lean_box(0);
v___x_1864_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1864_, 0, v___x_1863_);
return v___x_1864_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBeta___boxed(lean_object* v_lams_1865_, lean_object* v_fns_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_, lean_object* v_a_1871_, lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_a_1874_, lean_object* v_a_1875_, lean_object* v_a_1876_, lean_object* v_a_1877_){
_start:
{
lean_object* v_res_1878_; 
v_res_1878_ = l_Lean_Meta_Grind_propagateBeta(v_lams_1865_, v_fns_1866_, v_a_1867_, v_a_1868_, v_a_1869_, v_a_1870_, v_a_1871_, v_a_1872_, v_a_1873_, v_a_1874_, v_a_1875_, v_a_1876_);
lean_dec(v_a_1876_);
lean_dec_ref(v_a_1875_);
lean_dec(v_a_1874_);
lean_dec_ref(v_a_1873_);
lean_dec(v_a_1872_);
lean_dec_ref(v_a_1871_);
lean_dec(v_a_1870_);
lean_dec_ref(v_a_1869_);
lean_dec(v_a_1868_);
lean_dec(v_a_1867_);
return v_res_1878_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0(lean_object* v_a_1879_, lean_object* v_a_1880_, lean_object* v_lams_1881_, lean_object* v_inst_1882_, lean_object* v_a_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_){
_start:
{
lean_object* v___x_1895_; 
v___x_1895_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_a_1879_, v_a_1880_, v_lams_1881_, v_a_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_, v___y_1891_, v___y_1892_, v___y_1893_);
return v___x_1895_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___boxed(lean_object* v_a_1896_, lean_object* v_a_1897_, lean_object* v_lams_1898_, lean_object* v_inst_1899_, lean_object* v_a_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_, lean_object* v___y_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_){
_start:
{
lean_object* v_res_1912_; 
v_res_1912_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0(v_a_1896_, v_a_1897_, v_lams_1898_, v_inst_1899_, v_a_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_, v___y_1908_, v___y_1909_, v___y_1910_);
lean_dec(v___y_1910_);
lean_dec_ref(v___y_1909_);
lean_dec(v___y_1908_);
lean_dec_ref(v___y_1907_);
lean_dec(v___y_1906_);
lean_dec_ref(v___y_1905_);
lean_dec(v___y_1904_);
lean_dec_ref(v___y_1903_);
lean_dec(v___y_1902_);
lean_dec(v___y_1901_);
lean_dec_ref(v_lams_1898_);
lean_dec_ref(v_a_1897_);
lean_dec_ref(v_a_1896_);
return v_res_1912_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1(lean_object* v_a_1913_, lean_object* v_lams_1914_, lean_object* v_as_1915_, lean_object* v_as_x27_1916_, lean_object* v_b_1917_, lean_object* v_a_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_, lean_object* v___y_1922_, lean_object* v___y_1923_, lean_object* v___y_1924_, lean_object* v___y_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_){
_start:
{
lean_object* v___x_1930_; 
v___x_1930_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1913_, v_lams_1914_, v_as_1915_, v_as_x27_1916_, v_b_1917_, v___y_1919_, v___y_1920_, v___y_1921_, v___y_1922_, v___y_1923_, v___y_1924_, v___y_1925_, v___y_1926_, v___y_1927_, v___y_1928_);
return v___x_1930_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___boxed(lean_object** _args){
lean_object* v_a_1931_ = _args[0];
lean_object* v_lams_1932_ = _args[1];
lean_object* v_as_1933_ = _args[2];
lean_object* v_as_x27_1934_ = _args[3];
lean_object* v_b_1935_ = _args[4];
lean_object* v_a_1936_ = _args[5];
lean_object* v___y_1937_ = _args[6];
lean_object* v___y_1938_ = _args[7];
lean_object* v___y_1939_ = _args[8];
lean_object* v___y_1940_ = _args[9];
lean_object* v___y_1941_ = _args[10];
lean_object* v___y_1942_ = _args[11];
lean_object* v___y_1943_ = _args[12];
lean_object* v___y_1944_ = _args[13];
lean_object* v___y_1945_ = _args[14];
lean_object* v___y_1946_ = _args[15];
lean_object* v___y_1947_ = _args[16];
_start:
{
lean_object* v_res_1948_; 
v_res_1948_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1(v_a_1931_, v_lams_1932_, v_as_1933_, v_as_x27_1934_, v_b_1935_, v_a_1936_, v___y_1937_, v___y_1938_, v___y_1939_, v___y_1940_, v___y_1941_, v___y_1942_, v___y_1943_, v___y_1944_, v___y_1945_, v___y_1946_);
lean_dec(v___y_1946_);
lean_dec_ref(v___y_1945_);
lean_dec(v___y_1944_);
lean_dec_ref(v___y_1943_);
lean_dec(v___y_1942_);
lean_dec_ref(v___y_1941_);
lean_dec(v___y_1940_);
lean_dec_ref(v___y_1939_);
lean_dec(v___y_1938_);
lean_dec(v___y_1937_);
lean_dec(v_as_x27_1934_);
lean_dec(v_as_1933_);
lean_dec_ref(v_lams_1932_);
lean_dec_ref(v_a_1931_);
return v_res_1948_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1(lean_object* v_a_1949_, lean_object* v_lams_1950_, lean_object* v_as_1951_, lean_object* v_as_x27_1952_, lean_object* v_b_1953_, lean_object* v_a_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_, lean_object* v___y_1964_){
_start:
{
lean_object* v___x_1966_; 
v___x_1966_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1949_, v_lams_1950_, v_as_x27_1952_, v_b_1953_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_, v___y_1964_);
return v___x_1966_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___boxed(lean_object** _args){
lean_object* v_a_1967_ = _args[0];
lean_object* v_lams_1968_ = _args[1];
lean_object* v_as_1969_ = _args[2];
lean_object* v_as_x27_1970_ = _args[3];
lean_object* v_b_1971_ = _args[4];
lean_object* v_a_1972_ = _args[5];
lean_object* v___y_1973_ = _args[6];
lean_object* v___y_1974_ = _args[7];
lean_object* v___y_1975_ = _args[8];
lean_object* v___y_1976_ = _args[9];
lean_object* v___y_1977_ = _args[10];
lean_object* v___y_1978_ = _args[11];
lean_object* v___y_1979_ = _args[12];
lean_object* v___y_1980_ = _args[13];
lean_object* v___y_1981_ = _args[14];
lean_object* v___y_1982_ = _args[15];
lean_object* v___y_1983_ = _args[16];
_start:
{
lean_object* v_res_1984_; 
v_res_1984_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1(v_a_1967_, v_lams_1968_, v_as_1969_, v_as_x27_1970_, v_b_1971_, v_a_1972_, v___y_1973_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_, v___y_1978_, v___y_1979_, v___y_1980_, v___y_1981_, v___y_1982_);
lean_dec(v___y_1982_);
lean_dec_ref(v___y_1981_);
lean_dec(v___y_1980_);
lean_dec_ref(v___y_1979_);
lean_dec(v___y_1978_);
lean_dec_ref(v___y_1977_);
lean_dec(v___y_1976_);
lean_dec_ref(v___y_1975_);
lean_dec(v___y_1974_);
lean_dec(v___y_1973_);
lean_dec(v_as_x27_1970_);
lean_dec(v_as_1969_);
lean_dec_ref(v_lams_1968_);
lean_dec_ref(v_a_1967_);
return v_res_1984_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(lean_object* v_d_1988_, lean_object* v_as_1989_, size_t v_sz_1990_, size_t v_i_1991_, lean_object* v_b_1992_){
_start:
{
lean_object* v_a_1994_; uint8_t v___x_1998_; 
v___x_1998_ = lean_usize_dec_lt(v_i_1991_, v_sz_1990_);
if (v___x_1998_ == 0)
{
lean_inc_ref(v_b_1992_);
return v_b_1992_;
}
else
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v_a_2001_; 
v___x_1999_ = lean_box(0);
v___x_2000_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0));
v_a_2001_ = lean_array_uget_borrowed(v_as_1989_, v_i_1991_);
if (lean_obj_tag(v_a_2001_) == 6)
{
lean_object* v_binderType_2002_; size_t v___x_2003_; size_t v___x_2004_; uint8_t v___x_2005_; 
v_binderType_2002_ = lean_ctor_get(v_a_2001_, 1);
v___x_2003_ = lean_ptr_addr(v_d_1988_);
v___x_2004_ = lean_ptr_addr(v_binderType_2002_);
v___x_2005_ = lean_usize_dec_eq(v___x_2003_, v___x_2004_);
if (v___x_2005_ == 0)
{
v_a_1994_ = v___x_2000_;
goto v___jp_1993_;
}
else
{
lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; 
lean_inc_ref(v_a_2001_);
v___x_2006_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2006_, 0, v_a_2001_);
v___x_2007_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2007_, 0, v___x_2006_);
v___x_2008_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2008_, 0, v___x_2007_);
lean_ctor_set(v___x_2008_, 1, v___x_1999_);
return v___x_2008_;
}
}
else
{
v_a_1994_ = v___x_2000_;
goto v___jp_1993_;
}
}
v___jp_1993_:
{
size_t v___x_1995_; size_t v___x_1996_; 
v___x_1995_ = ((size_t)1ULL);
v___x_1996_ = lean_usize_add(v_i_1991_, v___x_1995_);
v_i_1991_ = v___x_1996_;
v_b_1992_ = v_a_1994_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___boxed(lean_object* v_d_2009_, lean_object* v_as_2010_, lean_object* v_sz_2011_, lean_object* v_i_2012_, lean_object* v_b_2013_){
_start:
{
size_t v_sz_boxed_2014_; size_t v_i_boxed_2015_; lean_object* v_res_2016_; 
v_sz_boxed_2014_ = lean_unbox_usize(v_sz_2011_);
lean_dec(v_sz_2011_);
v_i_boxed_2015_ = lean_unbox_usize(v_i_2012_);
lean_dec(v_i_2012_);
v_res_2016_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(v_d_2009_, v_as_2010_, v_sz_boxed_2014_, v_i_boxed_2015_, v_b_2013_);
lean_dec_ref(v_b_2013_);
lean_dec_ref(v_as_2010_);
lean_dec_ref(v_d_2009_);
return v_res_2016_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(lean_object* v_lams_2017_, lean_object* v_d_2018_){
_start:
{
lean_object* v___x_2019_; lean_object* v___x_2020_; size_t v_sz_2021_; size_t v___x_2022_; lean_object* v___x_2023_; lean_object* v_fst_2024_; 
v___x_2019_ = lean_box(0);
v___x_2020_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0));
v_sz_2021_ = lean_array_size(v_lams_2017_);
v___x_2022_ = ((size_t)0ULL);
v___x_2023_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(v_d_2018_, v_lams_2017_, v_sz_2021_, v___x_2022_, v___x_2020_);
v_fst_2024_ = lean_ctor_get(v___x_2023_, 0);
lean_inc(v_fst_2024_);
lean_dec_ref(v___x_2023_);
if (!lean_is_scalar(v_fst_2024_))
{
lean_object* v_val_2025_; 
v_val_2025_ = lean_ctor_get(v_fst_2024_, 0);
lean_inc(v_val_2025_);
lean_dec_ref_known(v_fst_2024_, 1);
return v_val_2025_;
}
else
{
return v___x_2019_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f___boxed(lean_object* v_lams_2026_, lean_object* v_d_2027_){
_start:
{
lean_object* v_res_2028_; 
v_res_2028_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(v_lams_2026_, v_d_2027_);
lean_dec_ref(v_d_2027_);
lean_dec_ref(v_lams_2026_);
return v_res_2028_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(lean_object* v_lams_u2082_2039_, lean_object* v_as_2040_, size_t v_sz_2041_, size_t v_i_2042_, lean_object* v_b_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_, lean_object* v___y_2047_, lean_object* v___y_2048_, lean_object* v___y_2049_, lean_object* v___y_2050_, lean_object* v___y_2051_, lean_object* v___y_2052_, lean_object* v___y_2053_){
_start:
{
lean_object* v_a_2056_; uint8_t v___x_2060_; 
v___x_2060_ = lean_usize_dec_lt(v_i_2042_, v_sz_2041_);
if (v___x_2060_ == 0)
{
lean_object* v___x_2061_; 
v___x_2061_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2061_, 0, v_b_2043_);
return v___x_2061_;
}
else
{
lean_object* v___x_2062_; lean_object* v_a_2063_; 
v___x_2062_ = lean_box(0);
v_a_2063_ = lean_array_uget_borrowed(v_as_2040_, v_i_2042_);
if (lean_obj_tag(v_a_2063_) == 6)
{
lean_object* v_binderType_2064_; lean_object* v_body_2065_; lean_object* v___x_2066_; 
v_binderType_2064_ = lean_ctor_get(v_a_2063_, 1);
v_body_2065_ = lean_ctor_get(v_a_2063_, 2);
lean_inc_ref(v_binderType_2064_);
v___x_2066_ = l_Lean_Meta_getLevel(v_binderType_2064_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
if (lean_ptr_tag(v___x_2066_) == 0)
{
lean_object* v_a_2067_; lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; 
v_a_2067_ = lean_ctor_get(v___x_2066_, 0);
lean_inc(v_a_2067_);
lean_dec_ref_known(v___x_2066_, 1);
v___x_2068_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__1));
v___x_2069_ = lean_box(0);
v___x_2070_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2070_, 0, v_a_2067_);
lean_ctor_set(v___x_2070_, 1, v___x_2069_);
lean_inc_ref(v___x_2070_);
v___x_2071_ = l_Lean_mkConst(v___x_2068_, v___x_2070_);
lean_inc_ref(v_binderType_2064_);
v___x_2072_ = l_Lean_Expr_app___override(v___x_2071_, v_binderType_2064_);
v___x_2073_ = lean_box(0);
v___x_2074_ = l_Lean_Meta_synthInstance_x3f(v___x_2072_, v___x_2073_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
if (lean_ptr_tag(v___x_2074_) == 0)
{
lean_object* v_a_2075_; 
v_a_2075_ = lean_ctor_get(v___x_2074_, 0);
lean_inc(v_a_2075_);
lean_dec_ref_known(v___x_2074_, 1);
if (lean_obj_tag(v_a_2075_) == 1)
{
lean_object* v_val_2076_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___y_2080_; lean_object* v___y_2081_; lean_object* v___y_2082_; lean_object* v___y_2083_; lean_object* v___y_2084_; lean_object* v___y_2085_; lean_object* v___y_2086_; lean_object* v___y_2087_; uint8_t v___x_2139_; 
v_val_2076_ = lean_ctor_get(v_a_2075_, 0);
lean_inc(v_val_2076_);
lean_dec_ref_known(v_a_2075_, 1);
v___x_2139_ = l_Lean_Expr_hasLooseBVars(v_body_2065_);
if (v___x_2139_ == 0)
{
v___y_2078_ = v___y_2044_;
v___y_2079_ = v___y_2045_;
v___y_2080_ = v___y_2046_;
v___y_2081_ = v___y_2047_;
v___y_2082_ = v___y_2048_;
v___y_2083_ = v___y_2049_;
v___y_2084_ = v___y_2050_;
v___y_2085_ = v___y_2051_;
v___y_2086_ = v___y_2052_;
v___y_2087_ = v___y_2053_;
goto v___jp_2077_;
}
else
{
lean_object* v___x_2140_; lean_object* v___x_2141_; lean_object* v___x_2142_; lean_object* v___x_2143_; 
v___x_2140_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__5));
lean_inc_ref(v___x_2070_);
v___x_2141_ = l_Lean_mkConst(v___x_2140_, v___x_2070_);
lean_inc_ref(v_binderType_2064_);
v___x_2142_ = l_Lean_Expr_app___override(v___x_2141_, v_binderType_2064_);
v___x_2143_ = l_Lean_Meta_synthInstance_x3f(v___x_2142_, v___x_2073_, v___y_2050_, v___y_2051_, v___y_2052_, v___y_2053_);
if (lean_ptr_tag(v___x_2143_) == 0)
{
lean_object* v_a_2144_; 
v_a_2144_ = lean_ctor_get(v___x_2143_, 0);
lean_inc(v_a_2144_);
lean_dec_ref_known(v___x_2143_, 1);
if (!lean_is_scalar(v_a_2144_))
{
lean_dec_ref_known(v_a_2144_, 1);
v___y_2078_ = v___y_2044_;
v___y_2079_ = v___y_2045_;
v___y_2080_ = v___y_2046_;
v___y_2081_ = v___y_2047_;
v___y_2082_ = v___y_2048_;
v___y_2083_ = v___y_2049_;
v___y_2084_ = v___y_2050_;
v___y_2085_ = v___y_2051_;
v___y_2086_ = v___y_2052_;
v___y_2087_ = v___y_2053_;
goto v___jp_2077_;
}
else
{
lean_dec(v_val_2076_);
lean_dec_ref_known(v___x_2070_, 2);
v_a_2056_ = v___x_2062_;
goto v___jp_2055_;
}
}
else
{
lean_object* v_a_2145_; lean_object* v___x_2147_; uint8_t v_isShared_2148_; uint8_t v_isSharedCheck_2152_; 
lean_dec(v_val_2076_);
lean_dec_ref_known(v___x_2070_, 2);
v_a_2145_ = lean_ctor_get(v___x_2143_, 0);
v_isSharedCheck_2152_ = !lean_is_exclusive(v___x_2143_);
if (v_isSharedCheck_2152_ == 0)
{
v___x_2147_ = v___x_2143_;
v_isShared_2148_ = v_isSharedCheck_2152_;
goto v_resetjp_2146_;
}
else
{
lean_inc(v_a_2145_);
lean_dec(v___x_2143_);
v___x_2147_ = lean_box(0);
v_isShared_2148_ = v_isSharedCheck_2152_;
goto v_resetjp_2146_;
}
v_resetjp_2146_:
{
lean_object* v___x_2150_; 
if (v_isShared_2148_ == 0)
{
v___x_2150_ = v___x_2147_;
goto v_reusejp_2149_;
}
else
{
lean_object* v_reuseFailAlloc_2151_; 
v_reuseFailAlloc_2151_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2151_, 0, v_a_2145_);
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
v___jp_2077_:
{
lean_object* v___x_2088_; 
v___x_2088_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(v_lams_u2082_2039_, v_binderType_2064_);
if (lean_obj_tag(v___x_2088_) == 1)
{
lean_object* v_val_2089_; 
v_val_2089_ = lean_ctor_get(v___x_2088_, 0);
lean_inc(v_val_2089_);
lean_dec_ref_known(v___x_2088_, 1);
if (lean_obj_tag(v_val_2089_) == 6)
{
lean_object* v_body_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; 
v_body_2090_ = lean_ctor_get(v_val_2089_, 2);
v___x_2091_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__3));
v___x_2092_ = l_Lean_mkConst(v___x_2091_, v___x_2070_);
lean_inc_ref(v_binderType_2064_);
v___x_2093_ = l_Lean_mkAppB(v___x_2092_, v_binderType_2064_, v_val_2076_);
v___x_2094_ = l_Lean_Meta_Grind_preprocessLight___redArg(v___x_2093_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
if (lean_ptr_tag(v___x_2094_) == 0)
{
lean_object* v_a_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; 
v_a_2095_ = lean_ctor_get(v___x_2094_, 0);
lean_inc(v_a_2095_);
lean_dec_ref_known(v___x_2094_, 1);
v___x_2096_ = lean_expr_instantiate1(v_body_2065_, v_a_2095_);
v___x_2097_ = lean_expr_instantiate1(v_body_2090_, v_a_2095_);
lean_inc_ref(v_a_2063_);
v___x_2098_ = lean_grind_mk_eq_proof(v_a_2063_, v_val_2089_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
if (lean_ptr_tag(v___x_2098_) == 0)
{
lean_object* v_a_2099_; lean_object* v___x_2100_; 
v_a_2099_ = lean_ctor_get(v___x_2098_, 0);
lean_inc(v_a_2099_);
lean_dec_ref_known(v___x_2098_, 1);
v___x_2100_ = l_Lean_Meta_mkCongrFun(v_a_2099_, v_a_2095_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
if (lean_ptr_tag(v___x_2100_) == 0)
{
lean_object* v_a_2101_; lean_object* v___x_2102_; 
v_a_2101_ = lean_ctor_get(v___x_2100_, 0);
lean_inc(v_a_2101_);
lean_dec_ref_known(v___x_2100_, 1);
v___x_2102_ = l_Lean_Meta_mkEq(v___x_2096_, v___x_2097_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
if (lean_ptr_tag(v___x_2102_) == 0)
{
lean_object* v_a_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; 
v_a_2103_ = lean_ctor_get(v___x_2102_, 0);
lean_inc(v_a_2103_);
lean_dec_ref_known(v___x_2102_, 1);
v___x_2104_ = l_Lean_Meta_mkExpectedPropHint(v_a_2101_, v_a_2103_);
v___x_2105_ = lean_unsigned_to_nat(0u);
v___x_2106_ = l_Lean_Meta_Grind_pushNewFact(v___x_2104_, v___x_2105_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
if (lean_ptr_tag(v___x_2106_) == 0)
{
lean_dec_ref_known(v___x_2106_, 1);
v_a_2056_ = v___x_2062_;
goto v___jp_2055_;
}
else
{
return v___x_2106_;
}
}
else
{
lean_object* v_a_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2114_; 
lean_dec(v_a_2101_);
v_a_2107_ = lean_ctor_get(v___x_2102_, 0);
v_isSharedCheck_2114_ = !lean_is_exclusive(v___x_2102_);
if (v_isSharedCheck_2114_ == 0)
{
v___x_2109_ = v___x_2102_;
v_isShared_2110_ = v_isSharedCheck_2114_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_a_2107_);
lean_dec(v___x_2102_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2114_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v___x_2112_; 
if (v_isShared_2110_ == 0)
{
v___x_2112_ = v___x_2109_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2113_; 
v_reuseFailAlloc_2113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2113_, 0, v_a_2107_);
v___x_2112_ = v_reuseFailAlloc_2113_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
return v___x_2112_;
}
}
}
}
else
{
lean_object* v_a_2115_; lean_object* v___x_2117_; uint8_t v_isShared_2118_; uint8_t v_isSharedCheck_2122_; 
lean_dec_ref(v___x_2097_);
lean_dec_ref(v___x_2096_);
v_a_2115_ = lean_ctor_get(v___x_2100_, 0);
v_isSharedCheck_2122_ = !lean_is_exclusive(v___x_2100_);
if (v_isSharedCheck_2122_ == 0)
{
v___x_2117_ = v___x_2100_;
v_isShared_2118_ = v_isSharedCheck_2122_;
goto v_resetjp_2116_;
}
else
{
lean_inc(v_a_2115_);
lean_dec(v___x_2100_);
v___x_2117_ = lean_box(0);
v_isShared_2118_ = v_isSharedCheck_2122_;
goto v_resetjp_2116_;
}
v_resetjp_2116_:
{
lean_object* v___x_2120_; 
if (v_isShared_2118_ == 0)
{
v___x_2120_ = v___x_2117_;
goto v_reusejp_2119_;
}
else
{
lean_object* v_reuseFailAlloc_2121_; 
v_reuseFailAlloc_2121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2121_, 0, v_a_2115_);
v___x_2120_ = v_reuseFailAlloc_2121_;
goto v_reusejp_2119_;
}
v_reusejp_2119_:
{
return v___x_2120_;
}
}
}
}
else
{
lean_object* v_a_2123_; lean_object* v___x_2125_; uint8_t v_isShared_2126_; uint8_t v_isSharedCheck_2130_; 
lean_dec_ref(v___x_2097_);
lean_dec_ref(v___x_2096_);
lean_dec(v_a_2095_);
v_a_2123_ = lean_ctor_get(v___x_2098_, 0);
v_isSharedCheck_2130_ = !lean_is_exclusive(v___x_2098_);
if (v_isSharedCheck_2130_ == 0)
{
v___x_2125_ = v___x_2098_;
v_isShared_2126_ = v_isSharedCheck_2130_;
goto v_resetjp_2124_;
}
else
{
lean_inc(v_a_2123_);
lean_dec(v___x_2098_);
v___x_2125_ = lean_box(0);
v_isShared_2126_ = v_isSharedCheck_2130_;
goto v_resetjp_2124_;
}
v_resetjp_2124_:
{
lean_object* v___x_2128_; 
if (v_isShared_2126_ == 0)
{
v___x_2128_ = v___x_2125_;
goto v_reusejp_2127_;
}
else
{
lean_object* v_reuseFailAlloc_2129_; 
v_reuseFailAlloc_2129_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2129_, 0, v_a_2123_);
v___x_2128_ = v_reuseFailAlloc_2129_;
goto v_reusejp_2127_;
}
v_reusejp_2127_:
{
return v___x_2128_;
}
}
}
}
else
{
lean_object* v_a_2131_; lean_object* v___x_2133_; uint8_t v_isShared_2134_; uint8_t v_isSharedCheck_2138_; 
lean_dec_ref_known(v_val_2089_, 3);
v_a_2131_ = lean_ctor_get(v___x_2094_, 0);
v_isSharedCheck_2138_ = !lean_is_exclusive(v___x_2094_);
if (v_isSharedCheck_2138_ == 0)
{
v___x_2133_ = v___x_2094_;
v_isShared_2134_ = v_isSharedCheck_2138_;
goto v_resetjp_2132_;
}
else
{
lean_inc(v_a_2131_);
lean_dec(v___x_2094_);
v___x_2133_ = lean_box(0);
v_isShared_2134_ = v_isSharedCheck_2138_;
goto v_resetjp_2132_;
}
v_resetjp_2132_:
{
lean_object* v___x_2136_; 
if (v_isShared_2134_ == 0)
{
v___x_2136_ = v___x_2133_;
goto v_reusejp_2135_;
}
else
{
lean_object* v_reuseFailAlloc_2137_; 
v_reuseFailAlloc_2137_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2137_, 0, v_a_2131_);
v___x_2136_ = v_reuseFailAlloc_2137_;
goto v_reusejp_2135_;
}
v_reusejp_2135_:
{
return v___x_2136_;
}
}
}
}
else
{
lean_dec(v_val_2089_);
lean_dec(v_val_2076_);
lean_dec_ref_known(v___x_2070_, 2);
v_a_2056_ = v___x_2062_;
goto v___jp_2055_;
}
}
else
{
lean_dec(v___x_2088_);
lean_dec(v_val_2076_);
lean_dec_ref_known(v___x_2070_, 2);
v_a_2056_ = v___x_2062_;
goto v___jp_2055_;
}
}
}
else
{
lean_dec(v_a_2075_);
lean_dec_ref_known(v___x_2070_, 2);
v_a_2056_ = v___x_2062_;
goto v___jp_2055_;
}
}
else
{
lean_object* v_a_2153_; lean_object* v___x_2155_; uint8_t v_isShared_2156_; uint8_t v_isSharedCheck_2160_; 
lean_dec_ref_known(v___x_2070_, 2);
v_a_2153_ = lean_ctor_get(v___x_2074_, 0);
v_isSharedCheck_2160_ = !lean_is_exclusive(v___x_2074_);
if (v_isSharedCheck_2160_ == 0)
{
v___x_2155_ = v___x_2074_;
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
else
{
lean_inc(v_a_2153_);
lean_dec(v___x_2074_);
v___x_2155_ = lean_box(0);
v_isShared_2156_ = v_isSharedCheck_2160_;
goto v_resetjp_2154_;
}
v_resetjp_2154_:
{
lean_object* v___x_2158_; 
if (v_isShared_2156_ == 0)
{
v___x_2158_ = v___x_2155_;
goto v_reusejp_2157_;
}
else
{
lean_object* v_reuseFailAlloc_2159_; 
v_reuseFailAlloc_2159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2159_, 0, v_a_2153_);
v___x_2158_ = v_reuseFailAlloc_2159_;
goto v_reusejp_2157_;
}
v_reusejp_2157_:
{
return v___x_2158_;
}
}
}
}
else
{
lean_object* v_a_2161_; lean_object* v___x_2163_; uint8_t v_isShared_2164_; uint8_t v_isSharedCheck_2168_; 
v_a_2161_ = lean_ctor_get(v___x_2066_, 0);
v_isSharedCheck_2168_ = !lean_is_exclusive(v___x_2066_);
if (v_isSharedCheck_2168_ == 0)
{
v___x_2163_ = v___x_2066_;
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
else
{
lean_inc(v_a_2161_);
lean_dec(v___x_2066_);
v___x_2163_ = lean_box(0);
v_isShared_2164_ = v_isSharedCheck_2168_;
goto v_resetjp_2162_;
}
v_resetjp_2162_:
{
lean_object* v___x_2166_; 
if (v_isShared_2164_ == 0)
{
v___x_2166_ = v___x_2163_;
goto v_reusejp_2165_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v_a_2161_);
v___x_2166_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2165_;
}
v_reusejp_2165_:
{
return v___x_2166_;
}
}
}
}
else
{
v_a_2056_ = v___x_2062_;
goto v___jp_2055_;
}
}
v___jp_2055_:
{
size_t v___x_2057_; size_t v___x_2058_; 
v___x_2057_ = ((size_t)1ULL);
v___x_2058_ = lean_usize_add(v_i_2042_, v___x_2057_);
v_i_2042_ = v___x_2058_;
v_b_2043_ = v_a_2056_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___boxed(lean_object* v_lams_u2082_2169_, lean_object* v_as_2170_, lean_object* v_sz_2171_, lean_object* v_i_2172_, lean_object* v_b_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_){
_start:
{
size_t v_sz_boxed_2185_; size_t v_i_boxed_2186_; lean_object* v_res_2187_; 
v_sz_boxed_2185_ = lean_unbox_usize(v_sz_2171_);
lean_dec(v_sz_2171_);
v_i_boxed_2186_ = lean_unbox_usize(v_i_2172_);
lean_dec(v_i_2172_);
v_res_2187_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(v_lams_u2082_2169_, v_as_2170_, v_sz_boxed_2185_, v_i_boxed_2186_, v_b_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_, v___y_2183_);
lean_dec(v___y_2183_);
lean_dec_ref(v___y_2182_);
lean_dec(v___y_2181_);
lean_dec_ref(v___y_2180_);
lean_dec(v___y_2179_);
lean_dec_ref(v___y_2178_);
lean_dec(v___y_2177_);
lean_dec_ref(v___y_2176_);
lean_dec(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v_as_2170_);
lean_dec_ref(v_lams_u2082_2169_);
return v_res_2187_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(lean_object* v_lams_u2081_2188_, lean_object* v_lams_u2082_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_, lean_object* v_a_2193_, lean_object* v_a_2194_, lean_object* v_a_2195_, lean_object* v_a_2196_, lean_object* v_a_2197_, lean_object* v_a_2198_, lean_object* v_a_2199_){
_start:
{
lean_object* v___x_2204_; lean_object* v___x_2205_; uint8_t v___x_2206_; 
v___x_2204_ = lean_array_get_size(v_lams_u2081_2188_);
v___x_2205_ = lean_unsigned_to_nat(0u);
v___x_2206_ = lean_nat_dec_eq(v___x_2204_, v___x_2205_);
if (v___x_2206_ == 0)
{
lean_object* v___x_2207_; uint8_t v___x_2208_; 
v___x_2207_ = lean_array_get_size(v_lams_u2082_2189_);
v___x_2208_ = lean_nat_dec_eq(v___x_2207_, v___x_2205_);
if (v___x_2208_ == 0)
{
lean_object* v___x_2209_; size_t v_sz_2210_; size_t v___x_2211_; lean_object* v___x_2212_; 
v___x_2209_ = lean_box(0);
v_sz_2210_ = lean_array_size(v_lams_u2081_2188_);
v___x_2211_ = ((size_t)0ULL);
v___x_2212_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(v_lams_u2082_2189_, v_lams_u2081_2188_, v_sz_2210_, v___x_2211_, v___x_2209_, v_a_2190_, v_a_2191_, v_a_2192_, v_a_2193_, v_a_2194_, v_a_2195_, v_a_2196_, v_a_2197_, v_a_2198_, v_a_2199_);
if (lean_ptr_tag(v___x_2212_) == 0)
{
lean_object* v___x_2214_; uint8_t v_isShared_2215_; uint8_t v_isSharedCheck_2219_; 
v_isSharedCheck_2219_ = !lean_is_exclusive(v___x_2212_);
if (v_isSharedCheck_2219_ == 0)
{
lean_object* v_unused_2220_; 
v_unused_2220_ = lean_ctor_get(v___x_2212_, 0);
lean_dec(v_unused_2220_);
v___x_2214_ = v___x_2212_;
v_isShared_2215_ = v_isSharedCheck_2219_;
goto v_resetjp_2213_;
}
else
{
lean_dec(v___x_2212_);
v___x_2214_ = lean_box(0);
v_isShared_2215_ = v_isSharedCheck_2219_;
goto v_resetjp_2213_;
}
v_resetjp_2213_:
{
lean_object* v___x_2217_; 
if (v_isShared_2215_ == 0)
{
lean_ctor_set(v___x_2214_, 0, v___x_2209_);
v___x_2217_ = v___x_2214_;
goto v_reusejp_2216_;
}
else
{
lean_object* v_reuseFailAlloc_2218_; 
v_reuseFailAlloc_2218_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2218_, 0, v___x_2209_);
v___x_2217_ = v_reuseFailAlloc_2218_;
goto v_reusejp_2216_;
}
v_reusejp_2216_:
{
return v___x_2217_;
}
}
}
else
{
return v___x_2212_;
}
}
else
{
goto v___jp_2201_;
}
}
else
{
goto v___jp_2201_;
}
v___jp_2201_:
{
lean_object* v___x_2202_; lean_object* v___x_2203_; 
v___x_2202_ = lean_box(0);
v___x_2203_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2203_, 0, v___x_2202_);
return v___x_2203_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns___boxed(lean_object* v_lams_u2081_2221_, lean_object* v_lams_u2082_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_, lean_object* v_a_2228_, lean_object* v_a_2229_, lean_object* v_a_2230_, lean_object* v_a_2231_, lean_object* v_a_2232_, lean_object* v_a_2233_){
_start:
{
lean_object* v_res_2234_; 
v_res_2234_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(v_lams_u2081_2221_, v_lams_u2082_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_, v_a_2228_, v_a_2229_, v_a_2230_, v_a_2231_, v_a_2232_);
lean_dec(v_a_2232_);
lean_dec_ref(v_a_2231_);
lean_dec(v_a_2230_);
lean_dec_ref(v_a_2229_);
lean_dec(v_a_2228_);
lean_dec_ref(v_a_2227_);
lean_dec(v_a_2226_);
lean_dec_ref(v_a_2225_);
lean_dec(v_a_2224_);
lean_dec(v_a_2223_);
lean_dec_ref(v_lams_u2082_2222_);
lean_dec_ref(v_lams_u2081_2221_);
return v_res_2234_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg(lean_object* v_x_2235_){
_start:
{
uint8_t v___x_2236_; 
v___x_2236_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2235_);
return v___x_2236_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg___boxed(lean_object* v_x_2237_){
_start:
{
uint8_t v_res_2238_; lean_object* v_r_2239_; 
v_res_2238_ = l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg(v_x_2237_);
lean_dec_ref(v_x_2237_);
v_r_2239_ = lean_box(v_res_2238_);
return v_r_2239_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0(lean_object* v_00_u03b2_2240_, lean_object* v_x_2241_){
_start:
{
uint8_t v___x_2242_; 
v___x_2242_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2241_);
return v___x_2242_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___boxed(lean_object* v_00_u03b2_2243_, lean_object* v_x_2244_){
_start:
{
uint8_t v_res_2245_; lean_object* v_r_2246_; 
v_res_2245_ = l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0(v_00_u03b2_2243_, v_x_2244_);
lean_dec_ref(v_x_2244_);
v_r_2246_ = lean_box(v_res_2245_);
return v_r_2246_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(lean_object* v_xs_2247_, lean_object* v_v_2248_, lean_object* v_i_2249_){
_start:
{
lean_object* v___x_2250_; uint8_t v___x_2251_; 
v___x_2250_ = lean_array_get_size(v_xs_2247_);
v___x_2251_ = lean_nat_dec_lt(v_i_2249_, v___x_2250_);
if (v___x_2251_ == 0)
{
lean_object* v___x_2252_; 
lean_dec(v_i_2249_);
v___x_2252_ = lean_box(0);
return v___x_2252_;
}
else
{
lean_object* v___x_2253_; size_t v___x_2254_; size_t v___x_2255_; uint8_t v___x_2256_; 
v___x_2253_ = lean_array_fget_borrowed(v_xs_2247_, v_i_2249_);
v___x_2254_ = lean_ptr_addr(v___x_2253_);
v___x_2255_ = lean_ptr_addr(v_v_2248_);
v___x_2256_ = lean_usize_dec_eq(v___x_2254_, v___x_2255_);
if (v___x_2256_ == 0)
{
lean_object* v___x_2257_; lean_object* v___x_2258_; 
v___x_2257_ = lean_unsigned_to_nat(1u);
v___x_2258_ = lean_nat_add(v_i_2249_, v___x_2257_);
lean_dec(v_i_2249_);
v_i_2249_ = v___x_2258_;
goto _start;
}
else
{
lean_object* v___x_2260_; 
v___x_2260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2260_, 0, v_i_2249_);
return v___x_2260_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8___boxed(lean_object* v_xs_2261_, lean_object* v_v_2262_, lean_object* v_i_2263_){
_start:
{
lean_object* v_res_2264_; 
v_res_2264_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(v_xs_2261_, v_v_2262_, v_i_2263_);
lean_dec_ref(v_v_2262_);
lean_dec_ref(v_xs_2261_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(lean_object* v_xs_2265_, lean_object* v_v_2266_){
_start:
{
lean_object* v___x_2267_; lean_object* v___x_2268_; 
v___x_2267_ = lean_unsigned_to_nat(0u);
v___x_2268_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(v_xs_2265_, v_v_2266_, v___x_2267_);
return v___x_2268_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5___boxed(lean_object* v_xs_2269_, lean_object* v_v_2270_){
_start:
{
lean_object* v_res_2271_; 
v_res_2271_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(v_xs_2269_, v_v_2270_);
lean_dec_ref(v_v_2270_);
lean_dec_ref(v_xs_2269_);
return v_res_2271_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(lean_object* v_x_2272_, size_t v_x_2273_, lean_object* v_x_2274_){
_start:
{
if (lean_ptr_tag(v_x_2272_) == 0)
{
lean_object* v_es_2275_; lean_object* v___x_2276_; size_t v___x_2277_; size_t v___x_2278_; lean_object* v_j_2279_; lean_object* v_entry_2280_; 
v_es_2275_ = lean_ctor_get(v_x_2272_, 0);
v___x_2276_ = lean_box(2);
v___x_2277_ = ((size_t)31ULL);
v___x_2278_ = lean_usize_land(v_x_2273_, v___x_2277_);
v_j_2279_ = lean_usize_to_nat(v___x_2278_);
v_entry_2280_ = lean_array_get(v___x_2276_, v_es_2275_, v_j_2279_);
switch(lean_obj_tag(v_entry_2280_))
{
case 0:
{
lean_object* v_key_2281_; size_t v___x_2282_; size_t v___x_2283_; uint8_t v___x_2284_; 
v_key_2281_ = lean_ctor_get(v_entry_2280_, 0);
lean_inc(v_key_2281_);
lean_dec_ref_known(v_entry_2280_, 2);
v___x_2282_ = lean_ptr_addr(v_x_2274_);
v___x_2283_ = lean_ptr_addr(v_key_2281_);
lean_dec(v_key_2281_);
v___x_2284_ = lean_usize_dec_eq(v___x_2282_, v___x_2283_);
if (v___x_2284_ == 0)
{
lean_dec(v_j_2279_);
return v_x_2272_;
}
else
{
lean_object* v___x_2286_; uint8_t v_isShared_2287_; uint8_t v_isSharedCheck_2292_; 
lean_inc_ref(v_es_2275_);
v_isSharedCheck_2292_ = !lean_is_exclusive(v_x_2272_);
if (v_isSharedCheck_2292_ == 0)
{
lean_object* v_unused_2293_; 
v_unused_2293_ = lean_ctor_get(v_x_2272_, 0);
lean_dec(v_unused_2293_);
v___x_2286_ = v_x_2272_;
v_isShared_2287_ = v_isSharedCheck_2292_;
goto v_resetjp_2285_;
}
else
{
lean_dec(v_x_2272_);
v___x_2286_ = lean_box(0);
v_isShared_2287_ = v_isSharedCheck_2292_;
goto v_resetjp_2285_;
}
v_resetjp_2285_:
{
lean_object* v___x_2288_; lean_object* v___x_2290_; 
v___x_2288_ = lean_array_set(v_es_2275_, v_j_2279_, v___x_2276_);
lean_dec(v_j_2279_);
if (v_isShared_2287_ == 0)
{
lean_ctor_set(v___x_2286_, 0, v___x_2288_);
v___x_2290_ = v___x_2286_;
goto v_reusejp_2289_;
}
else
{
lean_object* v_reuseFailAlloc_2291_; 
v_reuseFailAlloc_2291_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2291_, 0, v___x_2288_);
v___x_2290_ = v_reuseFailAlloc_2291_;
goto v_reusejp_2289_;
}
v_reusejp_2289_:
{
return v___x_2290_;
}
}
}
}
case 1:
{
lean_object* v___x_2295_; uint8_t v_isShared_2296_; uint8_t v_isSharedCheck_2328_; 
lean_inc_ref(v_es_2275_);
v_isSharedCheck_2328_ = !lean_is_exclusive(v_x_2272_);
if (v_isSharedCheck_2328_ == 0)
{
lean_object* v_unused_2329_; 
v_unused_2329_ = lean_ctor_get(v_x_2272_, 0);
lean_dec(v_unused_2329_);
v___x_2295_ = v_x_2272_;
v_isShared_2296_ = v_isSharedCheck_2328_;
goto v_resetjp_2294_;
}
else
{
lean_dec(v_x_2272_);
v___x_2295_ = lean_box(0);
v_isShared_2296_ = v_isSharedCheck_2328_;
goto v_resetjp_2294_;
}
v_resetjp_2294_:
{
lean_object* v_node_2297_; lean_object* v___x_2299_; uint8_t v_isShared_2300_; uint8_t v_isSharedCheck_2327_; 
v_node_2297_ = lean_ctor_get(v_entry_2280_, 0);
v_isSharedCheck_2327_ = !lean_is_exclusive(v_entry_2280_);
if (v_isSharedCheck_2327_ == 0)
{
v___x_2299_ = v_entry_2280_;
v_isShared_2300_ = v_isSharedCheck_2327_;
goto v_resetjp_2298_;
}
else
{
lean_inc(v_node_2297_);
lean_dec(v_entry_2280_);
v___x_2299_ = lean_box(0);
v_isShared_2300_ = v_isSharedCheck_2327_;
goto v_resetjp_2298_;
}
v_resetjp_2298_:
{
size_t v___x_2301_; lean_object* v_entries_2302_; size_t v___x_2303_; lean_object* v_newNode_2304_; lean_object* v___x_2305_; 
v___x_2301_ = ((size_t)5ULL);
v_entries_2302_ = lean_array_set(v_es_2275_, v_j_2279_, v___x_2276_);
v___x_2303_ = lean_usize_shift_right(v_x_2273_, v___x_2301_);
v_newNode_2304_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_node_2297_, v___x_2303_, v_x_2274_);
lean_inc_ref(v_newNode_2304_);
v___x_2305_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_2304_);
if (!lean_is_scalar(v___x_2305_))
{
lean_object* v_val_2313_; lean_object* v_fst_2314_; lean_object* v_snd_2315_; lean_object* v___x_2317_; uint8_t v_isShared_2318_; uint8_t v_isSharedCheck_2326_; 
lean_dec_ref(v_newNode_2304_);
lean_del_object(v___x_2299_);
v_val_2313_ = lean_ctor_get(v___x_2305_, 0);
lean_inc(v_val_2313_);
lean_dec_ref_known(v___x_2305_, 1);
v_fst_2314_ = lean_ctor_get(v_val_2313_, 0);
v_snd_2315_ = lean_ctor_get(v_val_2313_, 1);
v_isSharedCheck_2326_ = !lean_is_exclusive(v_val_2313_);
if (v_isSharedCheck_2326_ == 0)
{
v___x_2317_ = v_val_2313_;
v_isShared_2318_ = v_isSharedCheck_2326_;
goto v_resetjp_2316_;
}
else
{
lean_inc(v_snd_2315_);
lean_inc(v_fst_2314_);
lean_dec(v_val_2313_);
v___x_2317_ = lean_box(0);
v_isShared_2318_ = v_isSharedCheck_2326_;
goto v_resetjp_2316_;
}
v_resetjp_2316_:
{
lean_object* v___x_2320_; 
if (v_isShared_2318_ == 0)
{
v___x_2320_ = v___x_2317_;
goto v_reusejp_2319_;
}
else
{
lean_object* v_reuseFailAlloc_2325_; 
v_reuseFailAlloc_2325_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2325_, 0, v_fst_2314_);
lean_ctor_set(v_reuseFailAlloc_2325_, 1, v_snd_2315_);
v___x_2320_ = v_reuseFailAlloc_2325_;
goto v_reusejp_2319_;
}
v_reusejp_2319_:
{
lean_object* v___x_2321_; lean_object* v___x_2323_; 
v___x_2321_ = lean_array_set(v_entries_2302_, v_j_2279_, v___x_2320_);
lean_dec(v_j_2279_);
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 0, v___x_2321_);
v___x_2323_ = v___x_2295_;
goto v_reusejp_2322_;
}
else
{
lean_object* v_reuseFailAlloc_2324_; 
v_reuseFailAlloc_2324_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2324_, 0, v___x_2321_);
v___x_2323_ = v_reuseFailAlloc_2324_;
goto v_reusejp_2322_;
}
v_reusejp_2322_:
{
return v___x_2323_;
}
}
}
}
else
{
lean_object* v___x_2307_; 
if (v_isShared_2300_ == 0)
{
lean_ctor_set(v___x_2299_, 0, v_newNode_2304_);
v___x_2307_ = v___x_2299_;
goto v_reusejp_2306_;
}
else
{
lean_object* v_reuseFailAlloc_2312_; 
v_reuseFailAlloc_2312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2312_, 0, v_newNode_2304_);
v___x_2307_ = v_reuseFailAlloc_2312_;
goto v_reusejp_2306_;
}
v_reusejp_2306_:
{
lean_object* v___x_2308_; lean_object* v___x_2310_; 
v___x_2308_ = lean_array_set(v_entries_2302_, v_j_2279_, v___x_2307_);
lean_dec(v_j_2279_);
if (v_isShared_2296_ == 0)
{
lean_ctor_set(v___x_2295_, 0, v___x_2308_);
v___x_2310_ = v___x_2295_;
goto v_reusejp_2309_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2308_);
v___x_2310_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2309_;
}
v_reusejp_2309_:
{
return v___x_2310_;
}
}
}
}
}
}
case 2:
{
lean_dec(v_j_2279_);
return v_x_2272_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2330_; lean_object* v_vs_2331_; lean_object* v___x_2333_; uint8_t v_isShared_2334_; uint8_t v_isSharedCheck_2345_; 
v_ks_2330_ = lean_ctor_get(v_x_2272_, 0);
v_vs_2331_ = lean_ctor_get(v_x_2272_, 1);
v_isSharedCheck_2345_ = !lean_is_exclusive(v_x_2272_);
if (v_isSharedCheck_2345_ == 0)
{
v___x_2333_ = v_x_2272_;
v_isShared_2334_ = v_isSharedCheck_2345_;
goto v_resetjp_2332_;
}
else
{
lean_inc(v_vs_2331_);
lean_inc(v_ks_2330_);
lean_dec(v_x_2272_);
v___x_2333_ = lean_box(0);
v_isShared_2334_ = v_isSharedCheck_2345_;
goto v_resetjp_2332_;
}
v_resetjp_2332_:
{
lean_object* v___x_2335_; 
v___x_2335_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(v_ks_2330_, v_x_2274_);
if (!lean_is_scalar(v___x_2335_))
{
lean_object* v_val_2339_; lean_object* v_keys_x27_2340_; lean_object* v_vals_x27_2341_; lean_object* v___x_2343_; 
v_val_2339_ = lean_ctor_get(v___x_2335_, 0);
lean_inc_n(v_val_2339_, 2);
lean_dec_ref_known(v___x_2335_, 1);
v_keys_x27_2340_ = l_Array_eraseIdx___redArg(v_ks_2330_, v_val_2339_);
v_vals_x27_2341_ = l_Array_eraseIdx___redArg(v_vs_2331_, v_val_2339_);
if (v_isShared_2334_ == 0)
{
lean_ctor_set(v___x_2333_, 1, v_vals_x27_2341_);
lean_ctor_set(v___x_2333_, 0, v_keys_x27_2340_);
v___x_2343_ = v___x_2333_;
goto v_reusejp_2342_;
}
else
{
lean_object* v_reuseFailAlloc_2344_; 
v_reuseFailAlloc_2344_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2344_, 0, v_keys_x27_2340_);
lean_ctor_set(v_reuseFailAlloc_2344_, 1, v_vals_x27_2341_);
v___x_2343_ = v_reuseFailAlloc_2344_;
goto v_reusejp_2342_;
}
v_reusejp_2342_:
{
return v___x_2343_;
}
}
else
{
lean_object* v___x_2337_; 
if (v_isShared_2334_ == 0)
{
v___x_2337_ = v___x_2333_;
goto v_reusejp_2336_;
}
else
{
lean_object* v_reuseFailAlloc_2338_; 
v_reuseFailAlloc_2338_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2338_, 0, v_ks_2330_);
lean_ctor_set(v_reuseFailAlloc_2338_, 1, v_vs_2331_);
v___x_2337_ = v_reuseFailAlloc_2338_;
goto v_reusejp_2336_;
}
v_reusejp_2336_:
{
return v___x_2337_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg___boxed(lean_object* v_x_2346_, lean_object* v_x_2347_, lean_object* v_x_2348_){
_start:
{
size_t v_x_17943__boxed_2349_; lean_object* v_res_2350_; 
v_x_17943__boxed_2349_ = lean_unbox_usize(v_x_2347_);
lean_dec(v_x_2347_);
v_res_2350_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2346_, v_x_17943__boxed_2349_, v_x_2348_);
lean_dec_ref(v_x_2348_);
return v_res_2350_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(lean_object* v_x_2351_, lean_object* v_x_2352_){
_start:
{
size_t v___x_2353_; size_t v___x_2354_; size_t v___x_2355_; uint64_t v___x_2356_; size_t v_h_2357_; lean_object* v___x_2358_; 
v___x_2353_ = lean_ptr_addr(v_x_2352_);
v___x_2354_ = ((size_t)3ULL);
v___x_2355_ = lean_usize_shift_right(v___x_2353_, v___x_2354_);
v___x_2356_ = lean_usize_to_uint64(v___x_2355_);
v_h_2357_ = lean_uint64_to_usize(v___x_2356_);
v___x_2358_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2351_, v_h_2357_, v_x_2352_);
return v___x_2358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg___boxed(lean_object* v_x_2359_, lean_object* v_x_2360_){
_start:
{
lean_object* v_res_2361_; 
v_res_2361_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_x_2359_, v_x_2360_);
lean_dec_ref(v_x_2360_);
return v_res_2361_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(lean_object* v_as_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_, lean_object* v___y_2366_, lean_object* v___y_2367_, lean_object* v___y_2368_, lean_object* v___y_2369_, lean_object* v___y_2370_, lean_object* v___y_2371_, lean_object* v___y_2372_){
_start:
{
if (!lean_is_scalar(v_as_2362_))
{
lean_object* v_head_2376_; lean_object* v_tail_2377_; lean_object* v___x_2378_; 
v_head_2376_ = lean_ctor_get(v_as_2362_, 0);
lean_inc(v_head_2376_);
v_tail_2377_ = lean_ctor_get(v_as_2362_, 1);
lean_inc(v_tail_2377_);
lean_dec_ref_known(v_as_2362_, 2);
v___x_2378_ = l_Lean_Meta_Grind_DelayedTheoremInstance_check(v_head_2376_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_, v___y_2367_, v___y_2368_, v___y_2369_, v___y_2370_, v___y_2371_, v___y_2372_);
if (lean_ptr_tag(v___x_2378_) == 0)
{
lean_dec_ref_known(v___x_2378_, 1);
v_as_2362_ = v_tail_2377_;
goto _start;
}
else
{
lean_dec(v_tail_2377_);
return v___x_2378_;
}
}
else
{
lean_object* v___x_2374_; lean_object* v___x_2375_; 
v___x_2374_ = lean_box(0);
v___x_2375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2375_, 0, v___x_2374_);
return v___x_2375_;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3___boxed(lean_object* v_as_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_, lean_object* v___y_2385_, lean_object* v___y_2386_, lean_object* v___y_2387_, lean_object* v___y_2388_, lean_object* v___y_2389_, lean_object* v___y_2390_, lean_object* v___y_2391_){
_start:
{
lean_object* v_res_2392_; 
v_res_2392_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(v_as_2380_, v___y_2381_, v___y_2382_, v___y_2383_, v___y_2384_, v___y_2385_, v___y_2386_, v___y_2387_, v___y_2388_, v___y_2389_, v___y_2390_);
lean_dec(v___y_2390_);
lean_dec_ref(v___y_2389_);
lean_dec(v___y_2388_);
lean_dec_ref(v___y_2387_);
lean_dec(v___y_2386_);
lean_dec_ref(v___y_2385_);
lean_dec(v___y_2384_);
lean_dec_ref(v___y_2383_);
lean_dec(v___y_2382_);
lean_dec(v___y_2381_);
return v_res_2392_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_2393_, lean_object* v_vals_2394_, lean_object* v_k_2395_, lean_object* v_miss_2396_, size_t v_i_2397_){
_start:
{
size_t v___x_2398_; uint8_t v___x_2399_; 
v___x_2398_ = lean_array_size(v_keys_2393_);
v___x_2399_ = lean_usize_dec_lt(v_i_2397_, v___x_2398_);
if (v___x_2399_ == 0)
{
lean_inc(v_miss_2396_);
return v_miss_2396_;
}
else
{
lean_object* v_key_2400_; size_t v___x_2401_; size_t v___x_2402_; uint8_t v___x_2403_; 
v_key_2400_ = lean_array_uget_borrowed(v_keys_2393_, v_i_2397_);
v___x_2401_ = lean_ptr_addr(v_k_2395_);
v___x_2402_ = lean_ptr_addr(v_key_2400_);
v___x_2403_ = lean_usize_dec_eq(v___x_2401_, v___x_2402_);
if (v___x_2403_ == 0)
{
size_t v___x_2404_; size_t v___x_2405_; 
v___x_2404_ = ((size_t)1ULL);
v___x_2405_ = lean_usize_add(v_i_2397_, v___x_2404_);
v_i_2397_ = v___x_2405_;
goto _start;
}
else
{
lean_object* v___x_2407_; lean_object* v___x_2408_; 
v___x_2407_ = lean_array_uget_borrowed(v_vals_2394_, v_i_2397_);
lean_inc(v___x_2407_);
v___x_2408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2408_, 0, v___x_2407_);
return v___x_2408_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_2409_, lean_object* v_vals_2410_, lean_object* v_k_2411_, lean_object* v_miss_2412_, lean_object* v_i_2413_){
_start:
{
size_t v_i_boxed_2414_; lean_object* v_res_2415_; 
v_i_boxed_2414_ = lean_unbox_usize(v_i_2413_);
lean_dec(v_i_2413_);
v_res_2415_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_keys_2409_, v_vals_2410_, v_k_2411_, v_miss_2412_, v_i_boxed_2414_);
lean_dec(v_miss_2412_);
lean_dec_ref(v_k_2411_);
lean_dec_ref(v_vals_2410_);
lean_dec_ref(v_keys_2409_);
return v_res_2415_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(lean_object* v_x_2416_, size_t v_x_2417_, lean_object* v_x_2418_){
_start:
{
if (lean_ptr_tag(v_x_2416_) == 0)
{
lean_object* v_es_2419_; lean_object* v___x_2420_; size_t v___x_2421_; size_t v___x_2422_; lean_object* v_j_2423_; lean_object* v___x_2424_; 
v_es_2419_ = lean_ctor_get(v_x_2416_, 0);
v___x_2420_ = lean_box(2);
v___x_2421_ = ((size_t)31ULL);
v___x_2422_ = lean_usize_land(v_x_2417_, v___x_2421_);
v_j_2423_ = lean_usize_to_nat(v___x_2422_);
v___x_2424_ = lean_array_get_borrowed(v___x_2420_, v_es_2419_, v_j_2423_);
lean_dec(v_j_2423_);
switch(lean_obj_tag(v___x_2424_))
{
case 0:
{
lean_object* v_key_2425_; lean_object* v_val_2426_; size_t v___x_2427_; size_t v___x_2428_; uint8_t v___x_2429_; 
v_key_2425_ = lean_ctor_get(v___x_2424_, 0);
v_val_2426_ = lean_ctor_get(v___x_2424_, 1);
v___x_2427_ = lean_ptr_addr(v_x_2418_);
v___x_2428_ = lean_ptr_addr(v_key_2425_);
v___x_2429_ = lean_usize_dec_eq(v___x_2427_, v___x_2428_);
if (v___x_2429_ == 0)
{
lean_object* v___x_2430_; 
v___x_2430_ = lean_box(0);
return v___x_2430_;
}
else
{
lean_object* v___x_2431_; 
lean_inc(v_val_2426_);
v___x_2431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2431_, 0, v_val_2426_);
return v___x_2431_;
}
}
case 1:
{
lean_object* v_node_2432_; size_t v___x_2433_; size_t v___x_2434_; 
v_node_2432_ = lean_ctor_get(v___x_2424_, 0);
v___x_2433_ = ((size_t)5ULL);
v___x_2434_ = lean_usize_shift_right(v_x_2417_, v___x_2433_);
v_x_2416_ = v_node_2432_;
v_x_2417_ = v___x_2434_;
goto _start;
}
case 2:
{
lean_object* v___x_2436_; 
v___x_2436_ = lean_box(0);
return v___x_2436_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2437_; lean_object* v_vs_2438_; lean_object* v___x_2439_; size_t v_i_2440_; lean_object* v___x_2441_; 
v_ks_2437_ = lean_ctor_get(v_x_2416_, 0);
v_vs_2438_ = lean_ctor_get(v_x_2416_, 1);
v___x_2439_ = lean_box(0);
v_i_2440_ = ((size_t)0ULL);
v___x_2441_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_ks_2437_, v_vs_2438_, v_x_2418_, v___x_2439_, v_i_2440_);
return v___x_2441_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg___boxed(lean_object* v_x_2442_, lean_object* v_x_2443_, lean_object* v_x_2444_){
_start:
{
size_t v_x_18166__boxed_2445_; lean_object* v_res_2446_; 
v_x_18166__boxed_2445_ = lean_unbox_usize(v_x_2443_);
lean_dec(v_x_2443_);
v_res_2446_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2442_, v_x_18166__boxed_2445_, v_x_2444_);
lean_dec_ref(v_x_2444_);
lean_dec_ref(v_x_2442_);
return v_res_2446_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(lean_object* v_x_2447_, lean_object* v_x_2448_){
_start:
{
size_t v___x_2449_; size_t v___x_2450_; size_t v___x_2451_; uint64_t v___x_2452_; size_t v___x_2453_; lean_object* v___x_2454_; 
v___x_2449_ = lean_ptr_addr(v_x_2448_);
v___x_2450_ = ((size_t)3ULL);
v___x_2451_ = lean_usize_shift_right(v___x_2449_, v___x_2450_);
v___x_2452_ = lean_usize_to_uint64(v___x_2451_);
v___x_2453_ = lean_uint64_to_usize(v___x_2452_);
v___x_2454_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2447_, v___x_2453_, v_x_2448_);
return v___x_2454_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg___boxed(lean_object* v_x_2455_, lean_object* v_x_2456_){
_start:
{
lean_object* v_res_2457_; 
v_res_2457_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_x_2455_, v_x_2456_);
lean_dec_ref(v_x_2456_);
lean_dec_ref(v_x_2455_);
return v_res_2457_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(lean_object* v_as_x27_2458_, lean_object* v_b_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_){
_start:
{
if (!lean_is_scalar(v_as_x27_2458_))
{
lean_object* v_head_2472_; lean_object* v_tail_2473_; lean_object* v___x_2474_; lean_object* v___x_2475_; lean_object* v_toGoalState_2476_; lean_object* v_ematch_2477_; lean_object* v_delayedThmInsts_2478_; lean_object* v___x_2479_; 
v_head_2472_ = lean_ctor_get(v_as_x27_2458_, 0);
v_tail_2473_ = lean_ctor_get(v_as_x27_2458_, 1);
v___x_2474_ = lean_box(0);
v___x_2475_ = lean_st_ref_get(v___y_2460_);
v_toGoalState_2476_ = lean_ctor_get(v___x_2475_, 0);
lean_inc_ref(v_toGoalState_2476_);
lean_dec(v___x_2475_);
v_ematch_2477_ = lean_ctor_get(v_toGoalState_2476_, 14);
lean_inc_ref(v_ematch_2477_);
lean_dec_ref(v_toGoalState_2476_);
v_delayedThmInsts_2478_ = lean_ctor_get(v_ematch_2477_, 10);
lean_inc_ref(v_delayedThmInsts_2478_);
lean_dec_ref(v_ematch_2477_);
v___x_2479_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_delayedThmInsts_2478_, v_head_2472_);
lean_dec_ref(v_delayedThmInsts_2478_);
if (lean_obj_tag(v___x_2479_) == 1)
{
lean_object* v_val_2480_; lean_object* v___x_2481_; lean_object* v_toGoalState_2482_; lean_object* v_ematch_2483_; lean_object* v_mvarId_2484_; lean_object* v___x_2486_; uint8_t v_isShared_2487_; uint8_t v_isSharedCheck_2544_; 
v_val_2480_ = lean_ctor_get(v___x_2479_, 0);
lean_inc(v_val_2480_);
lean_dec_ref_known(v___x_2479_, 1);
v___x_2481_ = lean_st_ref_take(v___y_2460_);
v_toGoalState_2482_ = lean_ctor_get(v___x_2481_, 0);
lean_inc_ref(v_toGoalState_2482_);
v_ematch_2483_ = lean_ctor_get(v_toGoalState_2482_, 14);
lean_inc_ref(v_ematch_2483_);
v_mvarId_2484_ = lean_ctor_get(v___x_2481_, 1);
v_isSharedCheck_2544_ = !lean_is_exclusive(v___x_2481_);
if (v_isSharedCheck_2544_ == 0)
{
lean_object* v_unused_2545_; 
v_unused_2545_ = lean_ctor_get(v___x_2481_, 0);
lean_dec(v_unused_2545_);
v___x_2486_ = v___x_2481_;
v_isShared_2487_ = v_isSharedCheck_2544_;
goto v_resetjp_2485_;
}
else
{
lean_inc(v_mvarId_2484_);
lean_dec(v___x_2481_);
v___x_2486_ = lean_box(0);
v_isShared_2487_ = v_isSharedCheck_2544_;
goto v_resetjp_2485_;
}
v_resetjp_2485_:
{
lean_object* v_nextDeclIdx_2488_; lean_object* v_enodeMap_2489_; lean_object* v_exprs_2490_; lean_object* v_parents_2491_; lean_object* v_congrTable_2492_; lean_object* v_appMap_2493_; lean_object* v_indicesFound_2494_; lean_object* v_toProcess_2495_; lean_object* v_internalizing_2496_; uint8_t v_inconsistent_2497_; lean_object* v_nextIdx_2498_; lean_object* v_newRawFacts_2499_; lean_object* v_facts_2500_; lean_object* v_extThms_2501_; lean_object* v_numExtInstances_2502_; lean_object* v_inj_2503_; lean_object* v_split_2504_; lean_object* v_clean_2505_; lean_object* v_sstates_2506_; lean_object* v_goalStack_2507_; uint64_t v_introBase_2508_; lean_object* v_numIntros_2509_; lean_object* v_relevance_2510_; lean_object* v___x_2512_; uint8_t v_isShared_2513_; uint8_t v_isSharedCheck_2542_; 
v_nextDeclIdx_2488_ = lean_ctor_get(v_toGoalState_2482_, 0);
v_enodeMap_2489_ = lean_ctor_get(v_toGoalState_2482_, 1);
v_exprs_2490_ = lean_ctor_get(v_toGoalState_2482_, 2);
v_parents_2491_ = lean_ctor_get(v_toGoalState_2482_, 3);
v_congrTable_2492_ = lean_ctor_get(v_toGoalState_2482_, 4);
v_appMap_2493_ = lean_ctor_get(v_toGoalState_2482_, 5);
v_indicesFound_2494_ = lean_ctor_get(v_toGoalState_2482_, 6);
v_toProcess_2495_ = lean_ctor_get(v_toGoalState_2482_, 7);
v_internalizing_2496_ = lean_ctor_get(v_toGoalState_2482_, 8);
v_inconsistent_2497_ = lean_ctor_get_uint8(v_toGoalState_2482_, sizeof(void*)*22 + 8);
v_nextIdx_2498_ = lean_ctor_get(v_toGoalState_2482_, 9);
v_newRawFacts_2499_ = lean_ctor_get(v_toGoalState_2482_, 10);
v_facts_2500_ = lean_ctor_get(v_toGoalState_2482_, 11);
v_extThms_2501_ = lean_ctor_get(v_toGoalState_2482_, 12);
v_numExtInstances_2502_ = lean_ctor_get(v_toGoalState_2482_, 13);
v_inj_2503_ = lean_ctor_get(v_toGoalState_2482_, 15);
v_split_2504_ = lean_ctor_get(v_toGoalState_2482_, 16);
v_clean_2505_ = lean_ctor_get(v_toGoalState_2482_, 17);
v_sstates_2506_ = lean_ctor_get(v_toGoalState_2482_, 18);
v_goalStack_2507_ = lean_ctor_get(v_toGoalState_2482_, 19);
v_introBase_2508_ = lean_ctor_get_uint64(v_toGoalState_2482_, sizeof(void*)*22);
v_numIntros_2509_ = lean_ctor_get(v_toGoalState_2482_, 20);
v_relevance_2510_ = lean_ctor_get(v_toGoalState_2482_, 21);
v_isSharedCheck_2542_ = !lean_is_exclusive(v_toGoalState_2482_);
if (v_isSharedCheck_2542_ == 0)
{
lean_object* v_unused_2543_; 
v_unused_2543_ = lean_ctor_get(v_toGoalState_2482_, 14);
lean_dec(v_unused_2543_);
v___x_2512_ = v_toGoalState_2482_;
v_isShared_2513_ = v_isSharedCheck_2542_;
goto v_resetjp_2511_;
}
else
{
lean_inc(v_relevance_2510_);
lean_inc(v_numIntros_2509_);
lean_inc(v_goalStack_2507_);
lean_inc(v_sstates_2506_);
lean_inc(v_clean_2505_);
lean_inc(v_split_2504_);
lean_inc(v_inj_2503_);
lean_inc(v_numExtInstances_2502_);
lean_inc(v_extThms_2501_);
lean_inc(v_facts_2500_);
lean_inc(v_newRawFacts_2499_);
lean_inc(v_nextIdx_2498_);
lean_inc(v_internalizing_2496_);
lean_inc(v_toProcess_2495_);
lean_inc(v_indicesFound_2494_);
lean_inc(v_appMap_2493_);
lean_inc(v_congrTable_2492_);
lean_inc(v_parents_2491_);
lean_inc(v_exprs_2490_);
lean_inc(v_enodeMap_2489_);
lean_inc(v_nextDeclIdx_2488_);
lean_dec(v_toGoalState_2482_);
v___x_2512_ = lean_box(0);
v_isShared_2513_ = v_isSharedCheck_2542_;
goto v_resetjp_2511_;
}
v_resetjp_2511_:
{
lean_object* v_thmMap_2514_; lean_object* v_gmt_2515_; lean_object* v_thms_2516_; lean_object* v_newThms_2517_; lean_object* v_numInstances_2518_; lean_object* v_numDelayedInstances_2519_; lean_object* v_num_2520_; lean_object* v_preInstances_2521_; lean_object* v_nextThmIdx_2522_; lean_object* v_matchEqNames_2523_; lean_object* v_delayedThmInsts_2524_; lean_object* v___x_2526_; uint8_t v_isShared_2527_; uint8_t v_isSharedCheck_2541_; 
v_thmMap_2514_ = lean_ctor_get(v_ematch_2483_, 0);
v_gmt_2515_ = lean_ctor_get(v_ematch_2483_, 1);
v_thms_2516_ = lean_ctor_get(v_ematch_2483_, 2);
v_newThms_2517_ = lean_ctor_get(v_ematch_2483_, 3);
v_numInstances_2518_ = lean_ctor_get(v_ematch_2483_, 4);
v_numDelayedInstances_2519_ = lean_ctor_get(v_ematch_2483_, 5);
v_num_2520_ = lean_ctor_get(v_ematch_2483_, 6);
v_preInstances_2521_ = lean_ctor_get(v_ematch_2483_, 7);
v_nextThmIdx_2522_ = lean_ctor_get(v_ematch_2483_, 8);
v_matchEqNames_2523_ = lean_ctor_get(v_ematch_2483_, 9);
v_delayedThmInsts_2524_ = lean_ctor_get(v_ematch_2483_, 10);
v_isSharedCheck_2541_ = !lean_is_exclusive(v_ematch_2483_);
if (v_isSharedCheck_2541_ == 0)
{
v___x_2526_ = v_ematch_2483_;
v_isShared_2527_ = v_isSharedCheck_2541_;
goto v_resetjp_2525_;
}
else
{
lean_inc(v_delayedThmInsts_2524_);
lean_inc(v_matchEqNames_2523_);
lean_inc(v_nextThmIdx_2522_);
lean_inc(v_preInstances_2521_);
lean_inc(v_num_2520_);
lean_inc(v_numDelayedInstances_2519_);
lean_inc(v_numInstances_2518_);
lean_inc(v_newThms_2517_);
lean_inc(v_thms_2516_);
lean_inc(v_gmt_2515_);
lean_inc(v_thmMap_2514_);
lean_dec(v_ematch_2483_);
v___x_2526_ = lean_box(0);
v_isShared_2527_ = v_isSharedCheck_2541_;
goto v_resetjp_2525_;
}
v_resetjp_2525_:
{
lean_object* v___x_2528_; lean_object* v___x_2530_; 
v___x_2528_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_delayedThmInsts_2524_, v_head_2472_);
if (v_isShared_2527_ == 0)
{
lean_ctor_set(v___x_2526_, 10, v___x_2528_);
v___x_2530_ = v___x_2526_;
goto v_reusejp_2529_;
}
else
{
lean_object* v_reuseFailAlloc_2540_; 
v_reuseFailAlloc_2540_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2540_, 0, v_thmMap_2514_);
lean_ctor_set(v_reuseFailAlloc_2540_, 1, v_gmt_2515_);
lean_ctor_set(v_reuseFailAlloc_2540_, 2, v_thms_2516_);
lean_ctor_set(v_reuseFailAlloc_2540_, 3, v_newThms_2517_);
lean_ctor_set(v_reuseFailAlloc_2540_, 4, v_numInstances_2518_);
lean_ctor_set(v_reuseFailAlloc_2540_, 5, v_numDelayedInstances_2519_);
lean_ctor_set(v_reuseFailAlloc_2540_, 6, v_num_2520_);
lean_ctor_set(v_reuseFailAlloc_2540_, 7, v_preInstances_2521_);
lean_ctor_set(v_reuseFailAlloc_2540_, 8, v_nextThmIdx_2522_);
lean_ctor_set(v_reuseFailAlloc_2540_, 9, v_matchEqNames_2523_);
lean_ctor_set(v_reuseFailAlloc_2540_, 10, v___x_2528_);
v___x_2530_ = v_reuseFailAlloc_2540_;
goto v_reusejp_2529_;
}
v_reusejp_2529_:
{
lean_object* v___x_2532_; 
if (v_isShared_2513_ == 0)
{
lean_ctor_set(v___x_2512_, 14, v___x_2530_);
v___x_2532_ = v___x_2512_;
goto v_reusejp_2531_;
}
else
{
lean_object* v_reuseFailAlloc_2539_; 
v_reuseFailAlloc_2539_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_2539_, 0, v_nextDeclIdx_2488_);
lean_ctor_set(v_reuseFailAlloc_2539_, 1, v_enodeMap_2489_);
lean_ctor_set(v_reuseFailAlloc_2539_, 2, v_exprs_2490_);
lean_ctor_set(v_reuseFailAlloc_2539_, 3, v_parents_2491_);
lean_ctor_set(v_reuseFailAlloc_2539_, 4, v_congrTable_2492_);
lean_ctor_set(v_reuseFailAlloc_2539_, 5, v_appMap_2493_);
lean_ctor_set(v_reuseFailAlloc_2539_, 6, v_indicesFound_2494_);
lean_ctor_set(v_reuseFailAlloc_2539_, 7, v_toProcess_2495_);
lean_ctor_set(v_reuseFailAlloc_2539_, 8, v_internalizing_2496_);
lean_ctor_set(v_reuseFailAlloc_2539_, 9, v_nextIdx_2498_);
lean_ctor_set(v_reuseFailAlloc_2539_, 10, v_newRawFacts_2499_);
lean_ctor_set(v_reuseFailAlloc_2539_, 11, v_facts_2500_);
lean_ctor_set(v_reuseFailAlloc_2539_, 12, v_extThms_2501_);
lean_ctor_set(v_reuseFailAlloc_2539_, 13, v_numExtInstances_2502_);
lean_ctor_set(v_reuseFailAlloc_2539_, 14, v___x_2530_);
lean_ctor_set(v_reuseFailAlloc_2539_, 15, v_inj_2503_);
lean_ctor_set(v_reuseFailAlloc_2539_, 16, v_split_2504_);
lean_ctor_set(v_reuseFailAlloc_2539_, 17, v_clean_2505_);
lean_ctor_set(v_reuseFailAlloc_2539_, 18, v_sstates_2506_);
lean_ctor_set(v_reuseFailAlloc_2539_, 19, v_goalStack_2507_);
lean_ctor_set(v_reuseFailAlloc_2539_, 20, v_numIntros_2509_);
lean_ctor_set(v_reuseFailAlloc_2539_, 21, v_relevance_2510_);
lean_ctor_set_uint8(v_reuseFailAlloc_2539_, sizeof(void*)*22 + 8, v_inconsistent_2497_);
lean_ctor_set_uint64(v_reuseFailAlloc_2539_, sizeof(void*)*22, v_introBase_2508_);
v___x_2532_ = v_reuseFailAlloc_2539_;
goto v_reusejp_2531_;
}
v_reusejp_2531_:
{
lean_object* v___x_2534_; 
if (v_isShared_2487_ == 0)
{
lean_ctor_set(v___x_2486_, 0, v___x_2532_);
v___x_2534_ = v___x_2486_;
goto v_reusejp_2533_;
}
else
{
lean_object* v_reuseFailAlloc_2538_; 
v_reuseFailAlloc_2538_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2538_, 0, v___x_2532_);
lean_ctor_set(v_reuseFailAlloc_2538_, 1, v_mvarId_2484_);
v___x_2534_ = v_reuseFailAlloc_2538_;
goto v_reusejp_2533_;
}
v_reusejp_2533_:
{
lean_object* v___x_2535_; lean_object* v___x_2536_; 
v___x_2535_ = lean_st_ref_put(v___y_2460_, v___x_2534_);
v___x_2536_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(v_val_2480_, v___y_2460_, v___y_2461_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_);
if (lean_ptr_tag(v___x_2536_) == 0)
{
lean_dec_ref_known(v___x_2536_, 1);
v_as_x27_2458_ = v_tail_2473_;
v_b_2459_ = v___x_2474_;
goto _start;
}
else
{
return v___x_2536_;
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
lean_dec(v___x_2479_);
v_as_x27_2458_ = v_tail_2473_;
v_b_2459_ = v___x_2474_;
goto _start;
}
}
else
{
lean_object* v___x_2471_; 
v___x_2471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2471_, 0, v_b_2459_);
return v___x_2471_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg___boxed(lean_object* v_as_x27_2547_, lean_object* v_b_2548_, lean_object* v___y_2549_, lean_object* v___y_2550_, lean_object* v___y_2551_, lean_object* v___y_2552_, lean_object* v___y_2553_, lean_object* v___y_2554_, lean_object* v___y_2555_, lean_object* v___y_2556_, lean_object* v___y_2557_, lean_object* v___y_2558_, lean_object* v___y_2559_){
_start:
{
lean_object* v_res_2560_; 
v_res_2560_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_as_x27_2547_, v_b_2548_, v___y_2549_, v___y_2550_, v___y_2551_, v___y_2552_, v___y_2553_, v___y_2554_, v___y_2555_, v___y_2556_, v___y_2557_, v___y_2558_);
lean_dec(v___y_2558_);
lean_dec_ref(v___y_2557_);
lean_dec(v___y_2556_);
lean_dec_ref(v___y_2555_);
lean_dec(v___y_2554_);
lean_dec_ref(v___y_2553_);
lean_dec(v___y_2552_);
lean_dec_ref(v___y_2551_);
lean_dec(v___y_2550_);
lean_dec(v___y_2549_);
lean_dec(v_as_x27_2547_);
return v_res_2560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(lean_object* v_toPropagateDown_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_, lean_object* v_a_2568_, lean_object* v_a_2569_, lean_object* v_a_2570_, lean_object* v_a_2571_){
_start:
{
lean_object* v___x_2573_; 
v___x_2573_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_2562_);
if (lean_ptr_tag(v___x_2573_) == 0)
{
lean_object* v_a_2574_; lean_object* v___x_2576_; uint8_t v_isShared_2577_; uint8_t v_isSharedCheck_2602_; 
v_a_2574_ = lean_ctor_get(v___x_2573_, 0);
v_isSharedCheck_2602_ = !lean_is_exclusive(v___x_2573_);
if (v_isSharedCheck_2602_ == 0)
{
v___x_2576_ = v___x_2573_;
v_isShared_2577_ = v_isSharedCheck_2602_;
goto v_resetjp_2575_;
}
else
{
lean_inc(v_a_2574_);
lean_dec(v___x_2573_);
v___x_2576_ = lean_box(0);
v_isShared_2577_ = v_isSharedCheck_2602_;
goto v_resetjp_2575_;
}
v_resetjp_2575_:
{
uint8_t v___x_2578_; 
v___x_2578_ = lean_unbox(v_a_2574_);
lean_dec(v_a_2574_);
if (v___x_2578_ == 0)
{
lean_object* v___x_2579_; lean_object* v_toGoalState_2580_; lean_object* v_ematch_2581_; lean_object* v_delayedThmInsts_2582_; uint8_t v___x_2583_; 
v___x_2579_ = lean_st_ref_get(v_a_2562_);
v_toGoalState_2580_ = lean_ctor_get(v___x_2579_, 0);
lean_inc_ref(v_toGoalState_2580_);
lean_dec(v___x_2579_);
v_ematch_2581_ = lean_ctor_get(v_toGoalState_2580_, 14);
lean_inc_ref(v_ematch_2581_);
lean_dec_ref(v_toGoalState_2580_);
v_delayedThmInsts_2582_ = lean_ctor_get(v_ematch_2581_, 10);
lean_inc_ref(v_delayedThmInsts_2582_);
lean_dec_ref(v_ematch_2581_);
v___x_2583_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_delayedThmInsts_2582_);
lean_dec_ref(v_delayedThmInsts_2582_);
if (v___x_2583_ == 0)
{
lean_object* v___x_2584_; lean_object* v___x_2585_; 
lean_del_object(v___x_2576_);
v___x_2584_ = lean_box(0);
v___x_2585_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_toPropagateDown_2561_, v___x_2584_, v_a_2562_, v_a_2563_, v_a_2564_, v_a_2565_, v_a_2566_, v_a_2567_, v_a_2568_, v_a_2569_, v_a_2570_, v_a_2571_);
if (lean_ptr_tag(v___x_2585_) == 0)
{
lean_object* v___x_2587_; uint8_t v_isShared_2588_; uint8_t v_isSharedCheck_2592_; 
v_isSharedCheck_2592_ = !lean_is_exclusive(v___x_2585_);
if (v_isSharedCheck_2592_ == 0)
{
lean_object* v_unused_2593_; 
v_unused_2593_ = lean_ctor_get(v___x_2585_, 0);
lean_dec(v_unused_2593_);
v___x_2587_ = v___x_2585_;
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
else
{
lean_dec(v___x_2585_);
v___x_2587_ = lean_box(0);
v_isShared_2588_ = v_isSharedCheck_2592_;
goto v_resetjp_2586_;
}
v_resetjp_2586_:
{
lean_object* v___x_2590_; 
if (v_isShared_2588_ == 0)
{
lean_ctor_set(v___x_2587_, 0, v___x_2584_);
v___x_2590_ = v___x_2587_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v___x_2584_);
v___x_2590_ = v_reuseFailAlloc_2591_;
goto v_reusejp_2589_;
}
v_reusejp_2589_:
{
return v___x_2590_;
}
}
}
else
{
return v___x_2585_;
}
}
else
{
lean_object* v___x_2594_; lean_object* v___x_2596_; 
v___x_2594_ = lean_box(0);
if (v_isShared_2577_ == 0)
{
lean_ctor_set(v___x_2576_, 0, v___x_2594_);
v___x_2596_ = v___x_2576_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2597_; 
v_reuseFailAlloc_2597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2597_, 0, v___x_2594_);
v___x_2596_ = v_reuseFailAlloc_2597_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
return v___x_2596_;
}
}
}
else
{
lean_object* v___x_2598_; lean_object* v___x_2600_; 
v___x_2598_ = lean_box(0);
if (v_isShared_2577_ == 0)
{
lean_ctor_set(v___x_2576_, 0, v___x_2598_);
v___x_2600_ = v___x_2576_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v___x_2598_);
v___x_2600_ = v_reuseFailAlloc_2601_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
return v___x_2600_;
}
}
}
}
else
{
lean_object* v_a_2603_; lean_object* v___x_2605_; uint8_t v_isShared_2606_; uint8_t v_isSharedCheck_2610_; 
v_a_2603_ = lean_ctor_get(v___x_2573_, 0);
v_isSharedCheck_2610_ = !lean_is_exclusive(v___x_2573_);
if (v_isSharedCheck_2610_ == 0)
{
v___x_2605_ = v___x_2573_;
v_isShared_2606_ = v_isSharedCheck_2610_;
goto v_resetjp_2604_;
}
else
{
lean_inc(v_a_2603_);
lean_dec(v___x_2573_);
v___x_2605_ = lean_box(0);
v_isShared_2606_ = v_isSharedCheck_2610_;
goto v_resetjp_2604_;
}
v_resetjp_2604_:
{
lean_object* v___x_2608_; 
if (v_isShared_2606_ == 0)
{
v___x_2608_ = v___x_2605_;
goto v_reusejp_2607_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v_a_2603_);
v___x_2608_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2607_;
}
v_reusejp_2607_:
{
return v___x_2608_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts___boxed(lean_object* v_toPropagateDown_2611_, lean_object* v_a_2612_, lean_object* v_a_2613_, lean_object* v_a_2614_, lean_object* v_a_2615_, lean_object* v_a_2616_, lean_object* v_a_2617_, lean_object* v_a_2618_, lean_object* v_a_2619_, lean_object* v_a_2620_, lean_object* v_a_2621_, lean_object* v_a_2622_){
_start:
{
lean_object* v_res_2623_; 
v_res_2623_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(v_toPropagateDown_2611_, v_a_2612_, v_a_2613_, v_a_2614_, v_a_2615_, v_a_2616_, v_a_2617_, v_a_2618_, v_a_2619_, v_a_2620_, v_a_2621_);
lean_dec(v_a_2621_);
lean_dec_ref(v_a_2620_);
lean_dec(v_a_2619_);
lean_dec_ref(v_a_2618_);
lean_dec(v_a_2617_);
lean_dec_ref(v_a_2616_);
lean_dec(v_a_2615_);
lean_dec_ref(v_a_2614_);
lean_dec(v_a_2613_);
lean_dec(v_a_2612_);
lean_dec(v_toPropagateDown_2611_);
return v_res_2623_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1(lean_object* v_00_u03b2_2624_, lean_object* v_x_2625_, lean_object* v_x_2626_){
_start:
{
lean_object* v___x_2627_; 
v___x_2627_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_x_2625_, v_x_2626_);
return v___x_2627_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___boxed(lean_object* v_00_u03b2_2628_, lean_object* v_x_2629_, lean_object* v_x_2630_){
_start:
{
lean_object* v_res_2631_; 
v_res_2631_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1(v_00_u03b2_2628_, v_x_2629_, v_x_2630_);
lean_dec_ref(v_x_2630_);
lean_dec_ref(v_x_2629_);
return v_res_2631_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2(lean_object* v_00_u03b2_2632_, lean_object* v_x_2633_, lean_object* v_x_2634_){
_start:
{
lean_object* v___x_2635_; 
v___x_2635_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_x_2633_, v_x_2634_);
return v___x_2635_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___boxed(lean_object* v_00_u03b2_2636_, lean_object* v_x_2637_, lean_object* v_x_2638_){
_start:
{
lean_object* v_res_2639_; 
v_res_2639_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2(v_00_u03b2_2636_, v_x_2637_, v_x_2638_);
lean_dec_ref(v_x_2638_);
return v_res_2639_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4(lean_object* v_as_2640_, lean_object* v_as_x27_2641_, lean_object* v_b_2642_, lean_object* v_a_2643_, lean_object* v___y_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_){
_start:
{
lean_object* v___x_2655_; 
v___x_2655_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_as_x27_2641_, v_b_2642_, v___y_2644_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_);
return v___x_2655_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___boxed(lean_object* v_as_2656_, lean_object* v_as_x27_2657_, lean_object* v_b_2658_, lean_object* v_a_2659_, lean_object* v___y_2660_, lean_object* v___y_2661_, lean_object* v___y_2662_, lean_object* v___y_2663_, lean_object* v___y_2664_, lean_object* v___y_2665_, lean_object* v___y_2666_, lean_object* v___y_2667_, lean_object* v___y_2668_, lean_object* v___y_2669_, lean_object* v___y_2670_){
_start:
{
lean_object* v_res_2671_; 
v_res_2671_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4(v_as_2656_, v_as_x27_2657_, v_b_2658_, v_a_2659_, v___y_2660_, v___y_2661_, v___y_2662_, v___y_2663_, v___y_2664_, v___y_2665_, v___y_2666_, v___y_2667_, v___y_2668_, v___y_2669_);
lean_dec(v___y_2669_);
lean_dec_ref(v___y_2668_);
lean_dec(v___y_2667_);
lean_dec_ref(v___y_2666_);
lean_dec(v___y_2665_);
lean_dec_ref(v___y_2664_);
lean_dec(v___y_2663_);
lean_dec_ref(v___y_2662_);
lean_dec(v___y_2661_);
lean_dec(v___y_2660_);
lean_dec(v_as_x27_2657_);
lean_dec(v_as_2656_);
return v_res_2671_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1(lean_object* v_00_u03b2_2672_, lean_object* v_x_2673_, size_t v_x_2674_, lean_object* v_x_2675_){
_start:
{
lean_object* v___x_2676_; 
v___x_2676_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2673_, v_x_2674_, v_x_2675_);
return v___x_2676_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2677_, lean_object* v_x_2678_, lean_object* v_x_2679_, lean_object* v_x_2680_){
_start:
{
size_t v_x_18471__boxed_2681_; lean_object* v_res_2682_; 
v_x_18471__boxed_2681_ = lean_unbox_usize(v_x_2679_);
lean_dec(v_x_2679_);
v_res_2682_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1(v_00_u03b2_2677_, v_x_2678_, v_x_18471__boxed_2681_, v_x_2680_);
lean_dec_ref(v_x_2680_);
lean_dec_ref(v_x_2678_);
return v_res_2682_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3(lean_object* v_00_u03b2_2683_, lean_object* v_x_2684_, size_t v_x_2685_, lean_object* v_x_2686_){
_start:
{
lean_object* v___x_2687_; 
v___x_2687_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2684_, v_x_2685_, v_x_2686_);
return v___x_2687_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___boxed(lean_object* v_00_u03b2_2688_, lean_object* v_x_2689_, lean_object* v_x_2690_, lean_object* v_x_2691_){
_start:
{
size_t v_x_18482__boxed_2692_; lean_object* v_res_2693_; 
v_x_18482__boxed_2692_ = lean_unbox_usize(v_x_2690_);
lean_dec(v_x_2690_);
v_res_2693_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3(v_00_u03b2_2688_, v_x_2689_, v_x_18482__boxed_2692_, v_x_2691_);
lean_dec_ref(v_x_2691_);
return v_res_2693_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2694_, lean_object* v_keys_2695_, lean_object* v_vals_2696_, lean_object* v_heq_2697_, lean_object* v_k_2698_, lean_object* v_miss_2699_, size_t v_i_2700_){
_start:
{
lean_object* v___x_2701_; 
v___x_2701_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_keys_2695_, v_vals_2696_, v_k_2698_, v_miss_2699_, v_i_2700_);
return v___x_2701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2702_, lean_object* v_keys_2703_, lean_object* v_vals_2704_, lean_object* v_heq_2705_, lean_object* v_k_2706_, lean_object* v_miss_2707_, lean_object* v_i_2708_){
_start:
{
size_t v_i_boxed_2709_; lean_object* v_res_2710_; 
v_i_boxed_2709_ = lean_unbox_usize(v_i_2708_);
lean_dec(v_i_2708_);
v_res_2710_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2(v_00_u03b2_2702_, v_keys_2703_, v_vals_2704_, v_heq_2705_, v_k_2706_, v_miss_2707_, v_i_boxed_2709_);
lean_dec(v_miss_2707_);
lean_dec_ref(v_k_2706_);
lean_dec_ref(v_vals_2704_);
lean_dec_ref(v_keys_2703_);
return v_res_2710_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(lean_object* v___x_2711_, lean_object* v_keys_2712_, lean_object* v_vals_2713_, lean_object* v_k_2714_, lean_object* v_miss_2715_, size_t v_i_2716_){
_start:
{
size_t v___x_2717_; uint8_t v___x_2718_; 
v___x_2717_ = lean_array_size(v_keys_2712_);
v___x_2718_ = lean_usize_dec_lt(v_i_2716_, v___x_2717_);
if (v___x_2718_ == 0)
{
lean_dec_ref(v_k_2714_);
lean_inc(v_miss_2715_);
return v_miss_2715_;
}
else
{
lean_object* v_key_2719_; uint8_t v___x_2720_; 
v_key_2719_ = lean_array_uget_borrowed(v_keys_2712_, v_i_2716_);
lean_inc(v_key_2719_);
lean_inc_ref(v_k_2714_);
v___x_2720_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2711_, v_k_2714_, v_key_2719_);
if (v___x_2720_ == 0)
{
size_t v___x_2721_; size_t v___x_2722_; 
v___x_2721_ = ((size_t)1ULL);
v___x_2722_ = lean_usize_add(v_i_2716_, v___x_2721_);
v_i_2716_ = v___x_2722_;
goto _start;
}
else
{
lean_object* v___x_2724_; lean_object* v___x_2725_; lean_object* v___x_2726_; 
lean_dec_ref(v_k_2714_);
v___x_2724_ = lean_array_uget_borrowed(v_vals_2713_, v_i_2716_);
lean_inc(v___x_2724_);
lean_inc(v_key_2719_);
v___x_2725_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2725_, 0, v_key_2719_);
lean_ctor_set(v___x_2725_, 1, v___x_2724_);
v___x_2726_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2726_, 0, v___x_2725_);
return v___x_2726_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___x_2727_, lean_object* v_keys_2728_, lean_object* v_vals_2729_, lean_object* v_k_2730_, lean_object* v_miss_2731_, lean_object* v_i_2732_){
_start:
{
size_t v_i_boxed_2733_; lean_object* v_res_2734_; 
v_i_boxed_2733_ = lean_unbox_usize(v_i_2732_);
lean_dec(v_i_2732_);
v_res_2734_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_2727_, v_keys_2728_, v_vals_2729_, v_k_2730_, v_miss_2731_, v_i_boxed_2733_);
lean_dec(v_miss_2731_);
lean_dec_ref(v_vals_2729_);
lean_dec_ref(v_keys_2728_);
lean_dec_ref(v___x_2727_);
return v_res_2734_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(lean_object* v___x_2735_, lean_object* v_x_2736_, size_t v_x_2737_, lean_object* v_x_2738_){
_start:
{
if (lean_ptr_tag(v_x_2736_) == 0)
{
lean_object* v_es_2739_; lean_object* v___x_2740_; size_t v___x_2741_; size_t v___x_2742_; lean_object* v_j_2743_; lean_object* v___x_2744_; 
v_es_2739_ = lean_ctor_get(v_x_2736_, 0);
lean_inc_ref(v_es_2739_);
lean_dec_ref_known(v_x_2736_, 1);
v___x_2740_ = lean_box(2);
v___x_2741_ = ((size_t)31ULL);
v___x_2742_ = lean_usize_land(v_x_2737_, v___x_2741_);
v_j_2743_ = lean_usize_to_nat(v___x_2742_);
v___x_2744_ = lean_array_get(v___x_2740_, v_es_2739_, v_j_2743_);
lean_dec(v_j_2743_);
lean_dec_ref(v_es_2739_);
switch(lean_obj_tag(v___x_2744_))
{
case 0:
{
lean_object* v_key_2745_; lean_object* v_val_2746_; uint8_t v___x_2747_; 
v_key_2745_ = lean_ctor_get(v___x_2744_, 0);
lean_inc_n(v_key_2745_, 2);
v_val_2746_ = lean_ctor_get(v___x_2744_, 1);
lean_inc(v_val_2746_);
lean_dec_ref_known(v___x_2744_, 2);
v___x_2747_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2735_, v_x_2738_, v_key_2745_);
if (v___x_2747_ == 0)
{
lean_object* v___x_2748_; 
lean_dec(v_val_2746_);
lean_dec(v_key_2745_);
v___x_2748_ = lean_box(0);
return v___x_2748_;
}
else
{
lean_object* v___x_2749_; lean_object* v___x_2750_; 
v___x_2749_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2749_, 0, v_key_2745_);
lean_ctor_set(v___x_2749_, 1, v_val_2746_);
v___x_2750_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2750_, 0, v___x_2749_);
return v___x_2750_;
}
}
case 1:
{
lean_object* v_node_2751_; size_t v___x_2752_; size_t v___x_2753_; 
v_node_2751_ = lean_ctor_get(v___x_2744_, 0);
lean_inc(v_node_2751_);
lean_dec_ref_known(v___x_2744_, 1);
v___x_2752_ = ((size_t)5ULL);
v___x_2753_ = lean_usize_shift_right(v_x_2737_, v___x_2752_);
v_x_2736_ = v_node_2751_;
v_x_2737_ = v___x_2753_;
goto _start;
}
case 2:
{
lean_object* v___x_2755_; 
lean_dec_ref(v_x_2738_);
v___x_2755_ = lean_box(0);
return v___x_2755_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_2756_; lean_object* v_vs_2757_; lean_object* v___x_2758_; size_t v_i_2759_; lean_object* v___x_2760_; 
v_ks_2756_ = lean_ctor_get(v_x_2736_, 0);
lean_inc_ref(v_ks_2756_);
v_vs_2757_ = lean_ctor_get(v_x_2736_, 1);
lean_inc_ref(v_vs_2757_);
lean_dec_ref_known(v_x_2736_, 2);
v___x_2758_ = lean_box(0);
v_i_2759_ = ((size_t)0ULL);
v___x_2760_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_2735_, v_ks_2756_, v_vs_2757_, v_x_2738_, v___x_2758_, v_i_2759_);
lean_dec_ref(v_vs_2757_);
lean_dec_ref(v_ks_2756_);
return v___x_2760_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg___boxed(lean_object* v___x_2761_, lean_object* v_x_2762_, lean_object* v_x_2763_, lean_object* v_x_2764_){
_start:
{
size_t v_x_25605__boxed_2765_; lean_object* v_res_2766_; 
v_x_25605__boxed_2765_ = lean_unbox_usize(v_x_2763_);
lean_dec(v_x_2763_);
v_res_2766_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_2761_, v_x_2762_, v_x_25605__boxed_2765_, v_x_2764_);
lean_dec_ref(v___x_2761_);
return v_res_2766_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(lean_object* v___x_2767_, lean_object* v_x_2768_, lean_object* v_x_2769_){
_start:
{
uint64_t v___x_2770_; size_t v___x_2771_; lean_object* v___x_2772_; 
v___x_2770_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2767_, v_x_2769_);
v___x_2771_ = lean_uint64_to_usize(v___x_2770_);
lean_inc_ref(v_x_2768_);
v___x_2772_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_2767_, v_x_2768_, v___x_2771_, v_x_2769_);
return v___x_2772_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg___boxed(lean_object* v___x_2773_, lean_object* v_x_2774_, lean_object* v_x_2775_){
_start:
{
lean_object* v_res_2776_; 
v_res_2776_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v___x_2773_, v_x_2774_, v_x_2775_);
lean_dec_ref(v_x_2774_);
lean_dec_ref(v___x_2773_);
return v_res_2776_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(lean_object* v___x_2777_, lean_object* v_x_2778_, lean_object* v_x_2779_, lean_object* v_x_2780_, lean_object* v_x_2781_){
_start:
{
lean_object* v_ks_2782_; lean_object* v_vs_2783_; lean_object* v___x_2785_; uint8_t v_isShared_2786_; uint8_t v_isSharedCheck_2807_; 
v_ks_2782_ = lean_ctor_get(v_x_2778_, 0);
v_vs_2783_ = lean_ctor_get(v_x_2778_, 1);
v_isSharedCheck_2807_ = !lean_is_exclusive(v_x_2778_);
if (v_isSharedCheck_2807_ == 0)
{
v___x_2785_ = v_x_2778_;
v_isShared_2786_ = v_isSharedCheck_2807_;
goto v_resetjp_2784_;
}
else
{
lean_inc(v_vs_2783_);
lean_inc(v_ks_2782_);
lean_dec(v_x_2778_);
v___x_2785_ = lean_box(0);
v_isShared_2786_ = v_isSharedCheck_2807_;
goto v_resetjp_2784_;
}
v_resetjp_2784_:
{
lean_object* v___x_2787_; uint8_t v___x_2788_; 
v___x_2787_ = lean_array_get_size(v_ks_2782_);
v___x_2788_ = lean_nat_dec_lt(v_x_2779_, v___x_2787_);
if (v___x_2788_ == 0)
{
lean_object* v___x_2789_; lean_object* v___x_2790_; lean_object* v___x_2792_; 
lean_dec(v_x_2779_);
v___x_2789_ = lean_array_push(v_ks_2782_, v_x_2780_);
v___x_2790_ = lean_array_push(v_vs_2783_, v_x_2781_);
if (v_isShared_2786_ == 0)
{
lean_ctor_set(v___x_2785_, 1, v___x_2790_);
lean_ctor_set(v___x_2785_, 0, v___x_2789_);
v___x_2792_ = v___x_2785_;
goto v_reusejp_2791_;
}
else
{
lean_object* v_reuseFailAlloc_2793_; 
v_reuseFailAlloc_2793_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2793_, 0, v___x_2789_);
lean_ctor_set(v_reuseFailAlloc_2793_, 1, v___x_2790_);
v___x_2792_ = v_reuseFailAlloc_2793_;
goto v_reusejp_2791_;
}
v_reusejp_2791_:
{
return v___x_2792_;
}
}
else
{
lean_object* v_k_x27_2794_; uint8_t v___x_2795_; 
v_k_x27_2794_ = lean_array_fget_borrowed(v_ks_2782_, v_x_2779_);
lean_inc(v_k_x27_2794_);
lean_inc_ref(v_x_2780_);
v___x_2795_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2777_, v_x_2780_, v_k_x27_2794_);
if (v___x_2795_ == 0)
{
lean_object* v___x_2797_; 
if (v_isShared_2786_ == 0)
{
v___x_2797_ = v___x_2785_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2801_; 
v_reuseFailAlloc_2801_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2801_, 0, v_ks_2782_);
lean_ctor_set(v_reuseFailAlloc_2801_, 1, v_vs_2783_);
v___x_2797_ = v_reuseFailAlloc_2801_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
lean_object* v___x_2798_; lean_object* v___x_2799_; 
v___x_2798_ = lean_unsigned_to_nat(1u);
v___x_2799_ = lean_nat_add(v_x_2779_, v___x_2798_);
lean_dec(v_x_2779_);
v_x_2778_ = v___x_2797_;
v_x_2779_ = v___x_2799_;
goto _start;
}
}
else
{
lean_object* v___x_2802_; lean_object* v___x_2803_; lean_object* v___x_2805_; 
v___x_2802_ = lean_array_fset(v_ks_2782_, v_x_2779_, v_x_2780_);
v___x_2803_ = lean_array_fset(v_vs_2783_, v_x_2779_, v_x_2781_);
lean_dec(v_x_2779_);
if (v_isShared_2786_ == 0)
{
lean_ctor_set(v___x_2785_, 1, v___x_2803_);
lean_ctor_set(v___x_2785_, 0, v___x_2802_);
v___x_2805_ = v___x_2785_;
goto v_reusejp_2804_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v___x_2802_);
lean_ctor_set(v_reuseFailAlloc_2806_, 1, v___x_2803_);
v___x_2805_ = v_reuseFailAlloc_2806_;
goto v_reusejp_2804_;
}
v_reusejp_2804_:
{
return v___x_2805_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v___x_2808_, lean_object* v_x_2809_, lean_object* v_x_2810_, lean_object* v_x_2811_, lean_object* v_x_2812_){
_start:
{
lean_object* v_res_2813_; 
v_res_2813_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_2808_, v_x_2809_, v_x_2810_, v_x_2811_, v_x_2812_);
lean_dec_ref(v___x_2808_);
return v_res_2813_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(lean_object* v___x_2814_, lean_object* v_n_2815_, lean_object* v_k_2816_, lean_object* v_v_2817_){
_start:
{
lean_object* v___x_2818_; lean_object* v___x_2819_; 
v___x_2818_ = lean_unsigned_to_nat(0u);
v___x_2819_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_2814_, v_n_2815_, v___x_2818_, v_k_2816_, v_v_2817_);
return v___x_2819_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v___x_2820_, lean_object* v_n_2821_, lean_object* v_k_2822_, lean_object* v_v_2823_){
_start:
{
lean_object* v_res_2824_; 
v_res_2824_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_2820_, v_n_2821_, v_k_2822_, v_v_2823_);
lean_dec_ref(v___x_2820_);
return v_res_2824_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2825_; 
v___x_2825_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2825_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(lean_object* v___x_2826_, lean_object* v_x_2827_, size_t v_x_2828_, size_t v_x_2829_, lean_object* v_x_2830_, lean_object* v_x_2831_){
_start:
{
if (lean_ptr_tag(v_x_2827_) == 0)
{
lean_object* v_es_2832_; size_t v___x_2833_; size_t v___x_2834_; lean_object* v_j_2835_; lean_object* v___x_2836_; uint8_t v___x_2837_; 
v_es_2832_ = lean_ctor_get(v_x_2827_, 0);
v___x_2833_ = ((size_t)31ULL);
v___x_2834_ = lean_usize_land(v_x_2828_, v___x_2833_);
v_j_2835_ = lean_usize_to_nat(v___x_2834_);
v___x_2836_ = lean_array_get_size(v_es_2832_);
v___x_2837_ = lean_nat_dec_lt(v_j_2835_, v___x_2836_);
if (v___x_2837_ == 0)
{
lean_dec(v_j_2835_);
lean_dec(v_x_2831_);
lean_dec_ref(v_x_2830_);
return v_x_2827_;
}
else
{
lean_object* v___x_2839_; uint8_t v_isShared_2840_; uint8_t v_isSharedCheck_2877_; 
lean_inc_ref(v_es_2832_);
v_isSharedCheck_2877_ = !lean_is_exclusive(v_x_2827_);
if (v_isSharedCheck_2877_ == 0)
{
lean_object* v_unused_2878_; 
v_unused_2878_ = lean_ctor_get(v_x_2827_, 0);
lean_dec(v_unused_2878_);
v___x_2839_ = v_x_2827_;
v_isShared_2840_ = v_isSharedCheck_2877_;
goto v_resetjp_2838_;
}
else
{
lean_dec(v_x_2827_);
v___x_2839_ = lean_box(0);
v_isShared_2840_ = v_isSharedCheck_2877_;
goto v_resetjp_2838_;
}
v_resetjp_2838_:
{
lean_object* v_xs_2841_; lean_object* v_v_2842_; lean_object* v___x_2843_; lean_object* v_xs_x27_2844_; lean_object* v___y_2846_; 
v_xs_2841_ = lean_ensure_exclusive_array(v_es_2832_);
v_v_2842_ = lean_array_fget_borrowed(v_xs_2841_, v_j_2835_);
v___x_2843_ = lean_box(0);
v_xs_x27_2844_ = lean_array_fset_exclusive_no_dec(v_xs_2841_, v_j_2835_, v___x_2843_);
switch(lean_obj_tag(v_v_2842_))
{
case 0:
{
lean_object* v_key_2851_; lean_object* v_val_2852_; lean_object* v___x_2854_; uint8_t v_isShared_2855_; uint8_t v_isSharedCheck_2862_; 
v_key_2851_ = lean_ctor_get(v_v_2842_, 0);
v_val_2852_ = lean_ctor_get(v_v_2842_, 1);
v_isSharedCheck_2862_ = !lean_is_exclusive(v_v_2842_);
if (v_isSharedCheck_2862_ == 0)
{
v___x_2854_ = v_v_2842_;
v_isShared_2855_ = v_isSharedCheck_2862_;
goto v_resetjp_2853_;
}
else
{
lean_inc(v_val_2852_);
lean_inc(v_key_2851_);
lean_dec(v_v_2842_);
v___x_2854_ = lean_box(0);
v_isShared_2855_ = v_isSharedCheck_2862_;
goto v_resetjp_2853_;
}
v_resetjp_2853_:
{
uint8_t v___x_2856_; 
lean_inc(v_key_2851_);
lean_inc_ref(v_x_2830_);
v___x_2856_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2826_, v_x_2830_, v_key_2851_);
if (v___x_2856_ == 0)
{
lean_object* v___x_2857_; lean_object* v___x_2858_; 
lean_del_object(v___x_2854_);
v___x_2857_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2851_, v_val_2852_, v_x_2830_, v_x_2831_);
v___x_2858_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2858_, 0, v___x_2857_);
v___y_2846_ = v___x_2858_;
goto v___jp_2845_;
}
else
{
lean_object* v___x_2860_; 
lean_dec(v_val_2852_);
lean_dec(v_key_2851_);
if (v_isShared_2855_ == 0)
{
lean_ctor_set(v___x_2854_, 1, v_x_2831_);
lean_ctor_set(v___x_2854_, 0, v_x_2830_);
v___x_2860_ = v___x_2854_;
goto v_reusejp_2859_;
}
else
{
lean_object* v_reuseFailAlloc_2861_; 
v_reuseFailAlloc_2861_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2861_, 0, v_x_2830_);
lean_ctor_set(v_reuseFailAlloc_2861_, 1, v_x_2831_);
v___x_2860_ = v_reuseFailAlloc_2861_;
goto v_reusejp_2859_;
}
v_reusejp_2859_:
{
v___y_2846_ = v___x_2860_;
goto v___jp_2845_;
}
}
}
}
case 1:
{
lean_object* v_node_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2875_; 
v_node_2863_ = lean_ctor_get(v_v_2842_, 0);
v_isSharedCheck_2875_ = !lean_is_exclusive(v_v_2842_);
if (v_isSharedCheck_2875_ == 0)
{
v___x_2865_ = v_v_2842_;
v_isShared_2866_ = v_isSharedCheck_2875_;
goto v_resetjp_2864_;
}
else
{
lean_inc(v_node_2863_);
lean_dec(v_v_2842_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2875_;
goto v_resetjp_2864_;
}
v_resetjp_2864_:
{
size_t v___x_2867_; size_t v___x_2868_; size_t v___x_2869_; size_t v___x_2870_; lean_object* v___x_2871_; lean_object* v___x_2873_; 
v___x_2867_ = ((size_t)5ULL);
v___x_2868_ = lean_usize_shift_right(v_x_2828_, v___x_2867_);
v___x_2869_ = ((size_t)1ULL);
v___x_2870_ = lean_usize_add(v_x_2829_, v___x_2869_);
v___x_2871_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2826_, v_node_2863_, v___x_2868_, v___x_2870_, v_x_2830_, v_x_2831_);
if (v_isShared_2866_ == 0)
{
lean_ctor_set(v___x_2865_, 0, v___x_2871_);
v___x_2873_ = v___x_2865_;
goto v_reusejp_2872_;
}
else
{
lean_object* v_reuseFailAlloc_2874_; 
v_reuseFailAlloc_2874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2874_, 0, v___x_2871_);
v___x_2873_ = v_reuseFailAlloc_2874_;
goto v_reusejp_2872_;
}
v_reusejp_2872_:
{
v___y_2846_ = v___x_2873_;
goto v___jp_2845_;
}
}
}
case 2:
{
lean_object* v___x_2876_; 
v___x_2876_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2876_, 0, v_x_2830_);
lean_ctor_set(v___x_2876_, 1, v_x_2831_);
v___y_2846_ = v___x_2876_;
goto v___jp_2845_;
}
default: LEAN_UNREACHABLE();
}
v___jp_2845_:
{
lean_object* v___x_2847_; lean_object* v___x_2849_; 
v___x_2847_ = lean_array_fset(v_xs_x27_2844_, v_j_2835_, v___y_2846_);
lean_dec(v_j_2835_);
if (v_isShared_2840_ == 0)
{
lean_ctor_set(v___x_2839_, 0, v___x_2847_);
v___x_2849_ = v___x_2839_;
goto v_reusejp_2848_;
}
else
{
lean_object* v_reuseFailAlloc_2850_; 
v_reuseFailAlloc_2850_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2850_, 0, v___x_2847_);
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
else
{
lean_object* v_ks_2879_; lean_object* v_vs_2880_; lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_2898_; 
v_ks_2879_ = lean_ctor_get(v_x_2827_, 0);
v_vs_2880_ = lean_ctor_get(v_x_2827_, 1);
v_isSharedCheck_2898_ = !lean_is_exclusive(v_x_2827_);
if (v_isSharedCheck_2898_ == 0)
{
v___x_2882_ = v_x_2827_;
v_isShared_2883_ = v_isSharedCheck_2898_;
goto v_resetjp_2881_;
}
else
{
lean_inc(v_vs_2880_);
lean_inc(v_ks_2879_);
lean_dec(v_x_2827_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_2898_;
goto v_resetjp_2881_;
}
v_resetjp_2881_:
{
lean_object* v___x_2885_; 
if (v_isShared_2883_ == 0)
{
v___x_2885_ = v___x_2882_;
goto v_reusejp_2884_;
}
else
{
lean_object* v_reuseFailAlloc_2897_; 
v_reuseFailAlloc_2897_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2897_, 0, v_ks_2879_);
lean_ctor_set(v_reuseFailAlloc_2897_, 1, v_vs_2880_);
v___x_2885_ = v_reuseFailAlloc_2897_;
goto v_reusejp_2884_;
}
v_reusejp_2884_:
{
lean_object* v_newNode_2886_; size_t v___x_2887_; uint8_t v___x_2888_; 
v_newNode_2886_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_2826_, v___x_2885_, v_x_2830_, v_x_2831_);
v___x_2887_ = ((size_t)7ULL);
v___x_2888_ = lean_usize_dec_le(v___x_2887_, v_x_2829_);
if (v___x_2888_ == 0)
{
lean_object* v___x_2889_; lean_object* v___x_2890_; uint8_t v___x_2891_; 
v___x_2889_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2886_);
v___x_2890_ = lean_unsigned_to_nat(4u);
v___x_2891_ = lean_nat_dec_lt(v___x_2889_, v___x_2890_);
lean_dec(v___x_2889_);
if (v___x_2891_ == 0)
{
lean_object* v_ks_2892_; lean_object* v_vs_2893_; lean_object* v___x_2894_; lean_object* v___x_2895_; lean_object* v___x_2896_; 
v_ks_2892_ = lean_ctor_get(v_newNode_2886_, 0);
lean_inc_ref(v_ks_2892_);
v_vs_2893_ = lean_ctor_get(v_newNode_2886_, 1);
lean_inc_ref(v_vs_2893_);
lean_dec_ref(v_newNode_2886_);
v___x_2894_ = lean_unsigned_to_nat(0u);
v___x_2895_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0);
v___x_2896_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_2826_, v_x_2829_, v_ks_2892_, v_vs_2893_, v___x_2894_, v___x_2895_);
lean_dec_ref(v_vs_2893_);
lean_dec_ref(v_ks_2892_);
return v___x_2896_;
}
else
{
return v_newNode_2886_;
}
}
else
{
return v_newNode_2886_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(lean_object* v___x_2899_, size_t v_depth_2900_, lean_object* v_keys_2901_, lean_object* v_vals_2902_, lean_object* v_i_2903_, lean_object* v_entries_2904_){
_start:
{
lean_object* v___x_2905_; uint8_t v___x_2906_; 
v___x_2905_ = lean_array_get_size(v_keys_2901_);
v___x_2906_ = lean_nat_dec_lt(v_i_2903_, v___x_2905_);
if (v___x_2906_ == 0)
{
lean_dec(v_i_2903_);
return v_entries_2904_;
}
else
{
lean_object* v_k_2907_; lean_object* v_v_2908_; uint64_t v___x_2909_; size_t v_h_2910_; size_t v___x_2911_; lean_object* v___x_2912_; size_t v___x_2913_; size_t v___x_2914_; size_t v___x_2915_; size_t v_h_2916_; lean_object* v___x_2917_; lean_object* v___x_2918_; 
v_k_2907_ = lean_array_fget_borrowed(v_keys_2901_, v_i_2903_);
v_v_2908_ = lean_array_fget_borrowed(v_vals_2902_, v_i_2903_);
v___x_2909_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2899_, v_k_2907_);
v_h_2910_ = lean_uint64_to_usize(v___x_2909_);
v___x_2911_ = ((size_t)5ULL);
v___x_2912_ = lean_unsigned_to_nat(1u);
v___x_2913_ = ((size_t)1ULL);
v___x_2914_ = lean_usize_sub(v_depth_2900_, v___x_2913_);
v___x_2915_ = lean_usize_mul(v___x_2911_, v___x_2914_);
v_h_2916_ = lean_usize_shift_right(v_h_2910_, v___x_2915_);
v___x_2917_ = lean_nat_add(v_i_2903_, v___x_2912_);
lean_dec(v_i_2903_);
lean_inc(v_v_2908_);
lean_inc(v_k_2907_);
v___x_2918_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2899_, v_entries_2904_, v_h_2916_, v_depth_2900_, v_k_2907_, v_v_2908_);
v_i_2903_ = v___x_2917_;
v_entries_2904_ = v___x_2918_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v___x_2920_, lean_object* v_depth_2921_, lean_object* v_keys_2922_, lean_object* v_vals_2923_, lean_object* v_i_2924_, lean_object* v_entries_2925_){
_start:
{
size_t v_depth_boxed_2926_; lean_object* v_res_2927_; 
v_depth_boxed_2926_ = lean_unbox_usize(v_depth_2921_);
lean_dec(v_depth_2921_);
v_res_2927_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_2920_, v_depth_boxed_2926_, v_keys_2922_, v_vals_2923_, v_i_2924_, v_entries_2925_);
lean_dec_ref(v_vals_2923_);
lean_dec_ref(v_keys_2922_);
lean_dec_ref(v___x_2920_);
return v_res_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___boxed(lean_object* v___x_2928_, lean_object* v_x_2929_, lean_object* v_x_2930_, lean_object* v_x_2931_, lean_object* v_x_2932_, lean_object* v_x_2933_){
_start:
{
size_t v_x_25759__boxed_2934_; size_t v_x_25760__boxed_2935_; lean_object* v_res_2936_; 
v_x_25759__boxed_2934_ = lean_unbox_usize(v_x_2930_);
lean_dec(v_x_2930_);
v_x_25760__boxed_2935_ = lean_unbox_usize(v_x_2931_);
lean_dec(v_x_2931_);
v_res_2936_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2928_, v_x_2929_, v_x_25759__boxed_2934_, v_x_25760__boxed_2935_, v_x_2932_, v_x_2933_);
lean_dec_ref(v___x_2928_);
return v_res_2936_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(lean_object* v___x_2937_, lean_object* v_x_2938_, lean_object* v_x_2939_, lean_object* v_x_2940_){
_start:
{
uint64_t v___x_2941_; size_t v___x_2942_; size_t v___x_2943_; lean_object* v___x_2944_; 
v___x_2941_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2937_, v_x_2939_);
v___x_2942_ = lean_uint64_to_usize(v___x_2941_);
v___x_2943_ = ((size_t)1ULL);
v___x_2944_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2937_, v_x_2938_, v___x_2942_, v___x_2943_, v_x_2939_, v_x_2940_);
return v___x_2944_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg___boxed(lean_object* v___x_2945_, lean_object* v_x_2946_, lean_object* v_x_2947_, lean_object* v_x_2948_){
_start:
{
lean_object* v_res_2949_; 
v_res_2949_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v___x_2945_, v_x_2946_, v_x_2947_, v_x_2948_);
lean_dec_ref(v___x_2945_);
return v_res_2949_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(lean_object* v_lhs_2954_, lean_object* v_rootNew_2955_, uint8_t v_a_2956_, lean_object* v_a_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_){
_start:
{
lean_object* v_snd_2965_; lean_object* v___x_2967_; uint8_t v_isShared_2968_; uint8_t v_isSharedCheck_3155_; 
v_snd_2965_ = lean_ctor_get(v_a_2957_, 1);
v_isSharedCheck_3155_ = !lean_is_exclusive(v_a_2957_);
if (v_isSharedCheck_3155_ == 0)
{
lean_object* v_unused_3156_; 
v_unused_3156_ = lean_ctor_get(v_a_2957_, 0);
lean_dec(v_unused_3156_);
v___x_2967_ = v_a_2957_;
v_isShared_2968_ = v_isSharedCheck_3155_;
goto v_resetjp_2966_;
}
else
{
lean_inc(v_snd_2965_);
lean_dec(v_a_2957_);
v___x_2967_ = lean_box(0);
v_isShared_2968_ = v_isSharedCheck_3155_;
goto v_resetjp_2966_;
}
v_resetjp_2966_:
{
lean_object* v___x_2969_; lean_object* v___x_2970_; lean_object* v___x_2971_; 
v___x_2969_ = lean_box(0);
v___x_2970_ = lean_st_ref_get(v___y_2958_);
lean_inc(v_snd_2965_);
v___x_2971_ = l_Lean_Meta_Grind_Goal_getENode(v___x_2970_, v_snd_2965_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_);
lean_dec(v___x_2970_);
if (lean_ptr_tag(v___x_2971_) == 0)
{
lean_object* v_a_2972_; lean_object* v___x_2974_; uint8_t v_isShared_2975_; uint8_t v_isSharedCheck_3146_; 
v_a_2972_ = lean_ctor_get(v___x_2971_, 0);
v_isSharedCheck_3146_ = !lean_is_exclusive(v___x_2971_);
if (v_isSharedCheck_3146_ == 0)
{
v___x_2974_ = v___x_2971_;
v_isShared_2975_ = v_isSharedCheck_3146_;
goto v_resetjp_2973_;
}
else
{
lean_inc(v_a_2972_);
lean_dec(v___x_2971_);
v___x_2974_ = lean_box(0);
v_isShared_2975_ = v_isSharedCheck_3146_;
goto v_resetjp_2973_;
}
v_resetjp_2973_:
{
lean_object* v_self_2976_; lean_object* v_next_2977_; lean_object* v_congr_2978_; lean_object* v_target_x3f_2979_; lean_object* v_proof_x3f_2980_; uint8_t v_flipped_2981_; lean_object* v_size_2982_; uint8_t v_interpreted_2983_; uint8_t v_ctor_2984_; uint8_t v_hasLambdas_2985_; uint8_t v_heqProofs_2986_; lean_object* v_idx_2987_; lean_object* v_generation_2988_; lean_object* v_mt_2989_; lean_object* v_sTerms_2990_; uint8_t v_funCC_2991_; lean_object* v_ematchDiagSource_2992_; lean_object* v___x_2994_; uint8_t v_isShared_2995_; uint8_t v_isSharedCheck_3144_; 
v_self_2976_ = lean_ctor_get(v_a_2972_, 0);
v_next_2977_ = lean_ctor_get(v_a_2972_, 1);
v_congr_2978_ = lean_ctor_get(v_a_2972_, 3);
v_target_x3f_2979_ = lean_ctor_get(v_a_2972_, 4);
v_proof_x3f_2980_ = lean_ctor_get(v_a_2972_, 5);
v_flipped_2981_ = lean_ctor_get_uint8(v_a_2972_, sizeof(void*)*12);
v_size_2982_ = lean_ctor_get(v_a_2972_, 6);
v_interpreted_2983_ = lean_ctor_get_uint8(v_a_2972_, sizeof(void*)*12 + 1);
v_ctor_2984_ = lean_ctor_get_uint8(v_a_2972_, sizeof(void*)*12 + 2);
v_hasLambdas_2985_ = lean_ctor_get_uint8(v_a_2972_, sizeof(void*)*12 + 3);
v_heqProofs_2986_ = lean_ctor_get_uint8(v_a_2972_, sizeof(void*)*12 + 4);
v_idx_2987_ = lean_ctor_get(v_a_2972_, 7);
v_generation_2988_ = lean_ctor_get(v_a_2972_, 8);
v_mt_2989_ = lean_ctor_get(v_a_2972_, 9);
v_sTerms_2990_ = lean_ctor_get(v_a_2972_, 10);
v_funCC_2991_ = lean_ctor_get_uint8(v_a_2972_, sizeof(void*)*12 + 5);
v_ematchDiagSource_2992_ = lean_ctor_get(v_a_2972_, 11);
v_isSharedCheck_3144_ = !lean_is_exclusive(v_a_2972_);
if (v_isSharedCheck_3144_ == 0)
{
lean_object* v_unused_3145_; 
v_unused_3145_ = lean_ctor_get(v_a_2972_, 2);
lean_dec(v_unused_3145_);
v___x_2994_ = v_a_2972_;
v_isShared_2995_ = v_isSharedCheck_3144_;
goto v_resetjp_2993_;
}
else
{
lean_inc(v_ematchDiagSource_2992_);
lean_inc(v_sTerms_2990_);
lean_inc(v_mt_2989_);
lean_inc(v_generation_2988_);
lean_inc(v_idx_2987_);
lean_inc(v_size_2982_);
lean_inc(v_proof_x3f_2980_);
lean_inc(v_target_x3f_2979_);
lean_inc(v_congr_2978_);
lean_inc(v_next_2977_);
lean_inc(v_self_2976_);
lean_dec(v_a_2972_);
v___x_2994_ = lean_box(0);
v_isShared_2995_ = v_isSharedCheck_3144_;
goto v_resetjp_2993_;
}
v_resetjp_2993_:
{
lean_object* v___x_3012_; 
lean_inc(v_ematchDiagSource_2992_);
lean_inc(v_sTerms_2990_);
lean_inc(v_mt_2989_);
lean_inc(v_generation_2988_);
lean_inc(v_idx_2987_);
lean_inc(v_size_2982_);
lean_inc(v_proof_x3f_2980_);
lean_inc(v_target_x3f_2979_);
lean_inc_ref(v_rootNew_2955_);
lean_inc_ref(v_next_2977_);
lean_inc_ref(v_self_2976_);
if (v_isShared_2995_ == 0)
{
lean_ctor_set(v___x_2994_, 2, v_rootNew_2955_);
v___x_3012_ = v___x_2994_;
goto v_reusejp_3011_;
}
else
{
lean_object* v_reuseFailAlloc_3143_; 
v_reuseFailAlloc_3143_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3143_, 0, v_self_2976_);
lean_ctor_set(v_reuseFailAlloc_3143_, 1, v_next_2977_);
lean_ctor_set(v_reuseFailAlloc_3143_, 2, v_rootNew_2955_);
lean_ctor_set(v_reuseFailAlloc_3143_, 3, v_congr_2978_);
lean_ctor_set(v_reuseFailAlloc_3143_, 4, v_target_x3f_2979_);
lean_ctor_set(v_reuseFailAlloc_3143_, 5, v_proof_x3f_2980_);
lean_ctor_set(v_reuseFailAlloc_3143_, 6, v_size_2982_);
lean_ctor_set(v_reuseFailAlloc_3143_, 7, v_idx_2987_);
lean_ctor_set(v_reuseFailAlloc_3143_, 8, v_generation_2988_);
lean_ctor_set(v_reuseFailAlloc_3143_, 9, v_mt_2989_);
lean_ctor_set(v_reuseFailAlloc_3143_, 10, v_sTerms_2990_);
lean_ctor_set(v_reuseFailAlloc_3143_, 11, v_ematchDiagSource_2992_);
lean_ctor_set_uint8(v_reuseFailAlloc_3143_, sizeof(void*)*12, v_flipped_2981_);
lean_ctor_set_uint8(v_reuseFailAlloc_3143_, sizeof(void*)*12 + 1, v_interpreted_2983_);
lean_ctor_set_uint8(v_reuseFailAlloc_3143_, sizeof(void*)*12 + 2, v_ctor_2984_);
lean_ctor_set_uint8(v_reuseFailAlloc_3143_, sizeof(void*)*12 + 3, v_hasLambdas_2985_);
lean_ctor_set_uint8(v_reuseFailAlloc_3143_, sizeof(void*)*12 + 4, v_heqProofs_2986_);
lean_ctor_set_uint8(v_reuseFailAlloc_3143_, sizeof(void*)*12 + 5, v_funCC_2991_);
v___x_3012_ = v_reuseFailAlloc_3143_;
goto v_reusejp_3011_;
}
v___jp_2996_:
{
size_t v___x_2997_; size_t v___x_2998_; uint8_t v___x_2999_; 
v___x_2997_ = lean_ptr_addr(v_next_2977_);
v___x_2998_ = lean_ptr_addr(v_lhs_2954_);
v___x_2999_ = lean_usize_dec_eq(v___x_2997_, v___x_2998_);
if (v___x_2999_ == 0)
{
lean_object* v___x_3001_; 
lean_del_object(v___x_2974_);
lean_dec(v_snd_2965_);
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 1, v_next_2977_);
lean_ctor_set(v___x_2967_, 0, v___x_2969_);
v___x_3001_ = v___x_2967_;
goto v_reusejp_3000_;
}
else
{
lean_object* v_reuseFailAlloc_3003_; 
v_reuseFailAlloc_3003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3003_, 0, v___x_2969_);
lean_ctor_set(v_reuseFailAlloc_3003_, 1, v_next_2977_);
v___x_3001_ = v_reuseFailAlloc_3003_;
goto v_reusejp_3000_;
}
v_reusejp_3000_:
{
v_a_2957_ = v___x_3001_;
goto _start;
}
}
else
{
lean_object* v___x_3004_; lean_object* v___x_3006_; 
lean_dec_ref(v_next_2977_);
lean_dec_ref(v_rootNew_2955_);
v___x_3004_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__0));
if (v_isShared_2968_ == 0)
{
lean_ctor_set(v___x_2967_, 0, v___x_3004_);
v___x_3006_ = v___x_2967_;
goto v_reusejp_3005_;
}
else
{
lean_object* v_reuseFailAlloc_3010_; 
v_reuseFailAlloc_3010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3010_, 0, v___x_3004_);
lean_ctor_set(v_reuseFailAlloc_3010_, 1, v_snd_2965_);
v___x_3006_ = v_reuseFailAlloc_3010_;
goto v_reusejp_3005_;
}
v_reusejp_3005_:
{
lean_object* v___x_3008_; 
if (v_isShared_2975_ == 0)
{
lean_ctor_set(v___x_2974_, 0, v___x_3006_);
v___x_3008_ = v___x_2974_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3009_; 
v_reuseFailAlloc_3009_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3009_, 0, v___x_3006_);
v___x_3008_ = v_reuseFailAlloc_3009_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
return v___x_3008_;
}
}
}
}
v_reusejp_3011_:
{
lean_object* v___x_3013_; 
lean_inc_ref(v___x_3012_);
lean_inc_ref(v_self_2976_);
v___x_3013_ = l_Lean_Meta_Grind_setENode___redArg(v_self_2976_, v___x_3012_, v___y_2958_);
if (lean_ptr_tag(v___x_3013_) == 0)
{
lean_dec_ref_known(v___x_3013_, 1);
if (v_a_2956_ == 0)
{
lean_dec_ref(v___x_3012_);
lean_dec(v_ematchDiagSource_2992_);
lean_dec(v_sTerms_2990_);
lean_dec(v_mt_2989_);
lean_dec(v_generation_2988_);
lean_dec(v_idx_2987_);
lean_dec(v_size_2982_);
lean_dec(v_proof_x3f_2980_);
lean_dec(v_target_x3f_2979_);
lean_dec_ref(v_self_2976_);
goto v___jp_2996_;
}
else
{
lean_object* v___x_3014_; lean_object* v___x_3015_; uint8_t v___x_3016_; 
v___x_3014_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1));
v___x_3015_ = lean_unsigned_to_nat(3u);
v___x_3016_ = l_Lean_Expr_isAppOfArity(v_self_2976_, v___x_3014_, v___x_3015_);
if (v___x_3016_ == 0)
{
lean_dec_ref(v___x_3012_);
lean_dec(v_ematchDiagSource_2992_);
lean_dec(v_sTerms_2990_);
lean_dec(v_mt_2989_);
lean_dec(v_generation_2988_);
lean_dec(v_idx_2987_);
lean_dec(v_size_2982_);
lean_dec(v_proof_x3f_2980_);
lean_dec(v_target_x3f_2979_);
lean_dec_ref(v_self_2976_);
goto v___jp_2996_;
}
else
{
uint8_t v___x_3017_; 
v___x_3017_ = l_Lean_Meta_Grind_ENode_isCongrRoot(v___x_3012_);
lean_dec_ref(v___x_3012_);
if (v___x_3017_ == 0)
{
lean_object* v___x_3018_; lean_object* v_toGoalState_3019_; lean_object* v_enodeMap_3020_; lean_object* v_congrTable_3021_; lean_object* v___x_3022_; 
v___x_3018_ = lean_st_ref_get(v___y_2958_);
v_toGoalState_3019_ = lean_ctor_get(v___x_3018_, 0);
lean_inc_ref(v_toGoalState_3019_);
lean_dec(v___x_3018_);
v_enodeMap_3020_ = lean_ctor_get(v_toGoalState_3019_, 1);
lean_inc_ref(v_enodeMap_3020_);
v_congrTable_3021_ = lean_ctor_get(v_toGoalState_3019_, 4);
lean_inc_ref(v_congrTable_3021_);
lean_dec_ref(v_toGoalState_3019_);
lean_inc_ref(v_self_2976_);
v___x_3022_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v_enodeMap_3020_, v_congrTable_3021_, v_self_2976_);
lean_dec_ref(v_congrTable_3021_);
lean_dec_ref(v_enodeMap_3020_);
if (!lean_is_scalar(v___x_3022_))
{
lean_object* v_val_3023_; lean_object* v_fst_3024_; lean_object* v___x_3025_; 
v_val_3023_ = lean_ctor_get(v___x_3022_, 0);
lean_inc(v_val_3023_);
lean_dec_ref_known(v___x_3022_, 1);
v_fst_3024_ = lean_ctor_get(v_val_3023_, 0);
lean_inc(v_fst_3024_);
lean_dec(v_val_3023_);
v___x_3025_ = l_Lean_Meta_Sym_isFalseExpr___redArg(v_fst_3024_, v___y_2959_);
if (lean_ptr_tag(v___x_3025_) == 0)
{
lean_object* v_a_3026_; uint8_t v___x_3027_; 
v_a_3026_ = lean_ctor_get(v___x_3025_, 0);
lean_inc(v_a_3026_);
lean_dec_ref_known(v___x_3025_, 1);
v___x_3027_ = lean_unbox(v_a_3026_);
lean_dec(v_a_3026_);
if (v___x_3027_ == 0)
{
lean_object* v___x_3028_; lean_object* v_toGoalState_3029_; lean_object* v_mvarId_3030_; lean_object* v___x_3032_; uint8_t v_isShared_3033_; uint8_t v_isSharedCheck_3126_; 
v___x_3028_ = lean_st_ref_take(v___y_2958_);
v_toGoalState_3029_ = lean_ctor_get(v___x_3028_, 0);
v_mvarId_3030_ = lean_ctor_get(v___x_3028_, 1);
v_isSharedCheck_3126_ = !lean_is_exclusive(v___x_3028_);
if (v_isSharedCheck_3126_ == 0)
{
v___x_3032_ = v___x_3028_;
v_isShared_3033_ = v_isSharedCheck_3126_;
goto v_resetjp_3031_;
}
else
{
lean_inc(v_mvarId_3030_);
lean_inc(v_toGoalState_3029_);
lean_dec(v___x_3028_);
v___x_3032_ = lean_box(0);
v_isShared_3033_ = v_isSharedCheck_3126_;
goto v_resetjp_3031_;
}
v_resetjp_3031_:
{
lean_object* v_nextDeclIdx_3034_; lean_object* v_enodeMap_3035_; lean_object* v_exprs_3036_; lean_object* v_parents_3037_; lean_object* v_congrTable_3038_; lean_object* v_appMap_3039_; lean_object* v_indicesFound_3040_; lean_object* v_toProcess_3041_; lean_object* v_internalizing_3042_; uint8_t v_inconsistent_3043_; lean_object* v_nextIdx_3044_; lean_object* v_newRawFacts_3045_; lean_object* v_facts_3046_; lean_object* v_extThms_3047_; lean_object* v_numExtInstances_3048_; lean_object* v_ematch_3049_; lean_object* v_inj_3050_; lean_object* v_split_3051_; lean_object* v_clean_3052_; lean_object* v_sstates_3053_; lean_object* v_goalStack_3054_; uint64_t v_introBase_3055_; lean_object* v_numIntros_3056_; lean_object* v_relevance_3057_; lean_object* v___x_3059_; uint8_t v_isShared_3060_; uint8_t v_isSharedCheck_3125_; 
v_nextDeclIdx_3034_ = lean_ctor_get(v_toGoalState_3029_, 0);
v_enodeMap_3035_ = lean_ctor_get(v_toGoalState_3029_, 1);
v_exprs_3036_ = lean_ctor_get(v_toGoalState_3029_, 2);
v_parents_3037_ = lean_ctor_get(v_toGoalState_3029_, 3);
v_congrTable_3038_ = lean_ctor_get(v_toGoalState_3029_, 4);
v_appMap_3039_ = lean_ctor_get(v_toGoalState_3029_, 5);
v_indicesFound_3040_ = lean_ctor_get(v_toGoalState_3029_, 6);
v_toProcess_3041_ = lean_ctor_get(v_toGoalState_3029_, 7);
v_internalizing_3042_ = lean_ctor_get(v_toGoalState_3029_, 8);
v_inconsistent_3043_ = lean_ctor_get_uint8(v_toGoalState_3029_, sizeof(void*)*22 + 8);
v_nextIdx_3044_ = lean_ctor_get(v_toGoalState_3029_, 9);
v_newRawFacts_3045_ = lean_ctor_get(v_toGoalState_3029_, 10);
v_facts_3046_ = lean_ctor_get(v_toGoalState_3029_, 11);
v_extThms_3047_ = lean_ctor_get(v_toGoalState_3029_, 12);
v_numExtInstances_3048_ = lean_ctor_get(v_toGoalState_3029_, 13);
v_ematch_3049_ = lean_ctor_get(v_toGoalState_3029_, 14);
v_inj_3050_ = lean_ctor_get(v_toGoalState_3029_, 15);
v_split_3051_ = lean_ctor_get(v_toGoalState_3029_, 16);
v_clean_3052_ = lean_ctor_get(v_toGoalState_3029_, 17);
v_sstates_3053_ = lean_ctor_get(v_toGoalState_3029_, 18);
v_goalStack_3054_ = lean_ctor_get(v_toGoalState_3029_, 19);
v_introBase_3055_ = lean_ctor_get_uint64(v_toGoalState_3029_, sizeof(void*)*22);
v_numIntros_3056_ = lean_ctor_get(v_toGoalState_3029_, 20);
v_relevance_3057_ = lean_ctor_get(v_toGoalState_3029_, 21);
v_isSharedCheck_3125_ = !lean_is_exclusive(v_toGoalState_3029_);
if (v_isSharedCheck_3125_ == 0)
{
v___x_3059_ = v_toGoalState_3029_;
v_isShared_3060_ = v_isSharedCheck_3125_;
goto v_resetjp_3058_;
}
else
{
lean_inc(v_relevance_3057_);
lean_inc(v_numIntros_3056_);
lean_inc(v_goalStack_3054_);
lean_inc(v_sstates_3053_);
lean_inc(v_clean_3052_);
lean_inc(v_split_3051_);
lean_inc(v_inj_3050_);
lean_inc(v_ematch_3049_);
lean_inc(v_numExtInstances_3048_);
lean_inc(v_extThms_3047_);
lean_inc(v_facts_3046_);
lean_inc(v_newRawFacts_3045_);
lean_inc(v_nextIdx_3044_);
lean_inc(v_internalizing_3042_);
lean_inc(v_toProcess_3041_);
lean_inc(v_indicesFound_3040_);
lean_inc(v_appMap_3039_);
lean_inc(v_congrTable_3038_);
lean_inc(v_parents_3037_);
lean_inc(v_exprs_3036_);
lean_inc(v_enodeMap_3035_);
lean_inc(v_nextDeclIdx_3034_);
lean_dec(v_toGoalState_3029_);
v___x_3059_ = lean_box(0);
v_isShared_3060_ = v_isSharedCheck_3125_;
goto v_resetjp_3058_;
}
v_resetjp_3058_:
{
lean_object* v___x_3061_; lean_object* v___x_3062_; lean_object* v___x_3064_; 
v___x_3061_ = lean_box(0);
lean_inc_ref(v_self_2976_);
v___x_3062_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v_enodeMap_3035_, v_congrTable_3038_, v_self_2976_, v___x_3061_);
if (v_isShared_3060_ == 0)
{
lean_ctor_set(v___x_3059_, 4, v___x_3062_);
v___x_3064_ = v___x_3059_;
goto v_reusejp_3063_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v_nextDeclIdx_3034_);
lean_ctor_set(v_reuseFailAlloc_3124_, 1, v_enodeMap_3035_);
lean_ctor_set(v_reuseFailAlloc_3124_, 2, v_exprs_3036_);
lean_ctor_set(v_reuseFailAlloc_3124_, 3, v_parents_3037_);
lean_ctor_set(v_reuseFailAlloc_3124_, 4, v___x_3062_);
lean_ctor_set(v_reuseFailAlloc_3124_, 5, v_appMap_3039_);
lean_ctor_set(v_reuseFailAlloc_3124_, 6, v_indicesFound_3040_);
lean_ctor_set(v_reuseFailAlloc_3124_, 7, v_toProcess_3041_);
lean_ctor_set(v_reuseFailAlloc_3124_, 8, v_internalizing_3042_);
lean_ctor_set(v_reuseFailAlloc_3124_, 9, v_nextIdx_3044_);
lean_ctor_set(v_reuseFailAlloc_3124_, 10, v_newRawFacts_3045_);
lean_ctor_set(v_reuseFailAlloc_3124_, 11, v_facts_3046_);
lean_ctor_set(v_reuseFailAlloc_3124_, 12, v_extThms_3047_);
lean_ctor_set(v_reuseFailAlloc_3124_, 13, v_numExtInstances_3048_);
lean_ctor_set(v_reuseFailAlloc_3124_, 14, v_ematch_3049_);
lean_ctor_set(v_reuseFailAlloc_3124_, 15, v_inj_3050_);
lean_ctor_set(v_reuseFailAlloc_3124_, 16, v_split_3051_);
lean_ctor_set(v_reuseFailAlloc_3124_, 17, v_clean_3052_);
lean_ctor_set(v_reuseFailAlloc_3124_, 18, v_sstates_3053_);
lean_ctor_set(v_reuseFailAlloc_3124_, 19, v_goalStack_3054_);
lean_ctor_set(v_reuseFailAlloc_3124_, 20, v_numIntros_3056_);
lean_ctor_set(v_reuseFailAlloc_3124_, 21, v_relevance_3057_);
lean_ctor_set_uint8(v_reuseFailAlloc_3124_, sizeof(void*)*22 + 8, v_inconsistent_3043_);
lean_ctor_set_uint64(v_reuseFailAlloc_3124_, sizeof(void*)*22, v_introBase_3055_);
v___x_3064_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3063_;
}
v_reusejp_3063_:
{
lean_object* v___x_3066_; 
if (v_isShared_3033_ == 0)
{
lean_ctor_set(v___x_3032_, 0, v___x_3064_);
v___x_3066_ = v___x_3032_;
goto v_reusejp_3065_;
}
else
{
lean_object* v_reuseFailAlloc_3123_; 
v_reuseFailAlloc_3123_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3123_, 0, v___x_3064_);
lean_ctor_set(v_reuseFailAlloc_3123_, 1, v_mvarId_3030_);
v___x_3066_ = v_reuseFailAlloc_3123_;
goto v_reusejp_3065_;
}
v_reusejp_3065_:
{
lean_object* v___x_3067_; lean_object* v___x_3068_; lean_object* v___x_3069_; 
v___x_3067_ = lean_st_ref_put(v___y_2958_, v___x_3066_);
lean_inc_ref(v_rootNew_2955_);
lean_inc_ref(v_next_2977_);
lean_inc_ref_n(v_self_2976_, 3);
v___x_3068_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v___x_3068_, 0, v_self_2976_);
lean_ctor_set(v___x_3068_, 1, v_next_2977_);
lean_ctor_set(v___x_3068_, 2, v_rootNew_2955_);
lean_ctor_set(v___x_3068_, 3, v_self_2976_);
lean_ctor_set(v___x_3068_, 4, v_target_x3f_2979_);
lean_ctor_set(v___x_3068_, 5, v_proof_x3f_2980_);
lean_ctor_set(v___x_3068_, 6, v_size_2982_);
lean_ctor_set(v___x_3068_, 7, v_idx_2987_);
lean_ctor_set(v___x_3068_, 8, v_generation_2988_);
lean_ctor_set(v___x_3068_, 9, v_mt_2989_);
lean_ctor_set(v___x_3068_, 10, v_sTerms_2990_);
lean_ctor_set(v___x_3068_, 11, v_ematchDiagSource_2992_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*12, v_flipped_2981_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*12 + 1, v_interpreted_2983_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*12 + 2, v_ctor_2984_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*12 + 3, v_hasLambdas_2985_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*12 + 4, v_heqProofs_2986_);
lean_ctor_set_uint8(v___x_3068_, sizeof(void*)*12 + 5, v_funCC_2991_);
v___x_3069_ = l_Lean_Meta_Grind_setENode___redArg(v_self_2976_, v___x_3068_, v___y_2958_);
if (lean_ptr_tag(v___x_3069_) == 0)
{
lean_object* v___x_3070_; lean_object* v___x_3071_; 
lean_dec_ref_known(v___x_3069_, 1);
v___x_3070_ = lean_st_ref_get(v___y_2958_);
lean_inc(v_fst_3024_);
v___x_3071_ = l_Lean_Meta_Grind_Goal_getENode(v___x_3070_, v_fst_3024_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_);
lean_dec(v___x_3070_);
if (lean_ptr_tag(v___x_3071_) == 0)
{
lean_object* v_a_3072_; lean_object* v_self_3073_; lean_object* v_next_3074_; lean_object* v_root_3075_; lean_object* v_target_x3f_3076_; lean_object* v_proof_x3f_3077_; uint8_t v_flipped_3078_; lean_object* v_size_3079_; uint8_t v_interpreted_3080_; uint8_t v_ctor_3081_; uint8_t v_hasLambdas_3082_; uint8_t v_heqProofs_3083_; lean_object* v_idx_3084_; lean_object* v_generation_3085_; lean_object* v_mt_3086_; lean_object* v_sTerms_3087_; uint8_t v_funCC_3088_; lean_object* v_ematchDiagSource_3089_; lean_object* v___x_3091_; uint8_t v_isShared_3092_; uint8_t v_isSharedCheck_3105_; 
v_a_3072_ = lean_ctor_get(v___x_3071_, 0);
lean_inc(v_a_3072_);
lean_dec_ref_known(v___x_3071_, 1);
v_self_3073_ = lean_ctor_get(v_a_3072_, 0);
v_next_3074_ = lean_ctor_get(v_a_3072_, 1);
v_root_3075_ = lean_ctor_get(v_a_3072_, 2);
v_target_x3f_3076_ = lean_ctor_get(v_a_3072_, 4);
v_proof_x3f_3077_ = lean_ctor_get(v_a_3072_, 5);
v_flipped_3078_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*12);
v_size_3079_ = lean_ctor_get(v_a_3072_, 6);
v_interpreted_3080_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*12 + 1);
v_ctor_3081_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*12 + 2);
v_hasLambdas_3082_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*12 + 3);
v_heqProofs_3083_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*12 + 4);
v_idx_3084_ = lean_ctor_get(v_a_3072_, 7);
v_generation_3085_ = lean_ctor_get(v_a_3072_, 8);
v_mt_3086_ = lean_ctor_get(v_a_3072_, 9);
v_sTerms_3087_ = lean_ctor_get(v_a_3072_, 10);
v_funCC_3088_ = lean_ctor_get_uint8(v_a_3072_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3089_ = lean_ctor_get(v_a_3072_, 11);
v_isSharedCheck_3105_ = !lean_is_exclusive(v_a_3072_);
if (v_isSharedCheck_3105_ == 0)
{
lean_object* v_unused_3106_; 
v_unused_3106_ = lean_ctor_get(v_a_3072_, 3);
lean_dec(v_unused_3106_);
v___x_3091_ = v_a_3072_;
v_isShared_3092_ = v_isSharedCheck_3105_;
goto v_resetjp_3090_;
}
else
{
lean_inc(v_ematchDiagSource_3089_);
lean_inc(v_sTerms_3087_);
lean_inc(v_mt_3086_);
lean_inc(v_generation_3085_);
lean_inc(v_idx_3084_);
lean_inc(v_size_3079_);
lean_inc(v_proof_x3f_3077_);
lean_inc(v_target_x3f_3076_);
lean_inc(v_root_3075_);
lean_inc(v_next_3074_);
lean_inc(v_self_3073_);
lean_dec(v_a_3072_);
v___x_3091_ = lean_box(0);
v_isShared_3092_ = v_isSharedCheck_3105_;
goto v_resetjp_3090_;
}
v_resetjp_3090_:
{
lean_object* v___x_3094_; 
if (v_isShared_3092_ == 0)
{
lean_ctor_set(v___x_3091_, 3, v_self_2976_);
v___x_3094_ = v___x_3091_;
goto v_reusejp_3093_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v_self_3073_);
lean_ctor_set(v_reuseFailAlloc_3104_, 1, v_next_3074_);
lean_ctor_set(v_reuseFailAlloc_3104_, 2, v_root_3075_);
lean_ctor_set(v_reuseFailAlloc_3104_, 3, v_self_2976_);
lean_ctor_set(v_reuseFailAlloc_3104_, 4, v_target_x3f_3076_);
lean_ctor_set(v_reuseFailAlloc_3104_, 5, v_proof_x3f_3077_);
lean_ctor_set(v_reuseFailAlloc_3104_, 6, v_size_3079_);
lean_ctor_set(v_reuseFailAlloc_3104_, 7, v_idx_3084_);
lean_ctor_set(v_reuseFailAlloc_3104_, 8, v_generation_3085_);
lean_ctor_set(v_reuseFailAlloc_3104_, 9, v_mt_3086_);
lean_ctor_set(v_reuseFailAlloc_3104_, 10, v_sTerms_3087_);
lean_ctor_set(v_reuseFailAlloc_3104_, 11, v_ematchDiagSource_3089_);
lean_ctor_set_uint8(v_reuseFailAlloc_3104_, sizeof(void*)*12, v_flipped_3078_);
lean_ctor_set_uint8(v_reuseFailAlloc_3104_, sizeof(void*)*12 + 1, v_interpreted_3080_);
lean_ctor_set_uint8(v_reuseFailAlloc_3104_, sizeof(void*)*12 + 2, v_ctor_3081_);
lean_ctor_set_uint8(v_reuseFailAlloc_3104_, sizeof(void*)*12 + 3, v_hasLambdas_3082_);
lean_ctor_set_uint8(v_reuseFailAlloc_3104_, sizeof(void*)*12 + 4, v_heqProofs_3083_);
lean_ctor_set_uint8(v_reuseFailAlloc_3104_, sizeof(void*)*12 + 5, v_funCC_3088_);
v___x_3094_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3093_;
}
v_reusejp_3093_:
{
lean_object* v___x_3095_; 
v___x_3095_ = l_Lean_Meta_Grind_setENode___redArg(v_fst_3024_, v___x_3094_, v___y_2958_);
if (lean_ptr_tag(v___x_3095_) == 0)
{
lean_dec_ref_known(v___x_3095_, 1);
goto v___jp_2996_;
}
else
{
lean_object* v_a_3096_; lean_object* v___x_3098_; uint8_t v_isShared_3099_; uint8_t v_isSharedCheck_3103_; 
lean_dec_ref(v_next_2977_);
lean_del_object(v___x_2974_);
lean_del_object(v___x_2967_);
lean_dec(v_snd_2965_);
lean_dec_ref(v_rootNew_2955_);
v_a_3096_ = lean_ctor_get(v___x_3095_, 0);
v_isSharedCheck_3103_ = !lean_is_exclusive(v___x_3095_);
if (v_isSharedCheck_3103_ == 0)
{
v___x_3098_ = v___x_3095_;
v_isShared_3099_ = v_isSharedCheck_3103_;
goto v_resetjp_3097_;
}
else
{
lean_inc(v_a_3096_);
lean_dec(v___x_3095_);
v___x_3098_ = lean_box(0);
v_isShared_3099_ = v_isSharedCheck_3103_;
goto v_resetjp_3097_;
}
v_resetjp_3097_:
{
lean_object* v___x_3101_; 
if (v_isShared_3099_ == 0)
{
v___x_3101_ = v___x_3098_;
goto v_reusejp_3100_;
}
else
{
lean_object* v_reuseFailAlloc_3102_; 
v_reuseFailAlloc_3102_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3102_, 0, v_a_3096_);
v___x_3101_ = v_reuseFailAlloc_3102_;
goto v_reusejp_3100_;
}
v_reusejp_3100_:
{
return v___x_3101_;
}
}
}
}
}
}
else
{
lean_object* v_a_3107_; lean_object* v___x_3109_; uint8_t v_isShared_3110_; uint8_t v_isSharedCheck_3114_; 
lean_dec(v_fst_3024_);
lean_dec_ref(v_next_2977_);
lean_dec_ref(v_self_2976_);
lean_del_object(v___x_2974_);
lean_del_object(v___x_2967_);
lean_dec(v_snd_2965_);
lean_dec_ref(v_rootNew_2955_);
v_a_3107_ = lean_ctor_get(v___x_3071_, 0);
v_isSharedCheck_3114_ = !lean_is_exclusive(v___x_3071_);
if (v_isSharedCheck_3114_ == 0)
{
v___x_3109_ = v___x_3071_;
v_isShared_3110_ = v_isSharedCheck_3114_;
goto v_resetjp_3108_;
}
else
{
lean_inc(v_a_3107_);
lean_dec(v___x_3071_);
v___x_3109_ = lean_box(0);
v_isShared_3110_ = v_isSharedCheck_3114_;
goto v_resetjp_3108_;
}
v_resetjp_3108_:
{
lean_object* v___x_3112_; 
if (v_isShared_3110_ == 0)
{
v___x_3112_ = v___x_3109_;
goto v_reusejp_3111_;
}
else
{
lean_object* v_reuseFailAlloc_3113_; 
v_reuseFailAlloc_3113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3113_, 0, v_a_3107_);
v___x_3112_ = v_reuseFailAlloc_3113_;
goto v_reusejp_3111_;
}
v_reusejp_3111_:
{
return v___x_3112_;
}
}
}
}
else
{
lean_object* v_a_3115_; lean_object* v___x_3117_; uint8_t v_isShared_3118_; uint8_t v_isSharedCheck_3122_; 
lean_dec(v_fst_3024_);
lean_dec_ref(v_next_2977_);
lean_dec_ref(v_self_2976_);
lean_del_object(v___x_2974_);
lean_del_object(v___x_2967_);
lean_dec(v_snd_2965_);
lean_dec_ref(v_rootNew_2955_);
v_a_3115_ = lean_ctor_get(v___x_3069_, 0);
v_isSharedCheck_3122_ = !lean_is_exclusive(v___x_3069_);
if (v_isSharedCheck_3122_ == 0)
{
v___x_3117_ = v___x_3069_;
v_isShared_3118_ = v_isSharedCheck_3122_;
goto v_resetjp_3116_;
}
else
{
lean_inc(v_a_3115_);
lean_dec(v___x_3069_);
v___x_3117_ = lean_box(0);
v_isShared_3118_ = v_isSharedCheck_3122_;
goto v_resetjp_3116_;
}
v_resetjp_3116_:
{
lean_object* v___x_3120_; 
if (v_isShared_3118_ == 0)
{
v___x_3120_ = v___x_3117_;
goto v_reusejp_3119_;
}
else
{
lean_object* v_reuseFailAlloc_3121_; 
v_reuseFailAlloc_3121_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3121_, 0, v_a_3115_);
v___x_3120_ = v_reuseFailAlloc_3121_;
goto v_reusejp_3119_;
}
v_reusejp_3119_:
{
return v___x_3120_;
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
lean_dec(v_fst_3024_);
lean_dec(v_ematchDiagSource_2992_);
lean_dec(v_sTerms_2990_);
lean_dec(v_mt_2989_);
lean_dec(v_generation_2988_);
lean_dec(v_idx_2987_);
lean_dec(v_size_2982_);
lean_dec(v_proof_x3f_2980_);
lean_dec(v_target_x3f_2979_);
lean_dec_ref(v_self_2976_);
goto v___jp_2996_;
}
}
else
{
lean_object* v_a_3127_; lean_object* v___x_3129_; uint8_t v_isShared_3130_; uint8_t v_isSharedCheck_3134_; 
lean_dec(v_fst_3024_);
lean_dec(v_ematchDiagSource_2992_);
lean_dec(v_sTerms_2990_);
lean_dec(v_mt_2989_);
lean_dec(v_generation_2988_);
lean_dec(v_idx_2987_);
lean_dec(v_size_2982_);
lean_dec(v_proof_x3f_2980_);
lean_dec(v_target_x3f_2979_);
lean_dec_ref(v_next_2977_);
lean_dec_ref(v_self_2976_);
lean_del_object(v___x_2974_);
lean_del_object(v___x_2967_);
lean_dec(v_snd_2965_);
lean_dec_ref(v_rootNew_2955_);
v_a_3127_ = lean_ctor_get(v___x_3025_, 0);
v_isSharedCheck_3134_ = !lean_is_exclusive(v___x_3025_);
if (v_isSharedCheck_3134_ == 0)
{
v___x_3129_ = v___x_3025_;
v_isShared_3130_ = v_isSharedCheck_3134_;
goto v_resetjp_3128_;
}
else
{
lean_inc(v_a_3127_);
lean_dec(v___x_3025_);
v___x_3129_ = lean_box(0);
v_isShared_3130_ = v_isSharedCheck_3134_;
goto v_resetjp_3128_;
}
v_resetjp_3128_:
{
lean_object* v___x_3132_; 
if (v_isShared_3130_ == 0)
{
v___x_3132_ = v___x_3129_;
goto v_reusejp_3131_;
}
else
{
lean_object* v_reuseFailAlloc_3133_; 
v_reuseFailAlloc_3133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3133_, 0, v_a_3127_);
v___x_3132_ = v_reuseFailAlloc_3133_;
goto v_reusejp_3131_;
}
v_reusejp_3131_:
{
return v___x_3132_;
}
}
}
}
else
{
lean_dec(v_ematchDiagSource_2992_);
lean_dec(v_sTerms_2990_);
lean_dec(v_mt_2989_);
lean_dec(v_generation_2988_);
lean_dec(v_idx_2987_);
lean_dec(v_size_2982_);
lean_dec(v_proof_x3f_2980_);
lean_dec(v_target_x3f_2979_);
lean_dec_ref(v_self_2976_);
goto v___jp_2996_;
}
}
else
{
lean_dec(v_ematchDiagSource_2992_);
lean_dec(v_sTerms_2990_);
lean_dec(v_mt_2989_);
lean_dec(v_generation_2988_);
lean_dec(v_idx_2987_);
lean_dec(v_size_2982_);
lean_dec(v_proof_x3f_2980_);
lean_dec(v_target_x3f_2979_);
lean_dec_ref(v_self_2976_);
goto v___jp_2996_;
}
}
}
}
else
{
lean_object* v_a_3135_; lean_object* v___x_3137_; uint8_t v_isShared_3138_; uint8_t v_isSharedCheck_3142_; 
lean_dec_ref(v___x_3012_);
lean_dec(v_ematchDiagSource_2992_);
lean_dec(v_sTerms_2990_);
lean_dec(v_mt_2989_);
lean_dec(v_generation_2988_);
lean_dec(v_idx_2987_);
lean_dec(v_size_2982_);
lean_dec(v_proof_x3f_2980_);
lean_dec(v_target_x3f_2979_);
lean_dec_ref(v_next_2977_);
lean_dec_ref(v_self_2976_);
lean_del_object(v___x_2974_);
lean_del_object(v___x_2967_);
lean_dec(v_snd_2965_);
lean_dec_ref(v_rootNew_2955_);
v_a_3135_ = lean_ctor_get(v___x_3013_, 0);
v_isSharedCheck_3142_ = !lean_is_exclusive(v___x_3013_);
if (v_isSharedCheck_3142_ == 0)
{
v___x_3137_ = v___x_3013_;
v_isShared_3138_ = v_isSharedCheck_3142_;
goto v_resetjp_3136_;
}
else
{
lean_inc(v_a_3135_);
lean_dec(v___x_3013_);
v___x_3137_ = lean_box(0);
v_isShared_3138_ = v_isSharedCheck_3142_;
goto v_resetjp_3136_;
}
v_resetjp_3136_:
{
lean_object* v___x_3140_; 
if (v_isShared_3138_ == 0)
{
v___x_3140_ = v___x_3137_;
goto v_reusejp_3139_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v_a_3135_);
v___x_3140_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3139_;
}
v_reusejp_3139_:
{
return v___x_3140_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3147_; lean_object* v___x_3149_; uint8_t v_isShared_3150_; uint8_t v_isSharedCheck_3154_; 
lean_del_object(v___x_2967_);
lean_dec(v_snd_2965_);
lean_dec_ref(v_rootNew_2955_);
v_a_3147_ = lean_ctor_get(v___x_2971_, 0);
v_isSharedCheck_3154_ = !lean_is_exclusive(v___x_2971_);
if (v_isSharedCheck_3154_ == 0)
{
v___x_3149_ = v___x_2971_;
v_isShared_3150_ = v_isSharedCheck_3154_;
goto v_resetjp_3148_;
}
else
{
lean_inc(v_a_3147_);
lean_dec(v___x_2971_);
v___x_3149_ = lean_box(0);
v_isShared_3150_ = v_isSharedCheck_3154_;
goto v_resetjp_3148_;
}
v_resetjp_3148_:
{
lean_object* v___x_3152_; 
if (v_isShared_3150_ == 0)
{
v___x_3152_ = v___x_3149_;
goto v_reusejp_3151_;
}
else
{
lean_object* v_reuseFailAlloc_3153_; 
v_reuseFailAlloc_3153_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3153_, 0, v_a_3147_);
v___x_3152_ = v_reuseFailAlloc_3153_;
goto v_reusejp_3151_;
}
v_reusejp_3151_:
{
return v___x_3152_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___boxed(lean_object* v_lhs_3157_, lean_object* v_rootNew_3158_, lean_object* v_a_3159_, lean_object* v_a_3160_, lean_object* v___y_3161_, lean_object* v___y_3162_, lean_object* v___y_3163_, lean_object* v___y_3164_, lean_object* v___y_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_){
_start:
{
uint8_t v_a_25945__boxed_3168_; lean_object* v_res_3169_; 
v_a_25945__boxed_3168_ = lean_unbox(v_a_3159_);
v_res_3169_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_3157_, v_rootNew_3158_, v_a_25945__boxed_3168_, v_a_3160_, v___y_3161_, v___y_3162_, v___y_3163_, v___y_3164_, v___y_3165_, v___y_3166_);
lean_dec(v___y_3166_);
lean_dec_ref(v___y_3165_);
lean_dec(v___y_3164_);
lean_dec_ref(v___y_3163_);
lean_dec_ref(v___y_3162_);
lean_dec(v___y_3161_);
lean_dec_ref(v_lhs_3157_);
return v_res_3169_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(lean_object* v_lhs_3170_, lean_object* v_rootNew_3171_, lean_object* v_a_3172_, lean_object* v_a_3173_, lean_object* v_a_3174_, lean_object* v_a_3175_, lean_object* v_a_3176_, lean_object* v_a_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_){
_start:
{
lean_object* v___x_3183_; 
v___x_3183_ = l_Lean_Meta_Sym_isFalseExpr___redArg(v_rootNew_3171_, v_a_3176_);
if (lean_ptr_tag(v___x_3183_) == 0)
{
lean_object* v_a_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; uint8_t v___x_3187_; lean_object* v___x_3188_; 
v_a_3184_ = lean_ctor_get(v___x_3183_, 0);
lean_inc(v_a_3184_);
lean_dec_ref_known(v___x_3183_, 1);
v___x_3185_ = lean_box(0);
lean_inc_ref(v_lhs_3170_);
v___x_3186_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3186_, 0, v___x_3185_);
lean_ctor_set(v___x_3186_, 1, v_lhs_3170_);
v___x_3187_ = lean_unbox(v_a_3184_);
lean_dec(v_a_3184_);
v___x_3188_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_3170_, v_rootNew_3171_, v___x_3187_, v___x_3186_, v_a_3172_, v_a_3176_, v_a_3178_, v_a_3179_, v_a_3180_, v_a_3181_);
lean_dec_ref(v_lhs_3170_);
if (lean_ptr_tag(v___x_3188_) == 0)
{
lean_object* v_a_3189_; lean_object* v___x_3191_; uint8_t v_isShared_3192_; uint8_t v_isSharedCheck_3202_; 
v_a_3189_ = lean_ctor_get(v___x_3188_, 0);
v_isSharedCheck_3202_ = !lean_is_exclusive(v___x_3188_);
if (v_isSharedCheck_3202_ == 0)
{
v___x_3191_ = v___x_3188_;
v_isShared_3192_ = v_isSharedCheck_3202_;
goto v_resetjp_3190_;
}
else
{
lean_inc(v_a_3189_);
lean_dec(v___x_3188_);
v___x_3191_ = lean_box(0);
v_isShared_3192_ = v_isSharedCheck_3202_;
goto v_resetjp_3190_;
}
v_resetjp_3190_:
{
lean_object* v_fst_3193_; 
v_fst_3193_ = lean_ctor_get(v_a_3189_, 0);
lean_inc(v_fst_3193_);
lean_dec(v_a_3189_);
if (!lean_is_scalar(v_fst_3193_))
{
lean_object* v_val_3198_; lean_object* v___x_3200_; 
v_val_3198_ = lean_ctor_get(v_fst_3193_, 0);
lean_inc(v_val_3198_);
lean_dec_ref_known(v_fst_3193_, 1);
if (v_isShared_3192_ == 0)
{
lean_ctor_set(v___x_3191_, 0, v_val_3198_);
v___x_3200_ = v___x_3191_;
goto v_reusejp_3199_;
}
else
{
lean_object* v_reuseFailAlloc_3201_; 
v_reuseFailAlloc_3201_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3201_, 0, v_val_3198_);
v___x_3200_ = v_reuseFailAlloc_3201_;
goto v_reusejp_3199_;
}
v_reusejp_3199_:
{
return v___x_3200_;
}
}
else
{
lean_object* v___x_3194_; lean_object* v___x_3196_; 
v___x_3194_ = lean_box(0);
if (v_isShared_3192_ == 0)
{
lean_ctor_set(v___x_3191_, 0, v___x_3194_);
v___x_3196_ = v___x_3191_;
goto v_reusejp_3195_;
}
else
{
lean_object* v_reuseFailAlloc_3197_; 
v_reuseFailAlloc_3197_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3197_, 0, v___x_3194_);
v___x_3196_ = v_reuseFailAlloc_3197_;
goto v_reusejp_3195_;
}
v_reusejp_3195_:
{
return v___x_3196_;
}
}
}
}
else
{
lean_object* v_a_3203_; lean_object* v___x_3205_; uint8_t v_isShared_3206_; uint8_t v_isSharedCheck_3210_; 
v_a_3203_ = lean_ctor_get(v___x_3188_, 0);
v_isSharedCheck_3210_ = !lean_is_exclusive(v___x_3188_);
if (v_isSharedCheck_3210_ == 0)
{
v___x_3205_ = v___x_3188_;
v_isShared_3206_ = v_isSharedCheck_3210_;
goto v_resetjp_3204_;
}
else
{
lean_inc(v_a_3203_);
lean_dec(v___x_3188_);
v___x_3205_ = lean_box(0);
v_isShared_3206_ = v_isSharedCheck_3210_;
goto v_resetjp_3204_;
}
v_resetjp_3204_:
{
lean_object* v___x_3208_; 
if (v_isShared_3206_ == 0)
{
v___x_3208_ = v___x_3205_;
goto v_reusejp_3207_;
}
else
{
lean_object* v_reuseFailAlloc_3209_; 
v_reuseFailAlloc_3209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3209_, 0, v_a_3203_);
v___x_3208_ = v_reuseFailAlloc_3209_;
goto v_reusejp_3207_;
}
v_reusejp_3207_:
{
return v___x_3208_;
}
}
}
}
else
{
lean_object* v_a_3211_; lean_object* v___x_3213_; uint8_t v_isShared_3214_; uint8_t v_isSharedCheck_3218_; 
lean_dec_ref(v_rootNew_3171_);
lean_dec_ref(v_lhs_3170_);
v_a_3211_ = lean_ctor_get(v___x_3183_, 0);
v_isSharedCheck_3218_ = !lean_is_exclusive(v___x_3183_);
if (v_isSharedCheck_3218_ == 0)
{
v___x_3213_ = v___x_3183_;
v_isShared_3214_ = v_isSharedCheck_3218_;
goto v_resetjp_3212_;
}
else
{
lean_inc(v_a_3211_);
lean_dec(v___x_3183_);
v___x_3213_ = lean_box(0);
v_isShared_3214_ = v_isSharedCheck_3218_;
goto v_resetjp_3212_;
}
v_resetjp_3212_:
{
lean_object* v___x_3216_; 
if (v_isShared_3214_ == 0)
{
v___x_3216_ = v___x_3213_;
goto v_reusejp_3215_;
}
else
{
lean_object* v_reuseFailAlloc_3217_; 
v_reuseFailAlloc_3217_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3217_, 0, v_a_3211_);
v___x_3216_ = v_reuseFailAlloc_3217_;
goto v_reusejp_3215_;
}
v_reusejp_3215_:
{
return v___x_3216_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots___boxed(lean_object* v_lhs_3219_, lean_object* v_rootNew_3220_, lean_object* v_a_3221_, lean_object* v_a_3222_, lean_object* v_a_3223_, lean_object* v_a_3224_, lean_object* v_a_3225_, lean_object* v_a_3226_, lean_object* v_a_3227_, lean_object* v_a_3228_, lean_object* v_a_3229_, lean_object* v_a_3230_, lean_object* v_a_3231_){
_start:
{
lean_object* v_res_3232_; 
v_res_3232_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(v_lhs_3219_, v_rootNew_3220_, v_a_3221_, v_a_3222_, v_a_3223_, v_a_3224_, v_a_3225_, v_a_3226_, v_a_3227_, v_a_3228_, v_a_3229_, v_a_3230_);
lean_dec(v_a_3230_);
lean_dec_ref(v_a_3229_);
lean_dec(v_a_3228_);
lean_dec_ref(v_a_3227_);
lean_dec(v_a_3226_);
lean_dec_ref(v_a_3225_);
lean_dec(v_a_3224_);
lean_dec_ref(v_a_3223_);
lean_dec(v_a_3222_);
lean_dec(v_a_3221_);
return v_res_3232_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0(lean_object* v___x_3233_, lean_object* v_00_u03b2_3234_, lean_object* v_x_3235_, lean_object* v_x_3236_){
_start:
{
lean_object* v___x_3237_; 
v___x_3237_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v___x_3233_, v_x_3235_, v_x_3236_);
return v___x_3237_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___boxed(lean_object* v___x_3238_, lean_object* v_00_u03b2_3239_, lean_object* v_x_3240_, lean_object* v_x_3241_){
_start:
{
lean_object* v_res_3242_; 
v_res_3242_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0(v___x_3238_, v_00_u03b2_3239_, v_x_3240_, v_x_3241_);
lean_dec_ref(v_x_3240_);
lean_dec_ref(v___x_3238_);
return v_res_3242_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1(lean_object* v___x_3243_, lean_object* v_00_u03b2_3244_, lean_object* v_x_3245_, lean_object* v_x_3246_, lean_object* v_x_3247_){
_start:
{
lean_object* v___x_3248_; 
v___x_3248_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v___x_3243_, v_x_3245_, v_x_3246_, v_x_3247_);
return v___x_3248_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___boxed(lean_object* v___x_3249_, lean_object* v_00_u03b2_3250_, lean_object* v_x_3251_, lean_object* v_x_3252_, lean_object* v_x_3253_){
_start:
{
lean_object* v_res_3254_; 
v_res_3254_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1(v___x_3249_, v_00_u03b2_3250_, v_x_3251_, v_x_3252_, v_x_3253_);
lean_dec_ref(v___x_3249_);
return v_res_3254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2(lean_object* v_lhs_3255_, lean_object* v_rootNew_3256_, uint8_t v_a_3257_, lean_object* v_inst_3258_, lean_object* v_a_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_){
_start:
{
lean_object* v___x_3271_; 
v___x_3271_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_3255_, v_rootNew_3256_, v_a_3257_, v_a_3259_, v___y_3260_, v___y_3264_, v___y_3266_, v___y_3267_, v___y_3268_, v___y_3269_);
return v___x_3271_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___boxed(lean_object* v_lhs_3272_, lean_object* v_rootNew_3273_, lean_object* v_a_3274_, lean_object* v_inst_3275_, lean_object* v_a_3276_, lean_object* v___y_3277_, lean_object* v___y_3278_, lean_object* v___y_3279_, lean_object* v___y_3280_, lean_object* v___y_3281_, lean_object* v___y_3282_, lean_object* v___y_3283_, lean_object* v___y_3284_, lean_object* v___y_3285_, lean_object* v___y_3286_, lean_object* v___y_3287_){
_start:
{
uint8_t v_a_26330__boxed_3288_; lean_object* v_res_3289_; 
v_a_26330__boxed_3288_ = lean_unbox(v_a_3274_);
v_res_3289_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2(v_lhs_3272_, v_rootNew_3273_, v_a_26330__boxed_3288_, v_inst_3275_, v_a_3276_, v___y_3277_, v___y_3278_, v___y_3279_, v___y_3280_, v___y_3281_, v___y_3282_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_);
lean_dec(v___y_3286_);
lean_dec_ref(v___y_3285_);
lean_dec(v___y_3284_);
lean_dec_ref(v___y_3283_);
lean_dec(v___y_3282_);
lean_dec_ref(v___y_3281_);
lean_dec(v___y_3280_);
lean_dec_ref(v___y_3279_);
lean_dec(v___y_3278_);
lean_dec(v___y_3277_);
lean_dec_ref(v_lhs_3272_);
return v_res_3289_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0(lean_object* v___x_3290_, lean_object* v_00_u03b2_3291_, lean_object* v_x_3292_, size_t v_x_3293_, lean_object* v_x_3294_){
_start:
{
lean_object* v___x_3295_; 
lean_inc_ref(v_x_3292_);
v___x_3295_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_3290_, v_x_3292_, v_x_3293_, v_x_3294_);
return v___x_3295_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___boxed(lean_object* v___x_3296_, lean_object* v_00_u03b2_3297_, lean_object* v_x_3298_, lean_object* v_x_3299_, lean_object* v_x_3300_){
_start:
{
size_t v_x_26373__boxed_3301_; lean_object* v_res_3302_; 
v_x_26373__boxed_3301_ = lean_unbox_usize(v_x_3299_);
lean_dec(v_x_3299_);
v_res_3302_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0(v___x_3296_, v_00_u03b2_3297_, v_x_3298_, v_x_26373__boxed_3301_, v_x_3300_);
lean_dec_ref(v_x_3298_);
lean_dec_ref(v___x_3296_);
return v_res_3302_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2(lean_object* v___x_3303_, lean_object* v_00_u03b2_3304_, lean_object* v_x_3305_, size_t v_x_3306_, size_t v_x_3307_, lean_object* v_x_3308_, lean_object* v_x_3309_){
_start:
{
lean_object* v___x_3310_; 
v___x_3310_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_3303_, v_x_3305_, v_x_3306_, v_x_3307_, v_x_3308_, v_x_3309_);
return v___x_3310_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___boxed(lean_object* v___x_3311_, lean_object* v_00_u03b2_3312_, lean_object* v_x_3313_, lean_object* v_x_3314_, lean_object* v_x_3315_, lean_object* v_x_3316_, lean_object* v_x_3317_){
_start:
{
size_t v_x_26387__boxed_3318_; size_t v_x_26388__boxed_3319_; lean_object* v_res_3320_; 
v_x_26387__boxed_3318_ = lean_unbox_usize(v_x_3314_);
lean_dec(v_x_3314_);
v_x_26388__boxed_3319_ = lean_unbox_usize(v_x_3315_);
lean_dec(v_x_3315_);
v_res_3320_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2(v___x_3311_, v_00_u03b2_3312_, v_x_3313_, v_x_26387__boxed_3318_, v_x_26388__boxed_3319_, v_x_3316_, v_x_3317_);
lean_dec_ref(v___x_3311_);
return v_res_3320_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_3321_, lean_object* v___x_3322_, lean_object* v_keys_3323_, lean_object* v_vals_3324_, lean_object* v_heq_3325_, lean_object* v_k_3326_, lean_object* v_miss_3327_, size_t v_i_3328_){
_start:
{
lean_object* v___x_3329_; 
v___x_3329_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_3322_, v_keys_3323_, v_vals_3324_, v_k_3326_, v_miss_3327_, v_i_3328_);
return v___x_3329_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_3330_, lean_object* v___x_3331_, lean_object* v_keys_3332_, lean_object* v_vals_3333_, lean_object* v_heq_3334_, lean_object* v_k_3335_, lean_object* v_miss_3336_, lean_object* v_i_3337_){
_start:
{
size_t v_i_boxed_3338_; lean_object* v_res_3339_; 
v_i_boxed_3338_ = lean_unbox_usize(v_i_3337_);
lean_dec(v_i_3337_);
v_res_3339_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1(v_00_u03b2_3330_, v___x_3331_, v_keys_3332_, v_vals_3333_, v_heq_3334_, v_k_3335_, v_miss_3336_, v_i_boxed_3338_);
lean_dec(v_miss_3336_);
lean_dec_ref(v_vals_3333_);
lean_dec_ref(v_keys_3332_);
lean_dec_ref(v___x_3331_);
return v_res_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4(lean_object* v___x_3340_, lean_object* v_00_u03b2_3341_, lean_object* v_n_3342_, lean_object* v_k_3343_, lean_object* v_v_3344_){
_start:
{
lean_object* v___x_3345_; 
v___x_3345_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_3340_, v_n_3342_, v_k_3343_, v_v_3344_);
return v___x_3345_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___boxed(lean_object* v___x_3346_, lean_object* v_00_u03b2_3347_, lean_object* v_n_3348_, lean_object* v_k_3349_, lean_object* v_v_3350_){
_start:
{
lean_object* v_res_3351_; 
v_res_3351_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4(v___x_3346_, v_00_u03b2_3347_, v_n_3348_, v_k_3349_, v_v_3350_);
lean_dec_ref(v___x_3346_);
return v_res_3351_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5(lean_object* v___x_3352_, lean_object* v_00_u03b2_3353_, size_t v_depth_3354_, lean_object* v_keys_3355_, lean_object* v_vals_3356_, lean_object* v_heq_3357_, lean_object* v_i_3358_, lean_object* v_entries_3359_){
_start:
{
lean_object* v___x_3360_; 
v___x_3360_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_3352_, v_depth_3354_, v_keys_3355_, v_vals_3356_, v_i_3358_, v_entries_3359_);
return v___x_3360_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___boxed(lean_object* v___x_3361_, lean_object* v_00_u03b2_3362_, lean_object* v_depth_3363_, lean_object* v_keys_3364_, lean_object* v_vals_3365_, lean_object* v_heq_3366_, lean_object* v_i_3367_, lean_object* v_entries_3368_){
_start:
{
size_t v_depth_boxed_3369_; lean_object* v_res_3370_; 
v_depth_boxed_3369_ = lean_unbox_usize(v_depth_3363_);
lean_dec(v_depth_3363_);
v_res_3370_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5(v___x_3361_, v_00_u03b2_3362_, v_depth_boxed_3369_, v_keys_3364_, v_vals_3365_, v_heq_3366_, v_i_3367_, v_entries_3368_);
lean_dec_ref(v_vals_3365_);
lean_dec_ref(v_keys_3364_);
lean_dec_ref(v___x_3361_);
return v_res_3370_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6(lean_object* v___x_3371_, lean_object* v_00_u03b2_3372_, lean_object* v_x_3373_, lean_object* v_x_3374_, lean_object* v_x_3375_, lean_object* v_x_3376_){
_start:
{
lean_object* v___x_3377_; 
v___x_3377_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_3371_, v_x_3373_, v_x_3374_, v_x_3375_, v_x_3376_);
return v___x_3377_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v___x_3378_, lean_object* v_00_u03b2_3379_, lean_object* v_x_3380_, lean_object* v_x_3381_, lean_object* v_x_3382_, lean_object* v_x_3383_){
_start:
{
lean_object* v_res_3384_; 
v_res_3384_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6(v___x_3378_, v_00_u03b2_3379_, v_x_3380_, v_x_3381_, v_x_3382_, v_x_3383_);
lean_dec_ref(v___x_3378_);
return v_res_3384_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(lean_object* v_as_x27_3385_, lean_object* v_b_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_){
_start:
{
if (!lean_is_scalar(v_as_x27_3385_))
{
lean_object* v_head_3399_; lean_object* v_tail_3400_; lean_object* v___x_3401_; lean_object* v___x_3402_; 
v_head_3399_ = lean_ctor_get(v_as_x27_3385_, 0);
v_tail_3400_ = lean_ctor_get(v_as_x27_3385_, 1);
v___x_3401_ = lean_box(0);
lean_inc(v_head_3399_);
v___x_3402_ = l_Lean_Meta_Grind_propagateUp(v_head_3399_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_);
if (lean_ptr_tag(v___x_3402_) == 0)
{
lean_dec_ref_known(v___x_3402_, 1);
v_as_x27_3385_ = v_tail_3400_;
v_b_3386_ = v___x_3401_;
goto _start;
}
else
{
return v___x_3402_;
}
}
else
{
lean_object* v___x_3398_; 
v___x_3398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3398_, 0, v_b_3386_);
return v___x_3398_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg___boxed(lean_object* v_as_x27_3404_, lean_object* v_b_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_, lean_object* v___y_3410_, lean_object* v___y_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_){
_start:
{
lean_object* v_res_3417_; 
v_res_3417_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v_as_x27_3404_, v_b_3405_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_, v___y_3410_, v___y_3411_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_);
lean_dec(v___y_3415_);
lean_dec_ref(v___y_3414_);
lean_dec(v___y_3413_);
lean_dec_ref(v___y_3412_);
lean_dec(v___y_3411_);
lean_dec_ref(v___y_3410_);
lean_dec(v___y_3409_);
lean_dec_ref(v___y_3408_);
lean_dec(v___y_3407_);
lean_dec(v___y_3406_);
lean_dec(v_as_x27_3404_);
return v_res_3417_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(lean_object* v_as_x27_3418_, lean_object* v_b_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_){
_start:
{
if (!lean_is_scalar(v_as_x27_3418_))
{
lean_object* v_head_3432_; lean_object* v_tail_3433_; lean_object* v___x_3434_; lean_object* v___x_3435_; 
v_head_3432_ = lean_ctor_get(v_as_x27_3418_, 0);
v_tail_3433_ = lean_ctor_get(v_as_x27_3418_, 1);
v___x_3434_ = lean_box(0);
lean_inc(v_head_3432_);
v___x_3435_ = l_Lean_Meta_Grind_propagateDown(v_head_3432_, v___y_3420_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_, v___y_3429_);
if (lean_ptr_tag(v___x_3435_) == 0)
{
lean_dec_ref_known(v___x_3435_, 1);
v_as_x27_3418_ = v_tail_3433_;
v_b_3419_ = v___x_3434_;
goto _start;
}
else
{
return v___x_3435_;
}
}
else
{
lean_object* v___x_3431_; 
v___x_3431_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3431_, 0, v_b_3419_);
return v___x_3431_;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg___boxed(lean_object* v_as_x27_3437_, lean_object* v_b_3438_, lean_object* v___y_3439_, lean_object* v___y_3440_, lean_object* v___y_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_){
_start:
{
lean_object* v_res_3450_; 
v_res_3450_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v_as_x27_3437_, v_b_3438_, v___y_3439_, v___y_3440_, v___y_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_);
lean_dec(v___y_3448_);
lean_dec_ref(v___y_3447_);
lean_dec(v___y_3446_);
lean_dec_ref(v___y_3445_);
lean_dec(v___y_3444_);
lean_dec_ref(v___y_3443_);
lean_dec(v___y_3442_);
lean_dec_ref(v___y_3441_);
lean_dec(v___y_3440_);
lean_dec(v___y_3439_);
lean_dec(v_as_x27_3437_);
return v_res_3450_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1(void){
_start:
{
lean_object* v_cls_3454_; lean_object* v___x_3455_; lean_object* v___x_3456_; 
v_cls_3454_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_3455_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_3456_ = l_Lean_Name_append(v___x_3455_, v_cls_3454_);
return v___x_3456_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3(void){
_start:
{
lean_object* v___x_3458_; lean_object* v___x_3459_; 
v___x_3458_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__2));
v___x_3459_ = l_Lean_stringToMessageData(v___x_3458_);
return v___x_3459_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5(void){
_start:
{
lean_object* v___x_3461_; lean_object* v___x_3462_; 
v___x_3461_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__4));
v___x_3462_ = l_Lean_stringToMessageData(v___x_3461_);
return v___x_3462_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7(void){
_start:
{
lean_object* v___x_3464_; lean_object* v___x_3465_; 
v___x_3464_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__6));
v___x_3465_ = l_Lean_stringToMessageData(v___x_3464_);
return v___x_3465_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9(void){
_start:
{
lean_object* v___x_3467_; lean_object* v___x_3468_; 
v___x_3467_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__8));
v___x_3468_ = l_Lean_stringToMessageData(v___x_3467_);
return v___x_3468_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(lean_object* v_proof_3469_, uint8_t v_isHEq_3470_, lean_object* v_lhs_3471_, lean_object* v_rhs_3472_, lean_object* v_lhsNode_3473_, lean_object* v_rhsNode_3474_, lean_object* v_lhsRoot_3475_, lean_object* v_rhsRoot_3476_, uint8_t v_flipped_3477_, lean_object* v_a_3478_, lean_object* v_a_3479_, lean_object* v_a_3480_, lean_object* v_a_3481_, lean_object* v_a_3482_, lean_object* v_a_3483_, lean_object* v_a_3484_, lean_object* v_a_3485_, lean_object* v_a_3486_, lean_object* v_a_3487_){
_start:
{
lean_object* v___y_3490_; lean_object* v___y_3491_; lean_object* v___y_3492_; lean_object* v___y_3493_; lean_object* v___y_3494_; lean_object* v___y_3495_; lean_object* v___y_3496_; lean_object* v___y_3497_; lean_object* v___y_3498_; lean_object* v___y_3499_; lean_object* v___y_3500_; lean_object* v___y_3501_; lean_object* v___y_3502_; lean_object* v___y_3503_; lean_object* v___y_3504_; lean_object* v___y_3505_; lean_object* v___y_3542_; lean_object* v___y_3543_; uint8_t v___y_3544_; lean_object* v___y_3545_; lean_object* v___y_3546_; lean_object* v___y_3547_; lean_object* v___y_3548_; lean_object* v___y_3549_; lean_object* v___y_3550_; lean_object* v___y_3551_; lean_object* v___y_3552_; lean_object* v___y_3553_; lean_object* v___y_3554_; lean_object* v___y_3555_; lean_object* v___y_3556_; lean_object* v___y_3557_; lean_object* v___y_3558_; lean_object* v___y_3559_; lean_object* v___y_3560_; lean_object* v___y_3561_; uint8_t v___y_3562_; uint8_t v___y_3563_; lean_object* v___y_3564_; lean_object* v___y_3565_; lean_object* v___y_3566_; lean_object* v___y_3567_; lean_object* v___y_3568_; uint8_t v___y_3569_; lean_object* v___y_3570_; lean_object* v___y_3571_; lean_object* v___y_3572_; lean_object* v___y_3573_; lean_object* v___y_3574_; lean_object* v___y_3575_; lean_object* v___y_3576_; uint8_t v___y_3577_; uint8_t v___y_3578_; lean_object* v___y_3608_; lean_object* v___y_3609_; lean_object* v___y_3610_; lean_object* v___y_3611_; lean_object* v___y_3612_; lean_object* v___y_3613_; lean_object* v___y_3614_; lean_object* v___y_3615_; lean_object* v___y_3616_; lean_object* v___y_3617_; lean_object* v___y_3618_; lean_object* v___y_3619_; lean_object* v___y_3620_; lean_object* v___y_3621_; lean_object* v___y_3622_; lean_object* v___y_3623_; lean_object* v___y_3624_; lean_object* v___y_3625_; lean_object* v___y_3626_; uint8_t v___y_3627_; lean_object* v___y_3628_; lean_object* v___y_3629_; uint8_t v___y_3630_; lean_object* v___y_3660_; lean_object* v___y_3661_; lean_object* v___y_3662_; lean_object* v___y_3663_; lean_object* v___y_3664_; lean_object* v___y_3665_; uint8_t v___y_3666_; lean_object* v___y_3667_; lean_object* v___y_3668_; lean_object* v___y_3669_; uint8_t v___y_3670_; lean_object* v___y_3671_; lean_object* v___y_3672_; lean_object* v___y_3673_; lean_object* v___y_3674_; lean_object* v___y_3675_; lean_object* v___y_3676_; lean_object* v___y_3677_; lean_object* v___y_3678_; lean_object* v___y_3679_; lean_object* v___y_3680_; lean_object* v___y_3681_; lean_object* v_toCold_3735_; lean_object* v_options_3736_; lean_object* v_inheritedTraceOptions_3737_; uint8_t v_hasTrace_3738_; lean_object* v_cls_3739_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; lean_object* v___y_3744_; lean_object* v_fns_u2082_3745_; lean_object* v___y_3746_; lean_object* v___y_3747_; lean_object* v___y_3748_; lean_object* v___y_3749_; lean_object* v___y_3750_; lean_object* v___y_3751_; lean_object* v___y_3752_; lean_object* v___y_3753_; lean_object* v___y_3754_; lean_object* v___y_3755_; lean_object* v___y_3829_; lean_object* v___y_3830_; lean_object* v___y_3831_; lean_object* v_fns_u2081_3832_; lean_object* v___y_3833_; lean_object* v___y_3834_; lean_object* v___y_3835_; lean_object* v___y_3836_; lean_object* v___y_3837_; lean_object* v___y_3838_; lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3859_; lean_object* v___y_3860_; lean_object* v___y_3861_; lean_object* v___y_3862_; lean_object* v___y_3863_; lean_object* v___y_3864_; lean_object* v___y_3865_; lean_object* v___y_3866_; lean_object* v___y_3867_; lean_object* v___y_3868_; 
v_toCold_3735_ = lean_ctor_get(v_a_3486_, 0);
v_options_3736_ = lean_ctor_get(v_toCold_3735_, 2);
v_inheritedTraceOptions_3737_ = lean_ctor_get(v_toCold_3735_, 11);
v_hasTrace_3738_ = lean_ctor_get_uint8(v_options_3736_, sizeof(void*)*1);
v_cls_3739_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
if (v_hasTrace_3738_ == 0)
{
v___y_3859_ = v_a_3478_;
v___y_3860_ = v_a_3479_;
v___y_3861_ = v_a_3480_;
v___y_3862_ = v_a_3481_;
v___y_3863_ = v_a_3482_;
v___y_3864_ = v_a_3483_;
v___y_3865_ = v_a_3484_;
v___y_3866_ = v_a_3485_;
v___y_3867_ = v_a_3486_;
v___y_3868_ = v_a_3487_;
goto v___jp_3858_;
}
else
{
lean_object* v___x_3939_; uint8_t v___x_3940_; 
v___x_3939_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_3940_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3737_, v_options_3736_, v___x_3939_);
if (v___x_3940_ == 0)
{
v___y_3859_ = v_a_3478_;
v___y_3860_ = v_a_3479_;
v___y_3861_ = v_a_3480_;
v___y_3862_ = v_a_3481_;
v___y_3863_ = v_a_3482_;
v___y_3864_ = v_a_3483_;
v___y_3865_ = v_a_3484_;
v___y_3866_ = v_a_3485_;
v___y_3867_ = v_a_3486_;
v___y_3868_ = v_a_3487_;
goto v___jp_3858_;
}
else
{
lean_object* v___x_3941_; 
v___x_3941_ = l_Lean_Meta_Grind_updateLastTag(v_a_3478_, v_a_3479_, v_a_3480_, v_a_3481_, v_a_3482_, v_a_3483_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_);
if (lean_ptr_tag(v___x_3941_) == 0)
{
lean_object* v___x_3942_; 
lean_dec_ref_known(v___x_3941_, 1);
lean_inc_ref(v_lhs_3471_);
v___x_3942_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_3471_, v_a_3478_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_);
if (lean_ptr_tag(v___x_3942_) == 0)
{
lean_object* v_a_3943_; lean_object* v___x_3944_; 
v_a_3943_ = lean_ctor_get(v___x_3942_, 0);
lean_inc(v_a_3943_);
lean_dec_ref_known(v___x_3942_, 1);
lean_inc_ref(v_rhs_3472_);
v___x_3944_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_rhs_3472_, v_a_3478_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_);
if (lean_ptr_tag(v___x_3944_) == 0)
{
lean_object* v_a_3945_; lean_object* v___x_3946_; lean_object* v___x_3947_; lean_object* v___x_3948_; lean_object* v___x_3949_; lean_object* v___x_3950_; lean_object* v___x_3951_; 
v_a_3945_ = lean_ctor_get(v___x_3944_, 0);
lean_inc(v_a_3945_);
lean_dec_ref_known(v___x_3944_, 1);
v___x_3946_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7);
v___x_3947_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3947_, 0, v___x_3946_);
lean_ctor_set(v___x_3947_, 1, v_a_3943_);
v___x_3948_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9);
v___x_3949_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3949_, 0, v___x_3947_);
lean_ctor_set(v___x_3949_, 1, v___x_3948_);
v___x_3950_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3950_, 0, v___x_3949_);
lean_ctor_set(v___x_3950_, 1, v_a_3945_);
v___x_3951_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_3739_, v___x_3950_, v_a_3484_, v_a_3485_, v_a_3486_, v_a_3487_);
if (lean_ptr_tag(v___x_3951_) == 0)
{
lean_dec_ref_known(v___x_3951_, 1);
v___y_3859_ = v_a_3478_;
v___y_3860_ = v_a_3479_;
v___y_3861_ = v_a_3480_;
v___y_3862_ = v_a_3481_;
v___y_3863_ = v_a_3482_;
v___y_3864_ = v_a_3483_;
v___y_3865_ = v_a_3484_;
v___y_3866_ = v_a_3485_;
v___y_3867_ = v_a_3486_;
v___y_3868_ = v_a_3487_;
goto v___jp_3858_;
}
else
{
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhsNode_3473_);
lean_dec_ref(v_rhs_3472_);
lean_dec_ref(v_lhs_3471_);
lean_dec_ref(v_proof_3469_);
return v___x_3951_;
}
}
else
{
lean_object* v_a_3952_; lean_object* v___x_3954_; uint8_t v_isShared_3955_; uint8_t v_isSharedCheck_3959_; 
lean_dec(v_a_3943_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhsNode_3473_);
lean_dec_ref(v_rhs_3472_);
lean_dec_ref(v_lhs_3471_);
lean_dec_ref(v_proof_3469_);
v_a_3952_ = lean_ctor_get(v___x_3944_, 0);
v_isSharedCheck_3959_ = !lean_is_exclusive(v___x_3944_);
if (v_isSharedCheck_3959_ == 0)
{
v___x_3954_ = v___x_3944_;
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
else
{
lean_inc(v_a_3952_);
lean_dec(v___x_3944_);
v___x_3954_ = lean_box(0);
v_isShared_3955_ = v_isSharedCheck_3959_;
goto v_resetjp_3953_;
}
v_resetjp_3953_:
{
lean_object* v___x_3957_; 
if (v_isShared_3955_ == 0)
{
v___x_3957_ = v___x_3954_;
goto v_reusejp_3956_;
}
else
{
lean_object* v_reuseFailAlloc_3958_; 
v_reuseFailAlloc_3958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3958_, 0, v_a_3952_);
v___x_3957_ = v_reuseFailAlloc_3958_;
goto v_reusejp_3956_;
}
v_reusejp_3956_:
{
return v___x_3957_;
}
}
}
}
else
{
lean_object* v_a_3960_; lean_object* v___x_3962_; uint8_t v_isShared_3963_; uint8_t v_isSharedCheck_3967_; 
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhsNode_3473_);
lean_dec_ref(v_rhs_3472_);
lean_dec_ref(v_lhs_3471_);
lean_dec_ref(v_proof_3469_);
v_a_3960_ = lean_ctor_get(v___x_3942_, 0);
v_isSharedCheck_3967_ = !lean_is_exclusive(v___x_3942_);
if (v_isSharedCheck_3967_ == 0)
{
v___x_3962_ = v___x_3942_;
v_isShared_3963_ = v_isSharedCheck_3967_;
goto v_resetjp_3961_;
}
else
{
lean_inc(v_a_3960_);
lean_dec(v___x_3942_);
v___x_3962_ = lean_box(0);
v_isShared_3963_ = v_isSharedCheck_3967_;
goto v_resetjp_3961_;
}
v_resetjp_3961_:
{
lean_object* v___x_3965_; 
if (v_isShared_3963_ == 0)
{
v___x_3965_ = v___x_3962_;
goto v_reusejp_3964_;
}
else
{
lean_object* v_reuseFailAlloc_3966_; 
v_reuseFailAlloc_3966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3966_, 0, v_a_3960_);
v___x_3965_ = v_reuseFailAlloc_3966_;
goto v_reusejp_3964_;
}
v_reusejp_3964_:
{
return v___x_3965_;
}
}
}
}
else
{
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhsNode_3473_);
lean_dec_ref(v_rhs_3472_);
lean_dec_ref(v_lhs_3471_);
lean_dec_ref(v_proof_3469_);
return v___x_3941_;
}
}
}
v___jp_3489_:
{
lean_object* v___x_3506_; 
v___x_3506_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_3496_);
if (lean_ptr_tag(v___x_3506_) == 0)
{
lean_object* v_a_3507_; lean_object* v___x_3509_; uint8_t v_isShared_3510_; uint8_t v_isSharedCheck_3532_; 
v_a_3507_ = lean_ctor_get(v___x_3506_, 0);
v_isSharedCheck_3532_ = !lean_is_exclusive(v___x_3506_);
if (v_isSharedCheck_3532_ == 0)
{
v___x_3509_ = v___x_3506_;
v_isShared_3510_ = v_isSharedCheck_3532_;
goto v_resetjp_3508_;
}
else
{
lean_inc(v_a_3507_);
lean_dec(v___x_3506_);
v___x_3509_ = lean_box(0);
v_isShared_3510_ = v_isSharedCheck_3532_;
goto v_resetjp_3508_;
}
v_resetjp_3508_:
{
uint8_t v___x_3511_; 
v___x_3511_ = lean_unbox(v_a_3507_);
lean_dec(v_a_3507_);
if (v___x_3511_ == 0)
{
lean_object* v___x_3512_; lean_object* v___x_3513_; lean_object* v___x_3514_; 
lean_del_object(v___x_3509_);
v___x_3512_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_3495_);
lean_dec_ref(v___y_3495_);
v___x_3513_ = lean_box(0);
v___x_3514_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v___x_3512_, v___x_3513_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_);
lean_dec(v___x_3512_);
if (lean_ptr_tag(v___x_3514_) == 0)
{
lean_object* v___x_3515_; 
lean_dec_ref_known(v___x_3514_, 1);
v___x_3515_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v___y_3492_, v___x_3513_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_);
if (lean_ptr_tag(v___x_3515_) == 0)
{
lean_object* v___x_3516_; 
lean_dec_ref_known(v___x_3515_, 1);
v___x_3516_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(v___y_3493_, v___y_3491_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_);
lean_dec_ref(v___y_3491_);
lean_dec_ref(v___y_3493_);
if (lean_ptr_tag(v___x_3516_) == 0)
{
lean_object* v___x_3517_; 
lean_dec_ref_known(v___x_3516_, 1);
v___x_3517_ = l_Lean_Meta_Grind_PendingSolverPropagations_propagate(v___y_3494_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_);
if (lean_ptr_tag(v___x_3517_) == 0)
{
lean_object* v___x_3519_; uint8_t v_isShared_3520_; uint8_t v_isSharedCheck_3526_; 
v_isSharedCheck_3526_ = !lean_is_exclusive(v___x_3517_);
if (v_isSharedCheck_3526_ == 0)
{
lean_object* v_unused_3527_; 
v_unused_3527_ = lean_ctor_get(v___x_3517_, 0);
lean_dec(v_unused_3527_);
v___x_3519_ = v___x_3517_;
v_isShared_3520_ = v_isSharedCheck_3526_;
goto v_resetjp_3518_;
}
else
{
lean_dec(v___x_3517_);
v___x_3519_ = lean_box(0);
v_isShared_3520_ = v_isSharedCheck_3526_;
goto v_resetjp_3518_;
}
v_resetjp_3518_:
{
uint8_t v___x_3521_; 
v___x_3521_ = l_Lean_Expr_isTrue(v___y_3490_);
lean_dec_ref(v___y_3490_);
if (v___x_3521_ == 0)
{
lean_object* v___x_3523_; 
lean_dec(v___y_3492_);
if (v_isShared_3520_ == 0)
{
lean_ctor_set(v___x_3519_, 0, v___x_3513_);
v___x_3523_ = v___x_3519_;
goto v_reusejp_3522_;
}
else
{
lean_object* v_reuseFailAlloc_3524_; 
v_reuseFailAlloc_3524_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3524_, 0, v___x_3513_);
v___x_3523_ = v_reuseFailAlloc_3524_;
goto v_reusejp_3522_;
}
v_reusejp_3522_:
{
return v___x_3523_;
}
}
else
{
lean_object* v___x_3525_; 
lean_del_object(v___x_3519_);
v___x_3525_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(v___y_3492_, v___y_3496_, v___y_3497_, v___y_3498_, v___y_3499_, v___y_3500_, v___y_3501_, v___y_3502_, v___y_3503_, v___y_3504_, v___y_3505_);
lean_dec(v___y_3492_);
return v___x_3525_;
}
}
}
else
{
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3490_);
return v___x_3517_;
}
}
else
{
lean_dec(v___y_3494_);
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3490_);
return v___x_3516_;
}
}
else
{
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec_ref(v___y_3490_);
return v___x_3515_;
}
}
else
{
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec_ref(v___y_3490_);
return v___x_3514_;
}
}
else
{
lean_object* v___x_3528_; lean_object* v___x_3530_; 
lean_dec_ref(v___y_3495_);
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec_ref(v___y_3490_);
v___x_3528_ = lean_box(0);
if (v_isShared_3510_ == 0)
{
lean_ctor_set(v___x_3509_, 0, v___x_3528_);
v___x_3530_ = v___x_3509_;
goto v_reusejp_3529_;
}
else
{
lean_object* v_reuseFailAlloc_3531_; 
v_reuseFailAlloc_3531_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3531_, 0, v___x_3528_);
v___x_3530_ = v_reuseFailAlloc_3531_;
goto v_reusejp_3529_;
}
v_reusejp_3529_:
{
return v___x_3530_;
}
}
}
}
else
{
lean_object* v_a_3533_; lean_object* v___x_3535_; uint8_t v_isShared_3536_; uint8_t v_isSharedCheck_3540_; 
lean_dec_ref(v___y_3495_);
lean_dec(v___y_3494_);
lean_dec_ref(v___y_3493_);
lean_dec(v___y_3492_);
lean_dec_ref(v___y_3491_);
lean_dec_ref(v___y_3490_);
v_a_3533_ = lean_ctor_get(v___x_3506_, 0);
v_isSharedCheck_3540_ = !lean_is_exclusive(v___x_3506_);
if (v_isSharedCheck_3540_ == 0)
{
v___x_3535_ = v___x_3506_;
v_isShared_3536_ = v_isSharedCheck_3540_;
goto v_resetjp_3534_;
}
else
{
lean_inc(v_a_3533_);
lean_dec(v___x_3506_);
v___x_3535_ = lean_box(0);
v_isShared_3536_ = v_isSharedCheck_3540_;
goto v_resetjp_3534_;
}
v_resetjp_3534_:
{
lean_object* v___x_3538_; 
if (v_isShared_3536_ == 0)
{
v___x_3538_ = v___x_3535_;
goto v_reusejp_3537_;
}
else
{
lean_object* v_reuseFailAlloc_3539_; 
v_reuseFailAlloc_3539_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3539_, 0, v_a_3533_);
v___x_3538_ = v_reuseFailAlloc_3539_;
goto v_reusejp_3537_;
}
v_reusejp_3537_:
{
return v___x_3538_;
}
}
}
}
v___jp_3541_:
{
lean_object* v___x_3579_; lean_object* v___x_3580_; 
lean_inc_ref(v___y_3561_);
v___x_3579_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v___x_3579_, 0, v___y_3561_);
lean_ctor_set(v___x_3579_, 1, v___y_3551_);
lean_ctor_set(v___x_3579_, 2, v___y_3576_);
lean_ctor_set(v___x_3579_, 3, v___y_3550_);
lean_ctor_set(v___x_3579_, 4, v___y_3555_);
lean_ctor_set(v___x_3579_, 5, v___y_3557_);
lean_ctor_set(v___x_3579_, 6, v___y_3547_);
lean_ctor_set(v___x_3579_, 7, v___y_3554_);
lean_ctor_set(v___x_3579_, 8, v___y_3572_);
lean_ctor_set(v___x_3579_, 9, v___y_3571_);
lean_ctor_set(v___x_3579_, 10, v___y_3575_);
lean_ctor_set(v___x_3579_, 11, v___y_3548_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*12, v___y_3544_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*12 + 1, v___y_3569_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*12 + 2, v___y_3563_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*12 + 3, v___y_3578_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*12 + 4, v___y_3562_);
lean_ctor_set_uint8(v___x_3579_, sizeof(void*)*12 + 5, v___y_3577_);
lean_inc_ref(v___y_3552_);
v___x_3580_ = l_Lean_Meta_Grind_setENode___redArg(v___y_3552_, v___x_3579_, v___y_3549_);
if (lean_ptr_tag(v___x_3580_) == 0)
{
lean_object* v___x_3581_; 
lean_dec_ref_known(v___x_3580_, 1);
lean_inc_ref(v___y_3558_);
v___x_3581_ = l_Lean_Meta_Grind_propagateBeta(v___y_3558_, v___y_3565_, v___y_3549_, v___y_3553_, v___y_3559_, v___y_3567_, v___y_3574_, v___y_3570_, v___y_3564_, v___y_3566_, v___y_3542_, v___y_3568_);
if (lean_ptr_tag(v___x_3581_) == 0)
{
lean_object* v___x_3582_; 
lean_dec_ref_known(v___x_3581_, 1);
lean_inc_ref(v___y_3543_);
v___x_3582_ = l_Lean_Meta_Grind_propagateBeta(v___y_3543_, v___y_3573_, v___y_3549_, v___y_3553_, v___y_3559_, v___y_3567_, v___y_3574_, v___y_3570_, v___y_3564_, v___y_3566_, v___y_3542_, v___y_3568_);
if (lean_ptr_tag(v___x_3582_) == 0)
{
lean_object* v___x_3583_; 
lean_dec_ref_known(v___x_3582_, 1);
v___x_3583_ = l_Lean_Meta_Grind_Solvers_mergeTerms___redArg(v___y_3545_, v_lhsRoot_3475_, v___y_3562_, v___y_3549_, v___y_3564_, v___y_3566_, v___y_3542_, v___y_3568_);
if (lean_ptr_tag(v___x_3583_) == 0)
{
lean_object* v_a_3584_; lean_object* v___x_3585_; 
v_a_3584_ = lean_ctor_get(v___x_3583_, 0);
lean_inc(v_a_3584_);
lean_dec_ref_known(v___x_3583_, 1);
v___x_3585_ = l_Lean_Meta_Grind_resetParentsOf___redArg(v___y_3546_, v___y_3549_);
lean_dec_ref(v___y_3546_);
if (lean_ptr_tag(v___x_3585_) == 0)
{
lean_object* v___x_3586_; 
lean_dec_ref_known(v___x_3585_, 1);
lean_inc_ref(v___y_3552_);
v___x_3586_ = l_Lean_Meta_Grind_copyParentsTo(v___y_3560_, v___y_3552_, v___y_3549_, v___y_3553_, v___y_3559_, v___y_3567_, v___y_3574_, v___y_3570_, v___y_3564_, v___y_3566_, v___y_3542_, v___y_3568_);
if (lean_ptr_tag(v___x_3586_) == 0)
{
lean_object* v___x_3587_; 
lean_dec_ref_known(v___x_3586_, 1);
v___x_3587_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_3549_);
if (lean_ptr_tag(v___x_3587_) == 0)
{
lean_object* v_a_3588_; uint8_t v___x_3589_; 
v_a_3588_ = lean_ctor_get(v___x_3587_, 0);
lean_inc(v_a_3588_);
lean_dec_ref_known(v___x_3587_, 1);
v___x_3589_ = lean_unbox(v_a_3588_);
lean_dec(v_a_3588_);
if (v___x_3589_ == 0)
{
lean_object* v___x_3590_; 
v___x_3590_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v___y_3561_, v___y_3549_, v___y_3553_, v___y_3559_, v___y_3567_, v___y_3574_, v___y_3570_, v___y_3564_, v___y_3566_, v___y_3542_, v___y_3568_);
lean_dec_ref(v___y_3561_);
if (lean_ptr_tag(v___x_3590_) == 0)
{
lean_dec_ref_known(v___x_3590_, 1);
v___y_3490_ = v___y_3552_;
v___y_3491_ = v___y_3543_;
v___y_3492_ = v___y_3556_;
v___y_3493_ = v___y_3558_;
v___y_3494_ = v_a_3584_;
v___y_3495_ = v___y_3560_;
v___y_3496_ = v___y_3549_;
v___y_3497_ = v___y_3553_;
v___y_3498_ = v___y_3559_;
v___y_3499_ = v___y_3567_;
v___y_3500_ = v___y_3574_;
v___y_3501_ = v___y_3570_;
v___y_3502_ = v___y_3564_;
v___y_3503_ = v___y_3566_;
v___y_3504_ = v___y_3542_;
v___y_3505_ = v___y_3568_;
goto v___jp_3489_;
}
else
{
lean_dec(v_a_3584_);
lean_dec_ref(v___y_3560_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v___y_3543_);
return v___x_3590_;
}
}
else
{
lean_dec_ref(v___y_3561_);
v___y_3490_ = v___y_3552_;
v___y_3491_ = v___y_3543_;
v___y_3492_ = v___y_3556_;
v___y_3493_ = v___y_3558_;
v___y_3494_ = v_a_3584_;
v___y_3495_ = v___y_3560_;
v___y_3496_ = v___y_3549_;
v___y_3497_ = v___y_3553_;
v___y_3498_ = v___y_3559_;
v___y_3499_ = v___y_3567_;
v___y_3500_ = v___y_3574_;
v___y_3501_ = v___y_3570_;
v___y_3502_ = v___y_3564_;
v___y_3503_ = v___y_3566_;
v___y_3504_ = v___y_3542_;
v___y_3505_ = v___y_3568_;
goto v___jp_3489_;
}
}
else
{
lean_object* v_a_3591_; lean_object* v___x_3593_; uint8_t v_isShared_3594_; uint8_t v_isSharedCheck_3598_; 
lean_dec(v_a_3584_);
lean_dec_ref(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v___y_3543_);
v_a_3591_ = lean_ctor_get(v___x_3587_, 0);
v_isSharedCheck_3598_ = !lean_is_exclusive(v___x_3587_);
if (v_isSharedCheck_3598_ == 0)
{
v___x_3593_ = v___x_3587_;
v_isShared_3594_ = v_isSharedCheck_3598_;
goto v_resetjp_3592_;
}
else
{
lean_inc(v_a_3591_);
lean_dec(v___x_3587_);
v___x_3593_ = lean_box(0);
v_isShared_3594_ = v_isSharedCheck_3598_;
goto v_resetjp_3592_;
}
v_resetjp_3592_:
{
lean_object* v___x_3596_; 
if (v_isShared_3594_ == 0)
{
v___x_3596_ = v___x_3593_;
goto v_reusejp_3595_;
}
else
{
lean_object* v_reuseFailAlloc_3597_; 
v_reuseFailAlloc_3597_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3597_, 0, v_a_3591_);
v___x_3596_ = v_reuseFailAlloc_3597_;
goto v_reusejp_3595_;
}
v_reusejp_3595_:
{
return v___x_3596_;
}
}
}
}
else
{
lean_dec(v_a_3584_);
lean_dec_ref(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v___y_3543_);
return v___x_3586_;
}
}
else
{
lean_dec(v_a_3584_);
lean_dec_ref(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v___y_3543_);
return v___x_3585_;
}
}
else
{
lean_object* v_a_3599_; lean_object* v___x_3601_; uint8_t v_isShared_3602_; uint8_t v_isSharedCheck_3606_; 
lean_dec_ref(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v___y_3546_);
lean_dec_ref(v___y_3543_);
v_a_3599_ = lean_ctor_get(v___x_3583_, 0);
v_isSharedCheck_3606_ = !lean_is_exclusive(v___x_3583_);
if (v_isSharedCheck_3606_ == 0)
{
v___x_3601_ = v___x_3583_;
v_isShared_3602_ = v_isSharedCheck_3606_;
goto v_resetjp_3600_;
}
else
{
lean_inc(v_a_3599_);
lean_dec(v___x_3583_);
v___x_3601_ = lean_box(0);
v_isShared_3602_ = v_isSharedCheck_3606_;
goto v_resetjp_3600_;
}
v_resetjp_3600_:
{
lean_object* v___x_3604_; 
if (v_isShared_3602_ == 0)
{
v___x_3604_ = v___x_3601_;
goto v_reusejp_3603_;
}
else
{
lean_object* v_reuseFailAlloc_3605_; 
v_reuseFailAlloc_3605_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3605_, 0, v_a_3599_);
v___x_3604_ = v_reuseFailAlloc_3605_;
goto v_reusejp_3603_;
}
v_reusejp_3603_:
{
return v___x_3604_;
}
}
}
}
else
{
lean_dec_ref(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v___y_3546_);
lean_dec_ref(v___y_3545_);
lean_dec_ref(v___y_3543_);
lean_dec_ref(v_lhsRoot_3475_);
return v___x_3582_;
}
}
else
{
lean_dec_ref(v___y_3573_);
lean_dec_ref(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v___y_3546_);
lean_dec_ref(v___y_3545_);
lean_dec_ref(v___y_3543_);
lean_dec_ref(v_lhsRoot_3475_);
return v___x_3581_;
}
}
else
{
lean_dec_ref(v___y_3573_);
lean_dec_ref(v___y_3565_);
lean_dec_ref(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec_ref(v___y_3558_);
lean_dec(v___y_3556_);
lean_dec_ref(v___y_3552_);
lean_dec_ref(v___y_3546_);
lean_dec_ref(v___y_3545_);
lean_dec_ref(v___y_3543_);
lean_dec_ref(v_lhsRoot_3475_);
return v___x_3580_;
}
}
v___jp_3607_:
{
lean_object* v___x_3631_; lean_object* v___x_3632_; 
v___x_3631_ = lean_st_ref_get(v___y_3616_);
v___x_3632_ = l_Lean_Meta_Grind_Goal_getENode(v___x_3631_, v___y_3629_, v___y_3611_, v___y_3612_, v___y_3608_, v___y_3617_);
lean_dec(v___x_3631_);
if (lean_ptr_tag(v___x_3632_) == 0)
{
lean_object* v_a_3633_; lean_object* v_self_3634_; lean_object* v_root_3635_; lean_object* v_congr_3636_; lean_object* v_target_x3f_3637_; lean_object* v_proof_x3f_3638_; uint8_t v_flipped_3639_; lean_object* v_size_3640_; uint8_t v_interpreted_3641_; uint8_t v_ctor_3642_; uint8_t v_hasLambdas_3643_; lean_object* v_idx_3644_; lean_object* v_generation_3645_; lean_object* v_mt_3646_; lean_object* v_sTerms_3647_; uint8_t v_funCC_3648_; lean_object* v_ematchDiagSource_3649_; lean_object* v___x_3650_; 
v_a_3633_ = lean_ctor_get(v___x_3632_, 0);
lean_inc(v_a_3633_);
lean_dec_ref_known(v___x_3632_, 1);
v_self_3634_ = lean_ctor_get(v_a_3633_, 0);
lean_inc_ref(v_self_3634_);
v_root_3635_ = lean_ctor_get(v_a_3633_, 2);
lean_inc_ref(v_root_3635_);
v_congr_3636_ = lean_ctor_get(v_a_3633_, 3);
lean_inc_ref(v_congr_3636_);
v_target_x3f_3637_ = lean_ctor_get(v_a_3633_, 4);
lean_inc(v_target_x3f_3637_);
v_proof_x3f_3638_ = lean_ctor_get(v_a_3633_, 5);
lean_inc(v_proof_x3f_3638_);
v_flipped_3639_ = lean_ctor_get_uint8(v_a_3633_, sizeof(void*)*12);
v_size_3640_ = lean_ctor_get(v_a_3633_, 6);
v_interpreted_3641_ = lean_ctor_get_uint8(v_a_3633_, sizeof(void*)*12 + 1);
v_ctor_3642_ = lean_ctor_get_uint8(v_a_3633_, sizeof(void*)*12 + 2);
v_hasLambdas_3643_ = lean_ctor_get_uint8(v_a_3633_, sizeof(void*)*12 + 3);
v_idx_3644_ = lean_ctor_get(v_a_3633_, 7);
lean_inc(v_idx_3644_);
v_generation_3645_ = lean_ctor_get(v_a_3633_, 8);
lean_inc(v_generation_3645_);
v_mt_3646_ = lean_ctor_get(v_a_3633_, 9);
lean_inc(v_mt_3646_);
v_sTerms_3647_ = lean_ctor_get(v_a_3633_, 10);
lean_inc(v_sTerms_3647_);
v_funCC_3648_ = lean_ctor_get_uint8(v_a_3633_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3649_ = lean_ctor_get(v_a_3633_, 11);
lean_inc(v_ematchDiagSource_3649_);
v___x_3650_ = lean_nat_add(v_size_3640_, v___y_3613_);
lean_dec(v___y_3613_);
if (v_hasLambdas_3643_ == 0)
{
v___y_3542_ = v___y_3608_;
v___y_3543_ = v___y_3609_;
v___y_3544_ = v_flipped_3639_;
v___y_3545_ = v_a_3633_;
v___y_3546_ = v___y_3614_;
v___y_3547_ = v___x_3650_;
v___y_3548_ = v_ematchDiagSource_3649_;
v___y_3549_ = v___y_3616_;
v___y_3550_ = v_congr_3636_;
v___y_3551_ = v___y_3618_;
v___y_3552_ = v___y_3619_;
v___y_3553_ = v___y_3620_;
v___y_3554_ = v_idx_3644_;
v___y_3555_ = v_target_x3f_3637_;
v___y_3556_ = v___y_3623_;
v___y_3557_ = v_proof_x3f_3638_;
v___y_3558_ = v___y_3625_;
v___y_3559_ = v___y_3626_;
v___y_3560_ = v___y_3628_;
v___y_3561_ = v_self_3634_;
v___y_3562_ = v___y_3630_;
v___y_3563_ = v_ctor_3642_;
v___y_3564_ = v___y_3611_;
v___y_3565_ = v___y_3610_;
v___y_3566_ = v___y_3612_;
v___y_3567_ = v___y_3615_;
v___y_3568_ = v___y_3617_;
v___y_3569_ = v_interpreted_3641_;
v___y_3570_ = v___y_3621_;
v___y_3571_ = v_mt_3646_;
v___y_3572_ = v_generation_3645_;
v___y_3573_ = v___y_3622_;
v___y_3574_ = v___y_3624_;
v___y_3575_ = v_sTerms_3647_;
v___y_3576_ = v_root_3635_;
v___y_3577_ = v_funCC_3648_;
v___y_3578_ = v___y_3627_;
goto v___jp_3541_;
}
else
{
v___y_3542_ = v___y_3608_;
v___y_3543_ = v___y_3609_;
v___y_3544_ = v_flipped_3639_;
v___y_3545_ = v_a_3633_;
v___y_3546_ = v___y_3614_;
v___y_3547_ = v___x_3650_;
v___y_3548_ = v_ematchDiagSource_3649_;
v___y_3549_ = v___y_3616_;
v___y_3550_ = v_congr_3636_;
v___y_3551_ = v___y_3618_;
v___y_3552_ = v___y_3619_;
v___y_3553_ = v___y_3620_;
v___y_3554_ = v_idx_3644_;
v___y_3555_ = v_target_x3f_3637_;
v___y_3556_ = v___y_3623_;
v___y_3557_ = v_proof_x3f_3638_;
v___y_3558_ = v___y_3625_;
v___y_3559_ = v___y_3626_;
v___y_3560_ = v___y_3628_;
v___y_3561_ = v_self_3634_;
v___y_3562_ = v___y_3630_;
v___y_3563_ = v_ctor_3642_;
v___y_3564_ = v___y_3611_;
v___y_3565_ = v___y_3610_;
v___y_3566_ = v___y_3612_;
v___y_3567_ = v___y_3615_;
v___y_3568_ = v___y_3617_;
v___y_3569_ = v_interpreted_3641_;
v___y_3570_ = v___y_3621_;
v___y_3571_ = v_mt_3646_;
v___y_3572_ = v_generation_3645_;
v___y_3573_ = v___y_3622_;
v___y_3574_ = v___y_3624_;
v___y_3575_ = v_sTerms_3647_;
v___y_3576_ = v_root_3635_;
v___y_3577_ = v_funCC_3648_;
v___y_3578_ = v_hasLambdas_3643_;
goto v___jp_3541_;
}
}
else
{
lean_object* v_a_3651_; lean_object* v___x_3653_; uint8_t v_isShared_3654_; uint8_t v_isSharedCheck_3658_; 
lean_dec_ref(v___y_3628_);
lean_dec_ref(v___y_3625_);
lean_dec(v___y_3623_);
lean_dec_ref(v___y_3622_);
lean_dec_ref(v___y_3619_);
lean_dec_ref(v___y_3618_);
lean_dec_ref(v___y_3614_);
lean_dec(v___y_3613_);
lean_dec_ref(v___y_3610_);
lean_dec_ref(v___y_3609_);
lean_dec_ref(v_lhsRoot_3475_);
v_a_3651_ = lean_ctor_get(v___x_3632_, 0);
v_isSharedCheck_3658_ = !lean_is_exclusive(v___x_3632_);
if (v_isSharedCheck_3658_ == 0)
{
v___x_3653_ = v___x_3632_;
v_isShared_3654_ = v_isSharedCheck_3658_;
goto v_resetjp_3652_;
}
else
{
lean_inc(v_a_3651_);
lean_dec(v___x_3632_);
v___x_3653_ = lean_box(0);
v_isShared_3654_ = v_isSharedCheck_3658_;
goto v_resetjp_3652_;
}
v_resetjp_3652_:
{
lean_object* v___x_3656_; 
if (v_isShared_3654_ == 0)
{
v___x_3656_ = v___x_3653_;
goto v_reusejp_3655_;
}
else
{
lean_object* v_reuseFailAlloc_3657_; 
v_reuseFailAlloc_3657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3657_, 0, v_a_3651_);
v___x_3656_ = v_reuseFailAlloc_3657_;
goto v_reusejp_3655_;
}
v_reusejp_3655_:
{
return v___x_3656_;
}
}
}
}
v___jp_3659_:
{
lean_object* v___x_3682_; 
v___x_3682_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, v___y_3678_, v___y_3679_, v___y_3680_, v___y_3681_);
if (lean_ptr_tag(v___x_3682_) == 0)
{
uint8_t v___x_3683_; lean_object* v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; lean_object* v___x_3687_; 
lean_dec_ref_known(v___x_3682_, 1);
v___x_3683_ = 0;
v___x_3684_ = lean_st_ref_get(v___y_3672_);
v___x_3685_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_3684_, v_lhs_3471_, v___x_3683_);
v___x_3686_ = lean_st_ref_get(v___y_3672_);
lean_inc_ref(v___y_3668_);
v___x_3687_ = l_Lean_Meta_Grind_Goal_getENode(v___x_3686_, v___y_3668_, v___y_3678_, v___y_3679_, v___y_3680_, v___y_3681_);
lean_dec(v___x_3686_);
if (lean_ptr_tag(v___x_3687_) == 0)
{
lean_object* v_a_3688_; lean_object* v_self_3689_; lean_object* v_root_3690_; lean_object* v_congr_3691_; lean_object* v_target_x3f_3692_; lean_object* v_proof_x3f_3693_; uint8_t v_flipped_3694_; lean_object* v_size_3695_; uint8_t v_interpreted_3696_; uint8_t v_ctor_3697_; uint8_t v_hasLambdas_3698_; uint8_t v_heqProofs_3699_; lean_object* v_idx_3700_; lean_object* v_generation_3701_; lean_object* v_mt_3702_; lean_object* v_sTerms_3703_; uint8_t v_funCC_3704_; lean_object* v_ematchDiagSource_3705_; lean_object* v_self_3706_; lean_object* v_next_3707_; uint8_t v_heqProofs_3708_; lean_object* v___x_3710_; uint8_t v_isShared_3711_; uint8_t v_isSharedCheck_3716_; 
v_a_3688_ = lean_ctor_get(v___x_3687_, 0);
lean_inc(v_a_3688_);
lean_dec_ref_known(v___x_3687_, 1);
v_self_3689_ = lean_ctor_get(v_a_3688_, 0);
lean_inc_ref(v_self_3689_);
v_root_3690_ = lean_ctor_get(v_a_3688_, 2);
lean_inc_ref(v_root_3690_);
v_congr_3691_ = lean_ctor_get(v_a_3688_, 3);
lean_inc_ref(v_congr_3691_);
v_target_x3f_3692_ = lean_ctor_get(v_a_3688_, 4);
lean_inc(v_target_x3f_3692_);
v_proof_x3f_3693_ = lean_ctor_get(v_a_3688_, 5);
lean_inc(v_proof_x3f_3693_);
v_flipped_3694_ = lean_ctor_get_uint8(v_a_3688_, sizeof(void*)*12);
v_size_3695_ = lean_ctor_get(v_a_3688_, 6);
lean_inc(v_size_3695_);
v_interpreted_3696_ = lean_ctor_get_uint8(v_a_3688_, sizeof(void*)*12 + 1);
v_ctor_3697_ = lean_ctor_get_uint8(v_a_3688_, sizeof(void*)*12 + 2);
v_hasLambdas_3698_ = lean_ctor_get_uint8(v_a_3688_, sizeof(void*)*12 + 3);
v_heqProofs_3699_ = lean_ctor_get_uint8(v_a_3688_, sizeof(void*)*12 + 4);
v_idx_3700_ = lean_ctor_get(v_a_3688_, 7);
lean_inc(v_idx_3700_);
v_generation_3701_ = lean_ctor_get(v_a_3688_, 8);
lean_inc(v_generation_3701_);
v_mt_3702_ = lean_ctor_get(v_a_3688_, 9);
lean_inc(v_mt_3702_);
v_sTerms_3703_ = lean_ctor_get(v_a_3688_, 10);
lean_inc(v_sTerms_3703_);
v_funCC_3704_ = lean_ctor_get_uint8(v_a_3688_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3705_ = lean_ctor_get(v_a_3688_, 11);
lean_inc(v_ematchDiagSource_3705_);
lean_dec(v_a_3688_);
v_self_3706_ = lean_ctor_get(v_rhsRoot_3476_, 0);
v_next_3707_ = lean_ctor_get(v_rhsRoot_3476_, 1);
v_heqProofs_3708_ = lean_ctor_get_uint8(v_rhsRoot_3476_, sizeof(void*)*12 + 4);
v_isSharedCheck_3716_ = !lean_is_exclusive(v_rhsRoot_3476_);
if (v_isSharedCheck_3716_ == 0)
{
lean_object* v_unused_3717_; lean_object* v_unused_3718_; lean_object* v_unused_3719_; lean_object* v_unused_3720_; lean_object* v_unused_3721_; lean_object* v_unused_3722_; lean_object* v_unused_3723_; lean_object* v_unused_3724_; lean_object* v_unused_3725_; lean_object* v_unused_3726_; 
v_unused_3717_ = lean_ctor_get(v_rhsRoot_3476_, 11);
lean_dec(v_unused_3717_);
v_unused_3718_ = lean_ctor_get(v_rhsRoot_3476_, 10);
lean_dec(v_unused_3718_);
v_unused_3719_ = lean_ctor_get(v_rhsRoot_3476_, 9);
lean_dec(v_unused_3719_);
v_unused_3720_ = lean_ctor_get(v_rhsRoot_3476_, 8);
lean_dec(v_unused_3720_);
v_unused_3721_ = lean_ctor_get(v_rhsRoot_3476_, 7);
lean_dec(v_unused_3721_);
v_unused_3722_ = lean_ctor_get(v_rhsRoot_3476_, 6);
lean_dec(v_unused_3722_);
v_unused_3723_ = lean_ctor_get(v_rhsRoot_3476_, 5);
lean_dec(v_unused_3723_);
v_unused_3724_ = lean_ctor_get(v_rhsRoot_3476_, 4);
lean_dec(v_unused_3724_);
v_unused_3725_ = lean_ctor_get(v_rhsRoot_3476_, 3);
lean_dec(v_unused_3725_);
v_unused_3726_ = lean_ctor_get(v_rhsRoot_3476_, 2);
lean_dec(v_unused_3726_);
v___x_3710_ = v_rhsRoot_3476_;
v_isShared_3711_ = v_isSharedCheck_3716_;
goto v_resetjp_3709_;
}
else
{
lean_inc(v_next_3707_);
lean_inc(v_self_3706_);
lean_dec(v_rhsRoot_3476_);
v___x_3710_ = lean_box(0);
v_isShared_3711_ = v_isSharedCheck_3716_;
goto v_resetjp_3709_;
}
v_resetjp_3709_:
{
lean_object* v___x_3713_; 
if (v_isShared_3711_ == 0)
{
lean_ctor_set(v___x_3710_, 11, v_ematchDiagSource_3705_);
lean_ctor_set(v___x_3710_, 10, v_sTerms_3703_);
lean_ctor_set(v___x_3710_, 9, v_mt_3702_);
lean_ctor_set(v___x_3710_, 8, v_generation_3701_);
lean_ctor_set(v___x_3710_, 7, v_idx_3700_);
lean_ctor_set(v___x_3710_, 6, v_size_3695_);
lean_ctor_set(v___x_3710_, 5, v_proof_x3f_3693_);
lean_ctor_set(v___x_3710_, 4, v_target_x3f_3692_);
lean_ctor_set(v___x_3710_, 3, v_congr_3691_);
lean_ctor_set(v___x_3710_, 2, v_root_3690_);
lean_ctor_set(v___x_3710_, 0, v_self_3689_);
v___x_3713_ = v___x_3710_;
goto v_reusejp_3712_;
}
else
{
lean_object* v_reuseFailAlloc_3715_; 
v_reuseFailAlloc_3715_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3715_, 0, v_self_3689_);
lean_ctor_set(v_reuseFailAlloc_3715_, 1, v_next_3707_);
lean_ctor_set(v_reuseFailAlloc_3715_, 2, v_root_3690_);
lean_ctor_set(v_reuseFailAlloc_3715_, 3, v_congr_3691_);
lean_ctor_set(v_reuseFailAlloc_3715_, 4, v_target_x3f_3692_);
lean_ctor_set(v_reuseFailAlloc_3715_, 5, v_proof_x3f_3693_);
lean_ctor_set(v_reuseFailAlloc_3715_, 6, v_size_3695_);
lean_ctor_set(v_reuseFailAlloc_3715_, 7, v_idx_3700_);
lean_ctor_set(v_reuseFailAlloc_3715_, 8, v_generation_3701_);
lean_ctor_set(v_reuseFailAlloc_3715_, 9, v_mt_3702_);
lean_ctor_set(v_reuseFailAlloc_3715_, 10, v_sTerms_3703_);
lean_ctor_set(v_reuseFailAlloc_3715_, 11, v_ematchDiagSource_3705_);
v___x_3713_ = v_reuseFailAlloc_3715_;
goto v_reusejp_3712_;
}
v_reusejp_3712_:
{
lean_object* v___x_3714_; 
lean_ctor_set_uint8(v___x_3713_, sizeof(void*)*12, v_flipped_3694_);
lean_ctor_set_uint8(v___x_3713_, sizeof(void*)*12 + 1, v_interpreted_3696_);
lean_ctor_set_uint8(v___x_3713_, sizeof(void*)*12 + 2, v_ctor_3697_);
lean_ctor_set_uint8(v___x_3713_, sizeof(void*)*12 + 3, v_hasLambdas_3698_);
lean_ctor_set_uint8(v___x_3713_, sizeof(void*)*12 + 4, v_heqProofs_3699_);
lean_ctor_set_uint8(v___x_3713_, sizeof(void*)*12 + 5, v_funCC_3704_);
v___x_3714_ = l_Lean_Meta_Grind_setENode___redArg(v___y_3664_, v___x_3713_, v___y_3672_);
if (lean_ptr_tag(v___x_3714_) == 0)
{
lean_dec_ref_known(v___x_3714_, 1);
if (v_isHEq_3470_ == 0)
{
if (v_heqProofs_3708_ == 0)
{
v___y_3608_ = v___y_3680_;
v___y_3609_ = v___y_3663_;
v___y_3610_ = v___y_3665_;
v___y_3611_ = v___y_3678_;
v___y_3612_ = v___y_3679_;
v___y_3613_ = v___y_3667_;
v___y_3614_ = v___y_3668_;
v___y_3615_ = v___y_3675_;
v___y_3616_ = v___y_3672_;
v___y_3617_ = v___y_3681_;
v___y_3618_ = v___y_3661_;
v___y_3619_ = v___y_3660_;
v___y_3620_ = v___y_3673_;
v___y_3621_ = v___y_3677_;
v___y_3622_ = v___y_3662_;
v___y_3623_ = v___x_3685_;
v___y_3624_ = v___y_3676_;
v___y_3625_ = v___y_3669_;
v___y_3626_ = v___y_3674_;
v___y_3627_ = v___y_3670_;
v___y_3628_ = v___y_3671_;
v___y_3629_ = v_self_3706_;
v___y_3630_ = v___y_3666_;
goto v___jp_3607_;
}
else
{
v___y_3608_ = v___y_3680_;
v___y_3609_ = v___y_3663_;
v___y_3610_ = v___y_3665_;
v___y_3611_ = v___y_3678_;
v___y_3612_ = v___y_3679_;
v___y_3613_ = v___y_3667_;
v___y_3614_ = v___y_3668_;
v___y_3615_ = v___y_3675_;
v___y_3616_ = v___y_3672_;
v___y_3617_ = v___y_3681_;
v___y_3618_ = v___y_3661_;
v___y_3619_ = v___y_3660_;
v___y_3620_ = v___y_3673_;
v___y_3621_ = v___y_3677_;
v___y_3622_ = v___y_3662_;
v___y_3623_ = v___x_3685_;
v___y_3624_ = v___y_3676_;
v___y_3625_ = v___y_3669_;
v___y_3626_ = v___y_3674_;
v___y_3627_ = v___y_3670_;
v___y_3628_ = v___y_3671_;
v___y_3629_ = v_self_3706_;
v___y_3630_ = v_heqProofs_3708_;
goto v___jp_3607_;
}
}
else
{
v___y_3608_ = v___y_3680_;
v___y_3609_ = v___y_3663_;
v___y_3610_ = v___y_3665_;
v___y_3611_ = v___y_3678_;
v___y_3612_ = v___y_3679_;
v___y_3613_ = v___y_3667_;
v___y_3614_ = v___y_3668_;
v___y_3615_ = v___y_3675_;
v___y_3616_ = v___y_3672_;
v___y_3617_ = v___y_3681_;
v___y_3618_ = v___y_3661_;
v___y_3619_ = v___y_3660_;
v___y_3620_ = v___y_3673_;
v___y_3621_ = v___y_3677_;
v___y_3622_ = v___y_3662_;
v___y_3623_ = v___x_3685_;
v___y_3624_ = v___y_3676_;
v___y_3625_ = v___y_3669_;
v___y_3626_ = v___y_3674_;
v___y_3627_ = v___y_3670_;
v___y_3628_ = v___y_3671_;
v___y_3629_ = v_self_3706_;
v___y_3630_ = v_isHEq_3470_;
goto v___jp_3607_;
}
}
else
{
lean_dec_ref(v_self_3706_);
lean_dec(v___x_3685_);
lean_dec_ref(v___y_3671_);
lean_dec_ref(v___y_3669_);
lean_dec_ref(v___y_3668_);
lean_dec(v___y_3667_);
lean_dec_ref(v___y_3665_);
lean_dec_ref(v___y_3663_);
lean_dec_ref(v___y_3662_);
lean_dec_ref(v___y_3661_);
lean_dec_ref(v___y_3660_);
lean_dec_ref(v_lhsRoot_3475_);
return v___x_3714_;
}
}
}
}
else
{
lean_object* v_a_3727_; lean_object* v___x_3729_; uint8_t v_isShared_3730_; uint8_t v_isSharedCheck_3734_; 
lean_dec(v___x_3685_);
lean_dec_ref(v___y_3671_);
lean_dec_ref(v___y_3669_);
lean_dec_ref(v___y_3668_);
lean_dec(v___y_3667_);
lean_dec_ref(v___y_3665_);
lean_dec_ref(v___y_3664_);
lean_dec_ref(v___y_3663_);
lean_dec_ref(v___y_3662_);
lean_dec_ref(v___y_3661_);
lean_dec_ref(v___y_3660_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
v_a_3727_ = lean_ctor_get(v___x_3687_, 0);
v_isSharedCheck_3734_ = !lean_is_exclusive(v___x_3687_);
if (v_isSharedCheck_3734_ == 0)
{
v___x_3729_ = v___x_3687_;
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
else
{
lean_inc(v_a_3727_);
lean_dec(v___x_3687_);
v___x_3729_ = lean_box(0);
v_isShared_3730_ = v_isSharedCheck_3734_;
goto v_resetjp_3728_;
}
v_resetjp_3728_:
{
lean_object* v___x_3732_; 
if (v_isShared_3730_ == 0)
{
v___x_3732_ = v___x_3729_;
goto v_reusejp_3731_;
}
else
{
lean_object* v_reuseFailAlloc_3733_; 
v_reuseFailAlloc_3733_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3733_, 0, v_a_3727_);
v___x_3732_ = v_reuseFailAlloc_3733_;
goto v_reusejp_3731_;
}
v_reusejp_3731_:
{
return v___x_3732_;
}
}
}
}
else
{
lean_dec_ref(v___y_3671_);
lean_dec_ref(v___y_3669_);
lean_dec_ref(v___y_3668_);
lean_dec(v___y_3667_);
lean_dec_ref(v___y_3665_);
lean_dec_ref(v___y_3664_);
lean_dec_ref(v___y_3663_);
lean_dec_ref(v___y_3662_);
lean_dec_ref(v___y_3661_);
lean_dec_ref(v___y_3660_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_lhs_3471_);
return v___x_3682_;
}
}
v___jp_3740_:
{
lean_object* v_self_3756_; lean_object* v_next_3757_; lean_object* v_size_3758_; uint8_t v_hasLambdas_3759_; uint8_t v_heqProofs_3760_; lean_object* v___x_3761_; 
v_self_3756_ = lean_ctor_get(v_lhsRoot_3475_, 0);
v_next_3757_ = lean_ctor_get(v_lhsRoot_3475_, 1);
v_size_3758_ = lean_ctor_get(v_lhsRoot_3475_, 6);
v_hasLambdas_3759_ = lean_ctor_get_uint8(v_lhsRoot_3475_, sizeof(void*)*12 + 3);
v_heqProofs_3760_ = lean_ctor_get_uint8(v_lhsRoot_3475_, sizeof(void*)*12 + 4);
v___x_3761_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(v_self_3756_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
if (lean_ptr_tag(v___x_3761_) == 0)
{
lean_object* v_a_3762_; lean_object* v_root_3763_; lean_object* v___x_3764_; 
v_a_3762_ = lean_ctor_get(v___x_3761_, 0);
lean_inc(v_a_3762_);
lean_dec_ref_known(v___x_3761_, 1);
v_root_3763_ = lean_ctor_get(v_rhsNode_3474_, 2);
lean_inc_ref_n(v_root_3763_, 2);
lean_dec_ref(v_rhsNode_3474_);
lean_inc_ref(v_lhs_3471_);
v___x_3764_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(v_lhs_3471_, v_root_3763_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
if (lean_ptr_tag(v___x_3764_) == 0)
{
lean_object* v_toCold_3765_; lean_object* v_options_3766_; uint8_t v_hasTrace_3767_; 
lean_dec_ref_known(v___x_3764_, 1);
v_toCold_3765_ = lean_ctor_get(v___y_3754_, 0);
v_options_3766_ = lean_ctor_get(v_toCold_3765_, 2);
v_hasTrace_3767_ = lean_ctor_get_uint8(v_options_3766_, sizeof(void*)*1);
if (v_hasTrace_3767_ == 0)
{
lean_inc_ref(v_self_3756_);
lean_inc(v_size_3758_);
lean_inc_ref(v_next_3757_);
v___y_3660_ = v_root_3763_;
v___y_3661_ = v_next_3757_;
v___y_3662_ = v_fns_u2082_3745_;
v___y_3663_ = v___y_3742_;
v___y_3664_ = v___y_3741_;
v___y_3665_ = v___y_3743_;
v___y_3666_ = v_heqProofs_3760_;
v___y_3667_ = v_size_3758_;
v___y_3668_ = v_self_3756_;
v___y_3669_ = v___y_3744_;
v___y_3670_ = v_hasLambdas_3759_;
v___y_3671_ = v_a_3762_;
v___y_3672_ = v___y_3746_;
v___y_3673_ = v___y_3747_;
v___y_3674_ = v___y_3748_;
v___y_3675_ = v___y_3749_;
v___y_3676_ = v___y_3750_;
v___y_3677_ = v___y_3751_;
v___y_3678_ = v___y_3752_;
v___y_3679_ = v___y_3753_;
v___y_3680_ = v___y_3754_;
v___y_3681_ = v___y_3755_;
goto v___jp_3659_;
}
else
{
lean_object* v_inheritedTraceOptions_3768_; lean_object* v___x_3769_; uint8_t v___x_3770_; 
v_inheritedTraceOptions_3768_ = lean_ctor_get(v_toCold_3765_, 11);
v___x_3769_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_3770_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3768_, v_options_3766_, v___x_3769_);
if (v___x_3770_ == 0)
{
lean_inc_ref(v_self_3756_);
lean_inc(v_size_3758_);
lean_inc_ref(v_next_3757_);
v___y_3660_ = v_root_3763_;
v___y_3661_ = v_next_3757_;
v___y_3662_ = v_fns_u2082_3745_;
v___y_3663_ = v___y_3742_;
v___y_3664_ = v___y_3741_;
v___y_3665_ = v___y_3743_;
v___y_3666_ = v_heqProofs_3760_;
v___y_3667_ = v_size_3758_;
v___y_3668_ = v_self_3756_;
v___y_3669_ = v___y_3744_;
v___y_3670_ = v_hasLambdas_3759_;
v___y_3671_ = v_a_3762_;
v___y_3672_ = v___y_3746_;
v___y_3673_ = v___y_3747_;
v___y_3674_ = v___y_3748_;
v___y_3675_ = v___y_3749_;
v___y_3676_ = v___y_3750_;
v___y_3677_ = v___y_3751_;
v___y_3678_ = v___y_3752_;
v___y_3679_ = v___y_3753_;
v___y_3680_ = v___y_3754_;
v___y_3681_ = v___y_3755_;
goto v___jp_3659_;
}
else
{
lean_object* v___x_3771_; 
v___x_3771_ = l_Lean_Meta_Grind_updateLastTag(v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
if (lean_ptr_tag(v___x_3771_) == 0)
{
lean_object* v___x_3772_; 
lean_dec_ref_known(v___x_3771_, 1);
lean_inc_ref(v_lhs_3471_);
v___x_3772_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_3471_, v___y_3746_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
if (lean_ptr_tag(v___x_3772_) == 0)
{
lean_object* v_a_3773_; lean_object* v___x_3774_; 
v_a_3773_ = lean_ctor_get(v___x_3772_, 0);
lean_inc(v_a_3773_);
lean_dec_ref_known(v___x_3772_, 1);
lean_inc_ref(v_root_3763_);
v___x_3774_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_root_3763_, v___y_3746_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
if (lean_ptr_tag(v___x_3774_) == 0)
{
lean_object* v_a_3775_; lean_object* v___x_3776_; lean_object* v___x_3777_; 
v_a_3775_ = lean_ctor_get(v___x_3774_, 0);
lean_inc(v_a_3775_);
lean_dec_ref_known(v___x_3774_, 1);
v___x_3776_ = lean_st_ref_get(v___y_3746_);
lean_inc_ref(v_lhs_3471_);
v___x_3777_ = l_Lean_Meta_Grind_Goal_getRoot(v___x_3776_, v_lhs_3471_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
lean_dec(v___x_3776_);
if (lean_ptr_tag(v___x_3777_) == 0)
{
lean_object* v_a_3778_; lean_object* v___x_3779_; 
v_a_3778_ = lean_ctor_get(v___x_3777_, 0);
lean_inc(v_a_3778_);
lean_dec_ref_known(v___x_3777_, 1);
v___x_3779_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_a_3778_, v___y_3746_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
if (lean_ptr_tag(v___x_3779_) == 0)
{
lean_object* v_a_3780_; lean_object* v___x_3781_; lean_object* v___x_3782_; lean_object* v___x_3783_; lean_object* v___x_3784_; lean_object* v___x_3785_; lean_object* v___x_3786_; lean_object* v___x_3787_; 
v_a_3780_ = lean_ctor_get(v___x_3779_, 0);
lean_inc(v_a_3780_);
lean_dec_ref_known(v___x_3779_, 1);
v___x_3781_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3);
v___x_3782_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3782_, 0, v_a_3773_);
lean_ctor_set(v___x_3782_, 1, v___x_3781_);
v___x_3783_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3783_, 0, v___x_3782_);
lean_ctor_set(v___x_3783_, 1, v_a_3775_);
v___x_3784_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5);
v___x_3785_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3785_, 0, v___x_3783_);
lean_ctor_set(v___x_3785_, 1, v___x_3784_);
v___x_3786_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3786_, 0, v___x_3785_);
lean_ctor_set(v___x_3786_, 1, v_a_3780_);
v___x_3787_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_3739_, v___x_3786_, v___y_3752_, v___y_3753_, v___y_3754_, v___y_3755_);
if (lean_ptr_tag(v___x_3787_) == 0)
{
lean_dec_ref_known(v___x_3787_, 1);
lean_inc_ref(v_self_3756_);
lean_inc(v_size_3758_);
lean_inc_ref(v_next_3757_);
v___y_3660_ = v_root_3763_;
v___y_3661_ = v_next_3757_;
v___y_3662_ = v_fns_u2082_3745_;
v___y_3663_ = v___y_3742_;
v___y_3664_ = v___y_3741_;
v___y_3665_ = v___y_3743_;
v___y_3666_ = v_heqProofs_3760_;
v___y_3667_ = v_size_3758_;
v___y_3668_ = v_self_3756_;
v___y_3669_ = v___y_3744_;
v___y_3670_ = v_hasLambdas_3759_;
v___y_3671_ = v_a_3762_;
v___y_3672_ = v___y_3746_;
v___y_3673_ = v___y_3747_;
v___y_3674_ = v___y_3748_;
v___y_3675_ = v___y_3749_;
v___y_3676_ = v___y_3750_;
v___y_3677_ = v___y_3751_;
v___y_3678_ = v___y_3752_;
v___y_3679_ = v___y_3753_;
v___y_3680_ = v___y_3754_;
v___y_3681_ = v___y_3755_;
goto v___jp_3659_;
}
else
{
lean_dec_ref(v_root_3763_);
lean_dec(v_a_3762_);
lean_dec_ref(v_fns_u2082_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_lhs_3471_);
return v___x_3787_;
}
}
else
{
lean_object* v_a_3788_; lean_object* v___x_3790_; uint8_t v_isShared_3791_; uint8_t v_isSharedCheck_3795_; 
lean_dec(v_a_3775_);
lean_dec(v_a_3773_);
lean_dec_ref(v_root_3763_);
lean_dec(v_a_3762_);
lean_dec_ref(v_fns_u2082_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_lhs_3471_);
v_a_3788_ = lean_ctor_get(v___x_3779_, 0);
v_isSharedCheck_3795_ = !lean_is_exclusive(v___x_3779_);
if (v_isSharedCheck_3795_ == 0)
{
v___x_3790_ = v___x_3779_;
v_isShared_3791_ = v_isSharedCheck_3795_;
goto v_resetjp_3789_;
}
else
{
lean_inc(v_a_3788_);
lean_dec(v___x_3779_);
v___x_3790_ = lean_box(0);
v_isShared_3791_ = v_isSharedCheck_3795_;
goto v_resetjp_3789_;
}
v_resetjp_3789_:
{
lean_object* v___x_3793_; 
if (v_isShared_3791_ == 0)
{
v___x_3793_ = v___x_3790_;
goto v_reusejp_3792_;
}
else
{
lean_object* v_reuseFailAlloc_3794_; 
v_reuseFailAlloc_3794_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3794_, 0, v_a_3788_);
v___x_3793_ = v_reuseFailAlloc_3794_;
goto v_reusejp_3792_;
}
v_reusejp_3792_:
{
return v___x_3793_;
}
}
}
}
else
{
lean_object* v_a_3796_; lean_object* v___x_3798_; uint8_t v_isShared_3799_; uint8_t v_isSharedCheck_3803_; 
lean_dec(v_a_3775_);
lean_dec(v_a_3773_);
lean_dec_ref(v_root_3763_);
lean_dec(v_a_3762_);
lean_dec_ref(v_fns_u2082_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_lhs_3471_);
v_a_3796_ = lean_ctor_get(v___x_3777_, 0);
v_isSharedCheck_3803_ = !lean_is_exclusive(v___x_3777_);
if (v_isSharedCheck_3803_ == 0)
{
v___x_3798_ = v___x_3777_;
v_isShared_3799_ = v_isSharedCheck_3803_;
goto v_resetjp_3797_;
}
else
{
lean_inc(v_a_3796_);
lean_dec(v___x_3777_);
v___x_3798_ = lean_box(0);
v_isShared_3799_ = v_isSharedCheck_3803_;
goto v_resetjp_3797_;
}
v_resetjp_3797_:
{
lean_object* v___x_3801_; 
if (v_isShared_3799_ == 0)
{
v___x_3801_ = v___x_3798_;
goto v_reusejp_3800_;
}
else
{
lean_object* v_reuseFailAlloc_3802_; 
v_reuseFailAlloc_3802_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3802_, 0, v_a_3796_);
v___x_3801_ = v_reuseFailAlloc_3802_;
goto v_reusejp_3800_;
}
v_reusejp_3800_:
{
return v___x_3801_;
}
}
}
}
else
{
lean_object* v_a_3804_; lean_object* v___x_3806_; uint8_t v_isShared_3807_; uint8_t v_isSharedCheck_3811_; 
lean_dec(v_a_3773_);
lean_dec_ref(v_root_3763_);
lean_dec(v_a_3762_);
lean_dec_ref(v_fns_u2082_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_lhs_3471_);
v_a_3804_ = lean_ctor_get(v___x_3774_, 0);
v_isSharedCheck_3811_ = !lean_is_exclusive(v___x_3774_);
if (v_isSharedCheck_3811_ == 0)
{
v___x_3806_ = v___x_3774_;
v_isShared_3807_ = v_isSharedCheck_3811_;
goto v_resetjp_3805_;
}
else
{
lean_inc(v_a_3804_);
lean_dec(v___x_3774_);
v___x_3806_ = lean_box(0);
v_isShared_3807_ = v_isSharedCheck_3811_;
goto v_resetjp_3805_;
}
v_resetjp_3805_:
{
lean_object* v___x_3809_; 
if (v_isShared_3807_ == 0)
{
v___x_3809_ = v___x_3806_;
goto v_reusejp_3808_;
}
else
{
lean_object* v_reuseFailAlloc_3810_; 
v_reuseFailAlloc_3810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3810_, 0, v_a_3804_);
v___x_3809_ = v_reuseFailAlloc_3810_;
goto v_reusejp_3808_;
}
v_reusejp_3808_:
{
return v___x_3809_;
}
}
}
}
else
{
lean_object* v_a_3812_; lean_object* v___x_3814_; uint8_t v_isShared_3815_; uint8_t v_isSharedCheck_3819_; 
lean_dec_ref(v_root_3763_);
lean_dec(v_a_3762_);
lean_dec_ref(v_fns_u2082_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_lhs_3471_);
v_a_3812_ = lean_ctor_get(v___x_3772_, 0);
v_isSharedCheck_3819_ = !lean_is_exclusive(v___x_3772_);
if (v_isSharedCheck_3819_ == 0)
{
v___x_3814_ = v___x_3772_;
v_isShared_3815_ = v_isSharedCheck_3819_;
goto v_resetjp_3813_;
}
else
{
lean_inc(v_a_3812_);
lean_dec(v___x_3772_);
v___x_3814_ = lean_box(0);
v_isShared_3815_ = v_isSharedCheck_3819_;
goto v_resetjp_3813_;
}
v_resetjp_3813_:
{
lean_object* v___x_3817_; 
if (v_isShared_3815_ == 0)
{
v___x_3817_ = v___x_3814_;
goto v_reusejp_3816_;
}
else
{
lean_object* v_reuseFailAlloc_3818_; 
v_reuseFailAlloc_3818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3818_, 0, v_a_3812_);
v___x_3817_ = v_reuseFailAlloc_3818_;
goto v_reusejp_3816_;
}
v_reusejp_3816_:
{
return v___x_3817_;
}
}
}
}
else
{
lean_dec_ref(v_root_3763_);
lean_dec(v_a_3762_);
lean_dec_ref(v_fns_u2082_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_lhs_3471_);
return v___x_3771_;
}
}
}
}
else
{
lean_dec_ref(v_root_3763_);
lean_dec(v_a_3762_);
lean_dec_ref(v_fns_u2082_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_lhs_3471_);
return v___x_3764_;
}
}
else
{
lean_object* v_a_3820_; lean_object* v___x_3822_; uint8_t v_isShared_3823_; uint8_t v_isSharedCheck_3827_; 
lean_dec_ref(v_fns_u2082_3745_);
lean_dec_ref(v___y_3744_);
lean_dec_ref(v___y_3743_);
lean_dec_ref(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhs_3471_);
v_a_3820_ = lean_ctor_get(v___x_3761_, 0);
v_isSharedCheck_3827_ = !lean_is_exclusive(v___x_3761_);
if (v_isSharedCheck_3827_ == 0)
{
v___x_3822_ = v___x_3761_;
v_isShared_3823_ = v_isSharedCheck_3827_;
goto v_resetjp_3821_;
}
else
{
lean_inc(v_a_3820_);
lean_dec(v___x_3761_);
v___x_3822_ = lean_box(0);
v_isShared_3823_ = v_isSharedCheck_3827_;
goto v_resetjp_3821_;
}
v_resetjp_3821_:
{
lean_object* v___x_3825_; 
if (v_isShared_3823_ == 0)
{
v___x_3825_ = v___x_3822_;
goto v_reusejp_3824_;
}
else
{
lean_object* v_reuseFailAlloc_3826_; 
v_reuseFailAlloc_3826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3826_, 0, v_a_3820_);
v___x_3825_ = v_reuseFailAlloc_3826_;
goto v_reusejp_3824_;
}
v_reusejp_3824_:
{
return v___x_3825_;
}
}
}
}
v___jp_3828_:
{
lean_object* v___x_3843_; lean_object* v___x_3844_; uint8_t v___x_3845_; 
v___x_3843_ = lean_array_get_size(v___y_3829_);
v___x_3844_ = lean_unsigned_to_nat(0u);
v___x_3845_ = lean_nat_dec_eq(v___x_3843_, v___x_3844_);
if (v___x_3845_ == 0)
{
lean_object* v_self_3846_; lean_object* v___x_3847_; 
v_self_3846_ = lean_ctor_get(v_lhsRoot_3475_, 0);
lean_inc_ref(v_self_3846_);
v___x_3847_ = l_Lean_Meta_Grind_getFnRoots(v_self_3846_, v___y_3833_, v___y_3834_, v___y_3835_, v___y_3836_, v___y_3837_, v___y_3838_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_);
if (lean_ptr_tag(v___x_3847_) == 0)
{
lean_object* v_a_3848_; 
v_a_3848_ = lean_ctor_get(v___x_3847_, 0);
lean_inc(v_a_3848_);
lean_dec_ref_known(v___x_3847_, 1);
v___y_3741_ = v___y_3830_;
v___y_3742_ = v___y_3829_;
v___y_3743_ = v_fns_u2081_3832_;
v___y_3744_ = v___y_3831_;
v_fns_u2082_3745_ = v_a_3848_;
v___y_3746_ = v___y_3833_;
v___y_3747_ = v___y_3834_;
v___y_3748_ = v___y_3835_;
v___y_3749_ = v___y_3836_;
v___y_3750_ = v___y_3837_;
v___y_3751_ = v___y_3838_;
v___y_3752_ = v___y_3839_;
v___y_3753_ = v___y_3840_;
v___y_3754_ = v___y_3841_;
v___y_3755_ = v___y_3842_;
goto v___jp_3740_;
}
else
{
lean_object* v_a_3849_; lean_object* v___x_3851_; uint8_t v_isShared_3852_; uint8_t v_isSharedCheck_3856_; 
lean_dec_ref(v_fns_u2081_3832_);
lean_dec_ref(v___y_3831_);
lean_dec_ref(v___y_3830_);
lean_dec_ref(v___y_3829_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhs_3471_);
v_a_3849_ = lean_ctor_get(v___x_3847_, 0);
v_isSharedCheck_3856_ = !lean_is_exclusive(v___x_3847_);
if (v_isSharedCheck_3856_ == 0)
{
v___x_3851_ = v___x_3847_;
v_isShared_3852_ = v_isSharedCheck_3856_;
goto v_resetjp_3850_;
}
else
{
lean_inc(v_a_3849_);
lean_dec(v___x_3847_);
v___x_3851_ = lean_box(0);
v_isShared_3852_ = v_isSharedCheck_3856_;
goto v_resetjp_3850_;
}
v_resetjp_3850_:
{
lean_object* v___x_3854_; 
if (v_isShared_3852_ == 0)
{
v___x_3854_ = v___x_3851_;
goto v_reusejp_3853_;
}
else
{
lean_object* v_reuseFailAlloc_3855_; 
v_reuseFailAlloc_3855_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3855_, 0, v_a_3849_);
v___x_3854_ = v_reuseFailAlloc_3855_;
goto v_reusejp_3853_;
}
v_reusejp_3853_:
{
return v___x_3854_;
}
}
}
}
else
{
lean_object* v___x_3857_; 
v___x_3857_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
v___y_3741_ = v___y_3830_;
v___y_3742_ = v___y_3829_;
v___y_3743_ = v_fns_u2081_3832_;
v___y_3744_ = v___y_3831_;
v_fns_u2082_3745_ = v___x_3857_;
v___y_3746_ = v___y_3833_;
v___y_3747_ = v___y_3834_;
v___y_3748_ = v___y_3835_;
v___y_3749_ = v___y_3836_;
v___y_3750_ = v___y_3837_;
v___y_3751_ = v___y_3838_;
v___y_3752_ = v___y_3839_;
v___y_3753_ = v___y_3840_;
v___y_3754_ = v___y_3841_;
v___y_3755_ = v___y_3842_;
goto v___jp_3740_;
}
}
v___jp_3858_:
{
lean_object* v___x_3869_; 
lean_inc_ref(v_lhs_3471_);
v___x_3869_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(v_lhs_3471_, v___y_3859_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_);
if (lean_ptr_tag(v___x_3869_) == 0)
{
lean_object* v___x_3871_; uint8_t v_isShared_3872_; uint8_t v_isSharedCheck_3937_; 
v_isSharedCheck_3937_ = !lean_is_exclusive(v___x_3869_);
if (v_isSharedCheck_3937_ == 0)
{
lean_object* v_unused_3938_; 
v_unused_3938_ = lean_ctor_get(v___x_3869_, 0);
lean_dec(v_unused_3938_);
v___x_3871_ = v___x_3869_;
v_isShared_3872_ = v_isSharedCheck_3937_;
goto v_resetjp_3870_;
}
else
{
lean_dec(v___x_3869_);
v___x_3871_ = lean_box(0);
v_isShared_3872_ = v_isSharedCheck_3937_;
goto v_resetjp_3870_;
}
v_resetjp_3870_:
{
lean_object* v_self_3873_; lean_object* v_next_3874_; lean_object* v_root_3875_; lean_object* v_congr_3876_; lean_object* v_size_3877_; uint8_t v_interpreted_3878_; uint8_t v_ctor_3879_; uint8_t v_hasLambdas_3880_; uint8_t v_heqProofs_3881_; lean_object* v_idx_3882_; lean_object* v_generation_3883_; lean_object* v_mt_3884_; lean_object* v_sTerms_3885_; uint8_t v_funCC_3886_; lean_object* v_ematchDiagSource_3887_; lean_object* v___x_3889_; uint8_t v_isShared_3890_; uint8_t v_isSharedCheck_3934_; 
v_self_3873_ = lean_ctor_get(v_lhsNode_3473_, 0);
v_next_3874_ = lean_ctor_get(v_lhsNode_3473_, 1);
v_root_3875_ = lean_ctor_get(v_lhsNode_3473_, 2);
v_congr_3876_ = lean_ctor_get(v_lhsNode_3473_, 3);
v_size_3877_ = lean_ctor_get(v_lhsNode_3473_, 6);
v_interpreted_3878_ = lean_ctor_get_uint8(v_lhsNode_3473_, sizeof(void*)*12 + 1);
v_ctor_3879_ = lean_ctor_get_uint8(v_lhsNode_3473_, sizeof(void*)*12 + 2);
v_hasLambdas_3880_ = lean_ctor_get_uint8(v_lhsNode_3473_, sizeof(void*)*12 + 3);
v_heqProofs_3881_ = lean_ctor_get_uint8(v_lhsNode_3473_, sizeof(void*)*12 + 4);
v_idx_3882_ = lean_ctor_get(v_lhsNode_3473_, 7);
v_generation_3883_ = lean_ctor_get(v_lhsNode_3473_, 8);
v_mt_3884_ = lean_ctor_get(v_lhsNode_3473_, 9);
v_sTerms_3885_ = lean_ctor_get(v_lhsNode_3473_, 10);
v_funCC_3886_ = lean_ctor_get_uint8(v_lhsNode_3473_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3887_ = lean_ctor_get(v_lhsNode_3473_, 11);
v_isSharedCheck_3934_ = !lean_is_exclusive(v_lhsNode_3473_);
if (v_isSharedCheck_3934_ == 0)
{
lean_object* v_unused_3935_; lean_object* v_unused_3936_; 
v_unused_3935_ = lean_ctor_get(v_lhsNode_3473_, 5);
lean_dec(v_unused_3935_);
v_unused_3936_ = lean_ctor_get(v_lhsNode_3473_, 4);
lean_dec(v_unused_3936_);
v___x_3889_ = v_lhsNode_3473_;
v_isShared_3890_ = v_isSharedCheck_3934_;
goto v_resetjp_3888_;
}
else
{
lean_inc(v_ematchDiagSource_3887_);
lean_inc(v_sTerms_3885_);
lean_inc(v_mt_3884_);
lean_inc(v_generation_3883_);
lean_inc(v_idx_3882_);
lean_inc(v_size_3877_);
lean_inc(v_congr_3876_);
lean_inc(v_root_3875_);
lean_inc(v_next_3874_);
lean_inc(v_self_3873_);
lean_dec(v_lhsNode_3473_);
v___x_3889_ = lean_box(0);
v_isShared_3890_ = v_isSharedCheck_3934_;
goto v_resetjp_3888_;
}
v_resetjp_3888_:
{
lean_object* v___x_3892_; 
if (v_isShared_3872_ == 0)
{
lean_ctor_set_tag(v___x_3871_, 1);
lean_ctor_set(v___x_3871_, 0, v_rhs_3472_);
v___x_3892_ = v___x_3871_;
goto v_reusejp_3891_;
}
else
{
lean_object* v_reuseFailAlloc_3933_; 
v_reuseFailAlloc_3933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3933_, 0, v_rhs_3472_);
v___x_3892_ = v_reuseFailAlloc_3933_;
goto v_reusejp_3891_;
}
v_reusejp_3891_:
{
lean_object* v___x_3893_; lean_object* v___x_3895_; 
v___x_3893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3893_, 0, v_proof_3469_);
lean_inc_ref(v_root_3875_);
if (v_isShared_3890_ == 0)
{
lean_ctor_set(v___x_3889_, 5, v___x_3893_);
lean_ctor_set(v___x_3889_, 4, v___x_3892_);
v___x_3895_ = v___x_3889_;
goto v_reusejp_3894_;
}
else
{
lean_object* v_reuseFailAlloc_3932_; 
v_reuseFailAlloc_3932_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3932_, 0, v_self_3873_);
lean_ctor_set(v_reuseFailAlloc_3932_, 1, v_next_3874_);
lean_ctor_set(v_reuseFailAlloc_3932_, 2, v_root_3875_);
lean_ctor_set(v_reuseFailAlloc_3932_, 3, v_congr_3876_);
lean_ctor_set(v_reuseFailAlloc_3932_, 4, v___x_3892_);
lean_ctor_set(v_reuseFailAlloc_3932_, 5, v___x_3893_);
lean_ctor_set(v_reuseFailAlloc_3932_, 6, v_size_3877_);
lean_ctor_set(v_reuseFailAlloc_3932_, 7, v_idx_3882_);
lean_ctor_set(v_reuseFailAlloc_3932_, 8, v_generation_3883_);
lean_ctor_set(v_reuseFailAlloc_3932_, 9, v_mt_3884_);
lean_ctor_set(v_reuseFailAlloc_3932_, 10, v_sTerms_3885_);
lean_ctor_set(v_reuseFailAlloc_3932_, 11, v_ematchDiagSource_3887_);
lean_ctor_set_uint8(v_reuseFailAlloc_3932_, sizeof(void*)*12 + 1, v_interpreted_3878_);
lean_ctor_set_uint8(v_reuseFailAlloc_3932_, sizeof(void*)*12 + 2, v_ctor_3879_);
lean_ctor_set_uint8(v_reuseFailAlloc_3932_, sizeof(void*)*12 + 3, v_hasLambdas_3880_);
lean_ctor_set_uint8(v_reuseFailAlloc_3932_, sizeof(void*)*12 + 4, v_heqProofs_3881_);
lean_ctor_set_uint8(v_reuseFailAlloc_3932_, sizeof(void*)*12 + 5, v_funCC_3886_);
v___x_3895_ = v_reuseFailAlloc_3932_;
goto v_reusejp_3894_;
}
v_reusejp_3894_:
{
lean_object* v___x_3896_; 
lean_ctor_set_uint8(v___x_3895_, sizeof(void*)*12, v_flipped_3477_);
lean_inc_ref(v_lhs_3471_);
v___x_3896_ = l_Lean_Meta_Grind_setENode___redArg(v_lhs_3471_, v___x_3895_, v___y_3859_);
if (lean_ptr_tag(v___x_3896_) == 0)
{
lean_object* v___x_3897_; 
lean_dec_ref_known(v___x_3896_, 1);
v___x_3897_ = l_Lean_Meta_Grind_getEqcLambdas(v_lhsRoot_3475_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_);
if (lean_ptr_tag(v___x_3897_) == 0)
{
lean_object* v_a_3898_; lean_object* v___x_3899_; 
v_a_3898_ = lean_ctor_get(v___x_3897_, 0);
lean_inc(v_a_3898_);
lean_dec_ref_known(v___x_3897_, 1);
v___x_3899_ = l_Lean_Meta_Grind_getEqcLambdas(v_rhsRoot_3476_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_);
if (lean_ptr_tag(v___x_3899_) == 0)
{
lean_object* v_a_3900_; lean_object* v___x_3901_; lean_object* v___x_3902_; uint8_t v___x_3903_; 
v_a_3900_ = lean_ctor_get(v___x_3899_, 0);
lean_inc(v_a_3900_);
lean_dec_ref_known(v___x_3899_, 1);
v___x_3901_ = lean_array_get_size(v_a_3898_);
v___x_3902_ = lean_unsigned_to_nat(0u);
v___x_3903_ = lean_nat_dec_eq(v___x_3901_, v___x_3902_);
if (v___x_3903_ == 0)
{
lean_object* v_self_3904_; lean_object* v___x_3905_; 
v_self_3904_ = lean_ctor_get(v_rhsRoot_3476_, 0);
lean_inc_ref(v_self_3904_);
v___x_3905_ = l_Lean_Meta_Grind_getFnRoots(v_self_3904_, v___y_3859_, v___y_3860_, v___y_3861_, v___y_3862_, v___y_3863_, v___y_3864_, v___y_3865_, v___y_3866_, v___y_3867_, v___y_3868_);
if (lean_ptr_tag(v___x_3905_) == 0)
{
lean_object* v_a_3906_; 
v_a_3906_ = lean_ctor_get(v___x_3905_, 0);
lean_inc(v_a_3906_);
lean_dec_ref_known(v___x_3905_, 1);
v___y_3829_ = v_a_3900_;
v___y_3830_ = v_root_3875_;
v___y_3831_ = v_a_3898_;
v_fns_u2081_3832_ = v_a_3906_;
v___y_3833_ = v___y_3859_;
v___y_3834_ = v___y_3860_;
v___y_3835_ = v___y_3861_;
v___y_3836_ = v___y_3862_;
v___y_3837_ = v___y_3863_;
v___y_3838_ = v___y_3864_;
v___y_3839_ = v___y_3865_;
v___y_3840_ = v___y_3866_;
v___y_3841_ = v___y_3867_;
v___y_3842_ = v___y_3868_;
goto v___jp_3828_;
}
else
{
lean_object* v_a_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3914_; 
lean_dec(v_a_3900_);
lean_dec(v_a_3898_);
lean_dec_ref(v_root_3875_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhs_3471_);
v_a_3907_ = lean_ctor_get(v___x_3905_, 0);
v_isSharedCheck_3914_ = !lean_is_exclusive(v___x_3905_);
if (v_isSharedCheck_3914_ == 0)
{
v___x_3909_ = v___x_3905_;
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_a_3907_);
lean_dec(v___x_3905_);
v___x_3909_ = lean_box(0);
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
v_resetjp_3908_:
{
lean_object* v___x_3912_; 
if (v_isShared_3910_ == 0)
{
v___x_3912_ = v___x_3909_;
goto v_reusejp_3911_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v_a_3907_);
v___x_3912_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3911_;
}
v_reusejp_3911_:
{
return v___x_3912_;
}
}
}
}
else
{
lean_object* v___x_3915_; 
v___x_3915_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
v___y_3829_ = v_a_3900_;
v___y_3830_ = v_root_3875_;
v___y_3831_ = v_a_3898_;
v_fns_u2081_3832_ = v___x_3915_;
v___y_3833_ = v___y_3859_;
v___y_3834_ = v___y_3860_;
v___y_3835_ = v___y_3861_;
v___y_3836_ = v___y_3862_;
v___y_3837_ = v___y_3863_;
v___y_3838_ = v___y_3864_;
v___y_3839_ = v___y_3865_;
v___y_3840_ = v___y_3866_;
v___y_3841_ = v___y_3867_;
v___y_3842_ = v___y_3868_;
goto v___jp_3828_;
}
}
else
{
lean_object* v_a_3916_; lean_object* v___x_3918_; uint8_t v_isShared_3919_; uint8_t v_isSharedCheck_3923_; 
lean_dec(v_a_3898_);
lean_dec_ref(v_root_3875_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhs_3471_);
v_a_3916_ = lean_ctor_get(v___x_3899_, 0);
v_isSharedCheck_3923_ = !lean_is_exclusive(v___x_3899_);
if (v_isSharedCheck_3923_ == 0)
{
v___x_3918_ = v___x_3899_;
v_isShared_3919_ = v_isSharedCheck_3923_;
goto v_resetjp_3917_;
}
else
{
lean_inc(v_a_3916_);
lean_dec(v___x_3899_);
v___x_3918_ = lean_box(0);
v_isShared_3919_ = v_isSharedCheck_3923_;
goto v_resetjp_3917_;
}
v_resetjp_3917_:
{
lean_object* v___x_3921_; 
if (v_isShared_3919_ == 0)
{
v___x_3921_ = v___x_3918_;
goto v_reusejp_3920_;
}
else
{
lean_object* v_reuseFailAlloc_3922_; 
v_reuseFailAlloc_3922_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3922_, 0, v_a_3916_);
v___x_3921_ = v_reuseFailAlloc_3922_;
goto v_reusejp_3920_;
}
v_reusejp_3920_:
{
return v___x_3921_;
}
}
}
}
else
{
lean_object* v_a_3924_; lean_object* v___x_3926_; uint8_t v_isShared_3927_; uint8_t v_isSharedCheck_3931_; 
lean_dec_ref(v_root_3875_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhs_3471_);
v_a_3924_ = lean_ctor_get(v___x_3897_, 0);
v_isSharedCheck_3931_ = !lean_is_exclusive(v___x_3897_);
if (v_isSharedCheck_3931_ == 0)
{
v___x_3926_ = v___x_3897_;
v_isShared_3927_ = v_isSharedCheck_3931_;
goto v_resetjp_3925_;
}
else
{
lean_inc(v_a_3924_);
lean_dec(v___x_3897_);
v___x_3926_ = lean_box(0);
v_isShared_3927_ = v_isSharedCheck_3931_;
goto v_resetjp_3925_;
}
v_resetjp_3925_:
{
lean_object* v___x_3929_; 
if (v_isShared_3927_ == 0)
{
v___x_3929_ = v___x_3926_;
goto v_reusejp_3928_;
}
else
{
lean_object* v_reuseFailAlloc_3930_; 
v_reuseFailAlloc_3930_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3930_, 0, v_a_3924_);
v___x_3929_ = v_reuseFailAlloc_3930_;
goto v_reusejp_3928_;
}
v_reusejp_3928_:
{
return v___x_3929_;
}
}
}
}
else
{
lean_dec_ref(v_root_3875_);
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhs_3471_);
return v___x_3896_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_rhsRoot_3476_);
lean_dec_ref(v_lhsRoot_3475_);
lean_dec_ref(v_rhsNode_3474_);
lean_dec_ref(v_lhsNode_3473_);
lean_dec_ref(v_rhs_3472_);
lean_dec_ref(v_lhs_3471_);
lean_dec_ref(v_proof_3469_);
return v___x_3869_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___boxed(lean_object** _args){
lean_object* v_proof_3968_ = _args[0];
lean_object* v_isHEq_3969_ = _args[1];
lean_object* v_lhs_3970_ = _args[2];
lean_object* v_rhs_3971_ = _args[3];
lean_object* v_lhsNode_3972_ = _args[4];
lean_object* v_rhsNode_3973_ = _args[5];
lean_object* v_lhsRoot_3974_ = _args[6];
lean_object* v_rhsRoot_3975_ = _args[7];
lean_object* v_flipped_3976_ = _args[8];
lean_object* v_a_3977_ = _args[9];
lean_object* v_a_3978_ = _args[10];
lean_object* v_a_3979_ = _args[11];
lean_object* v_a_3980_ = _args[12];
lean_object* v_a_3981_ = _args[13];
lean_object* v_a_3982_ = _args[14];
lean_object* v_a_3983_ = _args[15];
lean_object* v_a_3984_ = _args[16];
lean_object* v_a_3985_ = _args[17];
lean_object* v_a_3986_ = _args[18];
lean_object* v_a_3987_ = _args[19];
_start:
{
uint8_t v_isHEq_boxed_3988_; uint8_t v_flipped_boxed_3989_; lean_object* v_res_3990_; 
v_isHEq_boxed_3988_ = lean_unbox(v_isHEq_3969_);
v_flipped_boxed_3989_ = lean_unbox(v_flipped_3976_);
v_res_3990_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_3968_, v_isHEq_boxed_3988_, v_lhs_3970_, v_rhs_3971_, v_lhsNode_3972_, v_rhsNode_3973_, v_lhsRoot_3974_, v_rhsRoot_3975_, v_flipped_boxed_3989_, v_a_3977_, v_a_3978_, v_a_3979_, v_a_3980_, v_a_3981_, v_a_3982_, v_a_3983_, v_a_3984_, v_a_3985_, v_a_3986_);
lean_dec(v_a_3986_);
lean_dec_ref(v_a_3985_);
lean_dec(v_a_3984_);
lean_dec_ref(v_a_3983_);
lean_dec(v_a_3982_);
lean_dec_ref(v_a_3981_);
lean_dec(v_a_3980_);
lean_dec_ref(v_a_3979_);
lean_dec(v_a_3978_);
lean_dec(v_a_3977_);
return v_res_3990_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0(lean_object* v_as_3991_, lean_object* v_as_x27_3992_, lean_object* v_b_3993_, lean_object* v_a_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_, lean_object* v___y_4002_, lean_object* v___y_4003_, lean_object* v___y_4004_){
_start:
{
lean_object* v___x_4006_; 
v___x_4006_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v_as_x27_3992_, v_b_3993_, v___y_3995_, v___y_3996_, v___y_3997_, v___y_3998_, v___y_3999_, v___y_4000_, v___y_4001_, v___y_4002_, v___y_4003_, v___y_4004_);
return v___x_4006_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___boxed(lean_object* v_as_4007_, lean_object* v_as_x27_4008_, lean_object* v_b_4009_, lean_object* v_a_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_, lean_object* v___y_4017_, lean_object* v___y_4018_, lean_object* v___y_4019_, lean_object* v___y_4020_, lean_object* v___y_4021_){
_start:
{
lean_object* v_res_4022_; 
v_res_4022_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0(v_as_4007_, v_as_x27_4008_, v_b_4009_, v_a_4010_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_, v___y_4017_, v___y_4018_, v___y_4019_, v___y_4020_);
lean_dec(v___y_4020_);
lean_dec_ref(v___y_4019_);
lean_dec(v___y_4018_);
lean_dec_ref(v___y_4017_);
lean_dec(v___y_4016_);
lean_dec_ref(v___y_4015_);
lean_dec(v___y_4014_);
lean_dec_ref(v___y_4013_);
lean_dec(v___y_4012_);
lean_dec(v___y_4011_);
lean_dec(v_as_x27_4008_);
lean_dec(v_as_4007_);
return v_res_4022_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1(lean_object* v_as_4023_, lean_object* v_as_x27_4024_, lean_object* v_b_4025_, lean_object* v_a_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_, lean_object* v___y_4034_, lean_object* v___y_4035_, lean_object* v___y_4036_){
_start:
{
lean_object* v___x_4038_; 
v___x_4038_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v_as_x27_4024_, v_b_4025_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4031_, v___y_4032_, v___y_4033_, v___y_4034_, v___y_4035_, v___y_4036_);
return v___x_4038_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___boxed(lean_object* v_as_4039_, lean_object* v_as_x27_4040_, lean_object* v_b_4041_, lean_object* v_a_4042_, lean_object* v___y_4043_, lean_object* v___y_4044_, lean_object* v___y_4045_, lean_object* v___y_4046_, lean_object* v___y_4047_, lean_object* v___y_4048_, lean_object* v___y_4049_, lean_object* v___y_4050_, lean_object* v___y_4051_, lean_object* v___y_4052_, lean_object* v___y_4053_){
_start:
{
lean_object* v_res_4054_; 
v_res_4054_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1(v_as_4039_, v_as_x27_4040_, v_b_4041_, v_a_4042_, v___y_4043_, v___y_4044_, v___y_4045_, v___y_4046_, v___y_4047_, v___y_4048_, v___y_4049_, v___y_4050_, v___y_4051_, v___y_4052_);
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
lean_dec(v_as_x27_4040_);
lean_dec(v_as_4039_);
return v_res_4054_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1(void){
_start:
{
lean_object* v___x_4056_; lean_object* v___x_4057_; 
v___x_4056_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__0));
v___x_4057_ = l_Lean_stringToMessageData(v___x_4056_);
return v___x_4057_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4(void){
_start:
{
lean_object* v___x_4062_; lean_object* v___x_4063_; lean_object* v___x_4064_; 
v___x_4062_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3));
v___x_4063_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_4064_ = l_Lean_Name_append(v___x_4063_, v___x_4062_);
return v___x_4064_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6(void){
_start:
{
lean_object* v___x_4066_; lean_object* v___x_4067_; 
v___x_4066_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__5));
v___x_4067_ = l_Lean_stringToMessageData(v___x_4066_);
return v___x_4067_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8(void){
_start:
{
lean_object* v___x_4069_; lean_object* v___x_4070_; 
v___x_4069_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__7));
v___x_4070_ = l_Lean_stringToMessageData(v___x_4069_);
return v___x_4070_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(lean_object* v_lhs_4071_, lean_object* v_rhs_4072_, lean_object* v_proof_4073_, uint8_t v_isHEq_4074_, lean_object* v_a_4075_, lean_object* v_a_4076_, lean_object* v_a_4077_, lean_object* v_a_4078_, lean_object* v_a_4079_, lean_object* v_a_4080_, lean_object* v_a_4081_, lean_object* v_a_4082_, lean_object* v_a_4083_, lean_object* v_a_4084_){
_start:
{
lean_object* v___x_4089_; lean_object* v___x_4090_; 
v___x_4089_ = lean_st_ref_get(v_a_4075_);
lean_inc_ref(v_lhs_4071_);
v___x_4090_ = l_Lean_Meta_Grind_Goal_getENode(v___x_4089_, v_lhs_4071_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
lean_dec(v___x_4089_);
if (lean_ptr_tag(v___x_4090_) == 0)
{
lean_object* v_a_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; 
v_a_4091_ = lean_ctor_get(v___x_4090_, 0);
lean_inc(v_a_4091_);
lean_dec_ref_known(v___x_4090_, 1);
v___x_4092_ = lean_st_ref_get(v_a_4075_);
lean_inc_ref(v_rhs_4072_);
v___x_4093_ = l_Lean_Meta_Grind_Goal_getENode(v___x_4092_, v_rhs_4072_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
lean_dec(v___x_4092_);
if (lean_ptr_tag(v___x_4093_) == 0)
{
lean_object* v_a_4094_; lean_object* v_root_4095_; lean_object* v_root_4096_; size_t v___x_4097_; size_t v___x_4098_; uint8_t v___x_4099_; 
v_a_4094_ = lean_ctor_get(v___x_4093_, 0);
lean_inc(v_a_4094_);
lean_dec_ref_known(v___x_4093_, 1);
v_root_4095_ = lean_ctor_get(v_a_4091_, 2);
v_root_4096_ = lean_ctor_get(v_a_4094_, 2);
v___x_4097_ = lean_ptr_addr(v_root_4095_);
v___x_4098_ = lean_ptr_addr(v_root_4096_);
v___x_4099_ = lean_usize_dec_eq(v___x_4097_, v___x_4098_);
if (v___x_4099_ == 0)
{
lean_object* v_toCold_4100_; lean_object* v_options_4101_; lean_object* v_inheritedTraceOptions_4102_; uint8_t v_hasTrace_4103_; uint8_t v___x_4104_; lean_object* v___y_4106_; lean_object* v___y_4107_; lean_object* v___y_4108_; lean_object* v___y_4109_; lean_object* v___y_4110_; lean_object* v___y_4111_; lean_object* v___y_4112_; lean_object* v___y_4113_; lean_object* v___y_4114_; lean_object* v___y_4115_; uint8_t v___y_4142_; lean_object* v___y_4143_; lean_object* v___y_4144_; lean_object* v___y_4145_; lean_object* v___y_4146_; lean_object* v___y_4147_; lean_object* v___y_4148_; lean_object* v___y_4149_; lean_object* v___y_4150_; lean_object* v___y_4151_; lean_object* v___y_4152_; lean_object* v___y_4153_; lean_object* v___y_4154_; uint8_t v___y_4170_; lean_object* v___y_4171_; lean_object* v___y_4172_; lean_object* v___y_4173_; lean_object* v___y_4174_; lean_object* v___y_4175_; lean_object* v___y_4176_; lean_object* v___y_4177_; lean_object* v___y_4178_; lean_object* v___y_4179_; lean_object* v___y_4180_; lean_object* v___y_4181_; lean_object* v___y_4182_; uint8_t v___y_4200_; lean_object* v___y_4201_; uint8_t v___y_4202_; lean_object* v___y_4203_; lean_object* v___y_4204_; lean_object* v___y_4205_; lean_object* v___y_4206_; lean_object* v___y_4207_; lean_object* v___y_4208_; lean_object* v___y_4209_; lean_object* v___y_4210_; lean_object* v___y_4211_; lean_object* v___y_4212_; lean_object* v___y_4213_; lean_object* v___y_4216_; lean_object* v___y_4217_; lean_object* v___y_4218_; lean_object* v___y_4219_; uint8_t v___y_4220_; lean_object* v___y_4221_; lean_object* v___y_4222_; lean_object* v___y_4223_; lean_object* v___y_4224_; lean_object* v___y_4225_; uint8_t v___y_4226_; lean_object* v___y_4227_; lean_object* v___y_4228_; lean_object* v___y_4229_; lean_object* v___y_4232_; lean_object* v___y_4233_; lean_object* v___y_4234_; lean_object* v___y_4235_; uint8_t v___y_4236_; lean_object* v___y_4237_; lean_object* v___y_4238_; lean_object* v___y_4239_; lean_object* v___y_4240_; lean_object* v___y_4241_; uint8_t v___y_4242_; lean_object* v___y_4243_; lean_object* v___y_4244_; lean_object* v___y_4245_; lean_object* v___y_4248_; lean_object* v___y_4249_; lean_object* v___y_4250_; lean_object* v___y_4251_; uint8_t v___y_4252_; lean_object* v___y_4253_; lean_object* v___y_4254_; lean_object* v___y_4255_; lean_object* v___y_4256_; lean_object* v___y_4257_; lean_object* v___y_4258_; uint8_t v___y_4259_; lean_object* v___y_4260_; lean_object* v_size_4261_; uint8_t v_interpreted_4262_; uint8_t v_ctor_4263_; lean_object* v___y_4264_; lean_object* v___y_4268_; lean_object* v___y_4269_; lean_object* v___y_4270_; lean_object* v___y_4271_; uint8_t v___y_4272_; lean_object* v___y_4273_; lean_object* v___y_4274_; lean_object* v___y_4275_; lean_object* v___y_4276_; uint8_t v_ctor_4277_; lean_object* v___y_4278_; lean_object* v___y_4279_; uint8_t v___y_4280_; lean_object* v___y_4281_; lean_object* v___y_4282_; lean_object* v___y_4290_; lean_object* v___y_4291_; uint8_t v_valueInconsistency_4292_; uint8_t v_trueEqFalse_4293_; lean_object* v___y_4294_; lean_object* v___y_4295_; lean_object* v___y_4296_; lean_object* v___y_4297_; lean_object* v___y_4298_; lean_object* v___y_4299_; lean_object* v___y_4300_; lean_object* v___y_4301_; lean_object* v___y_4302_; lean_object* v___y_4303_; lean_object* v___y_4309_; lean_object* v___y_4310_; lean_object* v___y_4311_; lean_object* v___y_4312_; lean_object* v___y_4313_; lean_object* v___y_4314_; lean_object* v___y_4315_; lean_object* v___y_4316_; lean_object* v___y_4317_; lean_object* v___y_4318_; lean_object* v___y_4319_; lean_object* v___y_4320_; lean_object* v___y_4323_; lean_object* v___y_4324_; lean_object* v___y_4325_; lean_object* v___y_4326_; lean_object* v___y_4327_; lean_object* v___y_4328_; lean_object* v___y_4329_; lean_object* v___y_4330_; lean_object* v___y_4331_; lean_object* v___y_4332_; lean_object* v___y_4333_; lean_object* v___y_4334_; lean_object* v___y_4335_; lean_object* v___y_4336_; lean_object* v___y_4349_; lean_object* v___y_4350_; lean_object* v___y_4351_; lean_object* v___y_4352_; lean_object* v___y_4353_; lean_object* v___y_4354_; lean_object* v___y_4355_; lean_object* v___y_4356_; lean_object* v___y_4357_; lean_object* v___y_4358_; 
v_toCold_4100_ = lean_ctor_get(v_a_4083_, 0);
v_options_4101_ = lean_ctor_get(v_toCold_4100_, 2);
v_inheritedTraceOptions_4102_ = lean_ctor_get(v_toCold_4100_, 11);
v_hasTrace_4103_ = lean_ctor_get_uint8(v_options_4101_, sizeof(void*)*1);
v___x_4104_ = 1;
if (v_hasTrace_4103_ == 0)
{
v___y_4349_ = v_a_4075_;
v___y_4350_ = v_a_4076_;
v___y_4351_ = v_a_4077_;
v___y_4352_ = v_a_4078_;
v___y_4353_ = v_a_4079_;
v___y_4354_ = v_a_4080_;
v___y_4355_ = v_a_4081_;
v___y_4356_ = v_a_4082_;
v___y_4357_ = v_a_4083_;
v___y_4358_ = v_a_4084_;
goto v___jp_4348_;
}
else
{
lean_object* v___x_4392_; lean_object* v_____do__lift_4394_; lean_object* v___y_4395_; lean_object* v___y_4396_; lean_object* v___y_4397_; lean_object* v___y_4398_; lean_object* v___y_4399_; lean_object* v___y_4400_; lean_object* v___y_4401_; lean_object* v___y_4402_; lean_object* v___y_4403_; lean_object* v___y_4404_; lean_object* v___x_4407_; uint8_t v___x_4408_; 
v___x_4392_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3));
v___x_4407_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4);
v___x_4408_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4102_, v_options_4101_, v___x_4407_);
if (v___x_4408_ == 0)
{
v___y_4349_ = v_a_4075_;
v___y_4350_ = v_a_4076_;
v___y_4351_ = v_a_4077_;
v___y_4352_ = v_a_4078_;
v___y_4353_ = v_a_4079_;
v___y_4354_ = v_a_4080_;
v___y_4355_ = v_a_4081_;
v___y_4356_ = v_a_4082_;
v___y_4357_ = v_a_4083_;
v___y_4358_ = v_a_4084_;
goto v___jp_4348_;
}
else
{
lean_object* v___x_4409_; 
v___x_4409_ = l_Lean_Meta_Grind_updateLastTag(v_a_4075_, v_a_4076_, v_a_4077_, v_a_4078_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
if (lean_ptr_tag(v___x_4409_) == 0)
{
lean_dec_ref_known(v___x_4409_, 1);
if (v_isHEq_4074_ == 0)
{
lean_object* v___x_4410_; 
lean_inc_ref(v_rhs_4072_);
lean_inc_ref(v_lhs_4071_);
v___x_4410_ = l_Lean_Meta_mkEq(v_lhs_4071_, v_rhs_4072_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
if (lean_ptr_tag(v___x_4410_) == 0)
{
lean_object* v_a_4411_; 
v_a_4411_ = lean_ctor_get(v___x_4410_, 0);
lean_inc(v_a_4411_);
lean_dec_ref_known(v___x_4410_, 1);
v_____do__lift_4394_ = v_a_4411_;
v___y_4395_ = v_a_4075_;
v___y_4396_ = v_a_4076_;
v___y_4397_ = v_a_4077_;
v___y_4398_ = v_a_4078_;
v___y_4399_ = v_a_4079_;
v___y_4400_ = v_a_4080_;
v___y_4401_ = v_a_4081_;
v___y_4402_ = v_a_4082_;
v___y_4403_ = v_a_4083_;
v___y_4404_ = v_a_4084_;
goto v___jp_4393_;
}
else
{
lean_object* v_a_4412_; lean_object* v___x_4414_; uint8_t v_isShared_4415_; uint8_t v_isSharedCheck_4419_; 
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
v_a_4412_ = lean_ctor_get(v___x_4410_, 0);
v_isSharedCheck_4419_ = !lean_is_exclusive(v___x_4410_);
if (v_isSharedCheck_4419_ == 0)
{
v___x_4414_ = v___x_4410_;
v_isShared_4415_ = v_isSharedCheck_4419_;
goto v_resetjp_4413_;
}
else
{
lean_inc(v_a_4412_);
lean_dec(v___x_4410_);
v___x_4414_ = lean_box(0);
v_isShared_4415_ = v_isSharedCheck_4419_;
goto v_resetjp_4413_;
}
v_resetjp_4413_:
{
lean_object* v___x_4417_; 
if (v_isShared_4415_ == 0)
{
v___x_4417_ = v___x_4414_;
goto v_reusejp_4416_;
}
else
{
lean_object* v_reuseFailAlloc_4418_; 
v_reuseFailAlloc_4418_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4418_, 0, v_a_4412_);
v___x_4417_ = v_reuseFailAlloc_4418_;
goto v_reusejp_4416_;
}
v_reusejp_4416_:
{
return v___x_4417_;
}
}
}
}
else
{
lean_object* v___x_4420_; 
lean_inc_ref(v_rhs_4072_);
lean_inc_ref(v_lhs_4071_);
v___x_4420_ = l_Lean_Meta_mkHEq(v_lhs_4071_, v_rhs_4072_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
if (lean_ptr_tag(v___x_4420_) == 0)
{
lean_object* v_a_4421_; 
v_a_4421_ = lean_ctor_get(v___x_4420_, 0);
lean_inc(v_a_4421_);
lean_dec_ref_known(v___x_4420_, 1);
v_____do__lift_4394_ = v_a_4421_;
v___y_4395_ = v_a_4075_;
v___y_4396_ = v_a_4076_;
v___y_4397_ = v_a_4077_;
v___y_4398_ = v_a_4078_;
v___y_4399_ = v_a_4079_;
v___y_4400_ = v_a_4080_;
v___y_4401_ = v_a_4081_;
v___y_4402_ = v_a_4082_;
v___y_4403_ = v_a_4083_;
v___y_4404_ = v_a_4084_;
goto v___jp_4393_;
}
else
{
lean_object* v_a_4422_; lean_object* v___x_4424_; uint8_t v_isShared_4425_; uint8_t v_isSharedCheck_4429_; 
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
v_a_4422_ = lean_ctor_get(v___x_4420_, 0);
v_isSharedCheck_4429_ = !lean_is_exclusive(v___x_4420_);
if (v_isSharedCheck_4429_ == 0)
{
v___x_4424_ = v___x_4420_;
v_isShared_4425_ = v_isSharedCheck_4429_;
goto v_resetjp_4423_;
}
else
{
lean_inc(v_a_4422_);
lean_dec(v___x_4420_);
v___x_4424_ = lean_box(0);
v_isShared_4425_ = v_isSharedCheck_4429_;
goto v_resetjp_4423_;
}
v_resetjp_4423_:
{
lean_object* v___x_4427_; 
if (v_isShared_4425_ == 0)
{
v___x_4427_ = v___x_4424_;
goto v_reusejp_4426_;
}
else
{
lean_object* v_reuseFailAlloc_4428_; 
v_reuseFailAlloc_4428_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4428_, 0, v_a_4422_);
v___x_4427_ = v_reuseFailAlloc_4428_;
goto v_reusejp_4426_;
}
v_reusejp_4426_:
{
return v___x_4427_;
}
}
}
}
}
else
{
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
return v___x_4409_;
}
}
v___jp_4393_:
{
lean_object* v___x_4405_; lean_object* v___x_4406_; 
v___x_4405_ = l_Lean_MessageData_ofExpr(v_____do__lift_4394_);
v___x_4406_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_4392_, v___x_4405_, v___y_4401_, v___y_4402_, v___y_4403_, v___y_4404_);
if (lean_ptr_tag(v___x_4406_) == 0)
{
lean_dec_ref_known(v___x_4406_, 1);
v___y_4349_ = v___y_4395_;
v___y_4350_ = v___y_4396_;
v___y_4351_ = v___y_4397_;
v___y_4352_ = v___y_4398_;
v___y_4353_ = v___y_4399_;
v___y_4354_ = v___y_4400_;
v___y_4355_ = v___y_4401_;
v___y_4356_ = v___y_4402_;
v___y_4357_ = v___y_4403_;
v___y_4358_ = v___y_4404_;
goto v___jp_4348_;
}
else
{
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
return v___x_4406_;
}
}
}
v___jp_4105_:
{
lean_object* v_toCold_4116_; lean_object* v_options_4117_; uint8_t v_hasTrace_4118_; 
v_toCold_4116_ = lean_ctor_get(v___y_4114_, 0);
v_options_4117_ = lean_ctor_get(v_toCold_4116_, 2);
v_hasTrace_4118_ = lean_ctor_get_uint8(v_options_4117_, sizeof(void*)*1);
if (v_hasTrace_4118_ == 0)
{
lean_object* v___x_4119_; 
v___x_4119_ = l_Lean_Meta_Grind_checkInvariants(v___x_4099_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_);
return v___x_4119_;
}
else
{
lean_object* v_inheritedTraceOptions_4120_; lean_object* v___x_4121_; lean_object* v___x_4122_; uint8_t v___x_4123_; 
v_inheritedTraceOptions_4120_ = lean_ctor_get(v_toCold_4116_, 11);
v___x_4121_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_4122_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_4123_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4120_, v_options_4117_, v___x_4122_);
if (v___x_4123_ == 0)
{
lean_object* v___x_4124_; 
v___x_4124_ = l_Lean_Meta_Grind_checkInvariants(v___x_4099_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_);
return v___x_4124_;
}
else
{
lean_object* v___x_4125_; 
v___x_4125_ = l_Lean_Meta_Grind_updateLastTag(v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_);
if (lean_ptr_tag(v___x_4125_) == 0)
{
lean_object* v___x_4126_; lean_object* v___x_4127_; 
lean_dec_ref_known(v___x_4125_, 1);
v___x_4126_ = lean_st_ref_get(v___y_4106_);
v___x_4127_ = l_Lean_Meta_Grind_Goal_ppState(v___x_4126_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_);
if (lean_ptr_tag(v___x_4127_) == 0)
{
lean_object* v_a_4128_; lean_object* v___x_4129_; lean_object* v___x_4130_; lean_object* v___x_4131_; 
v_a_4128_ = lean_ctor_get(v___x_4127_, 0);
lean_inc(v_a_4128_);
lean_dec_ref_known(v___x_4127_, 1);
v___x_4129_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1);
v___x_4130_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4130_, 0, v___x_4129_);
lean_ctor_set(v___x_4130_, 1, v_a_4128_);
v___x_4131_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_4121_, v___x_4130_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_);
if (lean_ptr_tag(v___x_4131_) == 0)
{
lean_object* v___x_4132_; 
lean_dec_ref_known(v___x_4131_, 1);
v___x_4132_ = l_Lean_Meta_Grind_checkInvariants(v___x_4099_, v___y_4106_, v___y_4107_, v___y_4108_, v___y_4109_, v___y_4110_, v___y_4111_, v___y_4112_, v___y_4113_, v___y_4114_, v___y_4115_);
return v___x_4132_;
}
else
{
return v___x_4131_;
}
}
else
{
lean_object* v_a_4133_; lean_object* v___x_4135_; uint8_t v_isShared_4136_; uint8_t v_isSharedCheck_4140_; 
v_a_4133_ = lean_ctor_get(v___x_4127_, 0);
v_isSharedCheck_4140_ = !lean_is_exclusive(v___x_4127_);
if (v_isSharedCheck_4140_ == 0)
{
v___x_4135_ = v___x_4127_;
v_isShared_4136_ = v_isSharedCheck_4140_;
goto v_resetjp_4134_;
}
else
{
lean_inc(v_a_4133_);
lean_dec(v___x_4127_);
v___x_4135_ = lean_box(0);
v_isShared_4136_ = v_isSharedCheck_4140_;
goto v_resetjp_4134_;
}
v_resetjp_4134_:
{
lean_object* v___x_4138_; 
if (v_isShared_4136_ == 0)
{
v___x_4138_ = v___x_4135_;
goto v_reusejp_4137_;
}
else
{
lean_object* v_reuseFailAlloc_4139_; 
v_reuseFailAlloc_4139_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4139_, 0, v_a_4133_);
v___x_4138_ = v_reuseFailAlloc_4139_;
goto v_reusejp_4137_;
}
v_reusejp_4137_:
{
return v___x_4138_;
}
}
}
}
else
{
return v___x_4125_;
}
}
}
}
v___jp_4141_:
{
lean_object* v___x_4155_; 
v___x_4155_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_4145_);
if (lean_ptr_tag(v___x_4155_) == 0)
{
lean_object* v_a_4156_; uint8_t v___x_4157_; 
v_a_4156_ = lean_ctor_get(v___x_4155_, 0);
lean_inc(v_a_4156_);
lean_dec_ref_known(v___x_4155_, 1);
v___x_4157_ = lean_unbox(v_a_4156_);
lean_dec(v_a_4156_);
if (v___x_4157_ == 0)
{
if (v___y_4142_ == 0)
{
lean_dec_ref(v___y_4144_);
lean_dec_ref(v___y_4143_);
v___y_4106_ = v___y_4145_;
v___y_4107_ = v___y_4146_;
v___y_4108_ = v___y_4147_;
v___y_4109_ = v___y_4148_;
v___y_4110_ = v___y_4149_;
v___y_4111_ = v___y_4150_;
v___y_4112_ = v___y_4151_;
v___y_4113_ = v___y_4152_;
v___y_4114_ = v___y_4153_;
v___y_4115_ = v___y_4154_;
goto v___jp_4105_;
}
else
{
lean_object* v_self_4158_; lean_object* v_self_4159_; lean_object* v___x_4160_; 
v_self_4158_ = lean_ctor_get(v___y_4143_, 0);
lean_inc_ref(v_self_4158_);
lean_dec_ref(v___y_4143_);
v_self_4159_ = lean_ctor_get(v___y_4144_, 0);
lean_inc_ref(v_self_4159_);
lean_dec_ref(v___y_4144_);
v___x_4160_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(v_self_4158_, v_self_4159_, v___y_4145_, v___y_4146_, v___y_4147_, v___y_4148_, v___y_4149_, v___y_4150_, v___y_4151_, v___y_4152_, v___y_4153_, v___y_4154_);
if (lean_ptr_tag(v___x_4160_) == 0)
{
lean_dec_ref_known(v___x_4160_, 1);
v___y_4106_ = v___y_4145_;
v___y_4107_ = v___y_4146_;
v___y_4108_ = v___y_4147_;
v___y_4109_ = v___y_4148_;
v___y_4110_ = v___y_4149_;
v___y_4111_ = v___y_4150_;
v___y_4112_ = v___y_4151_;
v___y_4113_ = v___y_4152_;
v___y_4114_ = v___y_4153_;
v___y_4115_ = v___y_4154_;
goto v___jp_4105_;
}
else
{
return v___x_4160_;
}
}
}
else
{
lean_dec_ref(v___y_4144_);
lean_dec_ref(v___y_4143_);
v___y_4106_ = v___y_4145_;
v___y_4107_ = v___y_4146_;
v___y_4108_ = v___y_4147_;
v___y_4109_ = v___y_4148_;
v___y_4110_ = v___y_4149_;
v___y_4111_ = v___y_4150_;
v___y_4112_ = v___y_4151_;
v___y_4113_ = v___y_4152_;
v___y_4114_ = v___y_4153_;
v___y_4115_ = v___y_4154_;
goto v___jp_4105_;
}
}
else
{
lean_object* v_a_4161_; lean_object* v___x_4163_; uint8_t v_isShared_4164_; uint8_t v_isSharedCheck_4168_; 
lean_dec_ref(v___y_4144_);
lean_dec_ref(v___y_4143_);
v_a_4161_ = lean_ctor_get(v___x_4155_, 0);
v_isSharedCheck_4168_ = !lean_is_exclusive(v___x_4155_);
if (v_isSharedCheck_4168_ == 0)
{
v___x_4163_ = v___x_4155_;
v_isShared_4164_ = v_isSharedCheck_4168_;
goto v_resetjp_4162_;
}
else
{
lean_inc(v_a_4161_);
lean_dec(v___x_4155_);
v___x_4163_ = lean_box(0);
v_isShared_4164_ = v_isSharedCheck_4168_;
goto v_resetjp_4162_;
}
v_resetjp_4162_:
{
lean_object* v___x_4166_; 
if (v_isShared_4164_ == 0)
{
v___x_4166_ = v___x_4163_;
goto v_reusejp_4165_;
}
else
{
lean_object* v_reuseFailAlloc_4167_; 
v_reuseFailAlloc_4167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4167_, 0, v_a_4161_);
v___x_4166_ = v_reuseFailAlloc_4167_;
goto v_reusejp_4165_;
}
v_reusejp_4165_:
{
return v___x_4166_;
}
}
}
}
v___jp_4169_:
{
lean_object* v___x_4183_; 
v___x_4183_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_4173_);
if (lean_ptr_tag(v___x_4183_) == 0)
{
lean_object* v_a_4184_; uint8_t v___x_4185_; 
v_a_4184_ = lean_ctor_get(v___x_4183_, 0);
lean_inc(v_a_4184_);
lean_dec_ref_known(v___x_4183_, 1);
v___x_4185_ = lean_unbox(v_a_4184_);
lean_dec(v_a_4184_);
if (v___x_4185_ == 0)
{
uint8_t v_ctor_4186_; 
v_ctor_4186_ = lean_ctor_get_uint8(v___y_4171_, sizeof(void*)*12 + 2);
if (v_ctor_4186_ == 0)
{
v___y_4142_ = v___y_4170_;
v___y_4143_ = v___y_4171_;
v___y_4144_ = v___y_4172_;
v___y_4145_ = v___y_4173_;
v___y_4146_ = v___y_4174_;
v___y_4147_ = v___y_4175_;
v___y_4148_ = v___y_4176_;
v___y_4149_ = v___y_4177_;
v___y_4150_ = v___y_4178_;
v___y_4151_ = v___y_4179_;
v___y_4152_ = v___y_4180_;
v___y_4153_ = v___y_4181_;
v___y_4154_ = v___y_4182_;
goto v___jp_4141_;
}
else
{
uint8_t v_ctor_4187_; 
v_ctor_4187_ = lean_ctor_get_uint8(v___y_4172_, sizeof(void*)*12 + 2);
if (v_ctor_4187_ == 0)
{
v___y_4142_ = v___y_4170_;
v___y_4143_ = v___y_4171_;
v___y_4144_ = v___y_4172_;
v___y_4145_ = v___y_4173_;
v___y_4146_ = v___y_4174_;
v___y_4147_ = v___y_4175_;
v___y_4148_ = v___y_4176_;
v___y_4149_ = v___y_4177_;
v___y_4150_ = v___y_4178_;
v___y_4151_ = v___y_4179_;
v___y_4152_ = v___y_4180_;
v___y_4153_ = v___y_4181_;
v___y_4154_ = v___y_4182_;
goto v___jp_4141_;
}
else
{
lean_object* v_self_4188_; lean_object* v_self_4189_; lean_object* v___x_4190_; 
v_self_4188_ = lean_ctor_get(v___y_4171_, 0);
v_self_4189_ = lean_ctor_get(v___y_4172_, 0);
lean_inc_ref(v_self_4189_);
lean_inc_ref(v_self_4188_);
v___x_4190_ = l_Lean_Meta_Grind_propagateCtor(v_self_4188_, v_self_4189_, v___y_4173_, v___y_4174_, v___y_4175_, v___y_4176_, v___y_4177_, v___y_4178_, v___y_4179_, v___y_4180_, v___y_4181_, v___y_4182_);
if (lean_ptr_tag(v___x_4190_) == 0)
{
lean_dec_ref_known(v___x_4190_, 1);
v___y_4142_ = v___y_4170_;
v___y_4143_ = v___y_4171_;
v___y_4144_ = v___y_4172_;
v___y_4145_ = v___y_4173_;
v___y_4146_ = v___y_4174_;
v___y_4147_ = v___y_4175_;
v___y_4148_ = v___y_4176_;
v___y_4149_ = v___y_4177_;
v___y_4150_ = v___y_4178_;
v___y_4151_ = v___y_4179_;
v___y_4152_ = v___y_4180_;
v___y_4153_ = v___y_4181_;
v___y_4154_ = v___y_4182_;
goto v___jp_4141_;
}
else
{
lean_dec_ref(v___y_4172_);
lean_dec_ref(v___y_4171_);
return v___x_4190_;
}
}
}
}
else
{
v___y_4142_ = v___y_4170_;
v___y_4143_ = v___y_4171_;
v___y_4144_ = v___y_4172_;
v___y_4145_ = v___y_4173_;
v___y_4146_ = v___y_4174_;
v___y_4147_ = v___y_4175_;
v___y_4148_ = v___y_4176_;
v___y_4149_ = v___y_4177_;
v___y_4150_ = v___y_4178_;
v___y_4151_ = v___y_4179_;
v___y_4152_ = v___y_4180_;
v___y_4153_ = v___y_4181_;
v___y_4154_ = v___y_4182_;
goto v___jp_4141_;
}
}
else
{
lean_object* v_a_4191_; lean_object* v___x_4193_; uint8_t v_isShared_4194_; uint8_t v_isSharedCheck_4198_; 
lean_dec_ref(v___y_4172_);
lean_dec_ref(v___y_4171_);
v_a_4191_ = lean_ctor_get(v___x_4183_, 0);
v_isSharedCheck_4198_ = !lean_is_exclusive(v___x_4183_);
if (v_isSharedCheck_4198_ == 0)
{
v___x_4193_ = v___x_4183_;
v_isShared_4194_ = v_isSharedCheck_4198_;
goto v_resetjp_4192_;
}
else
{
lean_inc(v_a_4191_);
lean_dec(v___x_4183_);
v___x_4193_ = lean_box(0);
v_isShared_4194_ = v_isSharedCheck_4198_;
goto v_resetjp_4192_;
}
v_resetjp_4192_:
{
lean_object* v___x_4196_; 
if (v_isShared_4194_ == 0)
{
v___x_4196_ = v___x_4193_;
goto v_reusejp_4195_;
}
else
{
lean_object* v_reuseFailAlloc_4197_; 
v_reuseFailAlloc_4197_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4197_, 0, v_a_4191_);
v___x_4196_ = v_reuseFailAlloc_4197_;
goto v_reusejp_4195_;
}
v_reusejp_4195_:
{
return v___x_4196_;
}
}
}
}
v___jp_4199_:
{
if (v___y_4202_ == 0)
{
v___y_4170_ = v___y_4200_;
v___y_4171_ = v___y_4201_;
v___y_4172_ = v___y_4203_;
v___y_4173_ = v___y_4204_;
v___y_4174_ = v___y_4205_;
v___y_4175_ = v___y_4206_;
v___y_4176_ = v___y_4207_;
v___y_4177_ = v___y_4208_;
v___y_4178_ = v___y_4209_;
v___y_4179_ = v___y_4210_;
v___y_4180_ = v___y_4211_;
v___y_4181_ = v___y_4212_;
v___y_4182_ = v___y_4213_;
goto v___jp_4169_;
}
else
{
lean_object* v___x_4214_; 
v___x_4214_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(v___y_4204_, v___y_4205_, v___y_4206_, v___y_4207_, v___y_4208_, v___y_4209_, v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_);
if (lean_ptr_tag(v___x_4214_) == 0)
{
lean_dec_ref_known(v___x_4214_, 1);
v___y_4170_ = v___y_4200_;
v___y_4171_ = v___y_4201_;
v___y_4172_ = v___y_4203_;
v___y_4173_ = v___y_4204_;
v___y_4174_ = v___y_4205_;
v___y_4175_ = v___y_4206_;
v___y_4176_ = v___y_4207_;
v___y_4177_ = v___y_4208_;
v___y_4178_ = v___y_4209_;
v___y_4179_ = v___y_4210_;
v___y_4180_ = v___y_4211_;
v___y_4181_ = v___y_4212_;
v___y_4182_ = v___y_4213_;
goto v___jp_4169_;
}
else
{
lean_dec_ref(v___y_4203_);
lean_dec_ref(v___y_4201_);
return v___x_4214_;
}
}
}
v___jp_4215_:
{
lean_object* v___x_4230_; 
lean_inc_ref(v___y_4224_);
lean_inc_ref(v___y_4228_);
v___x_4230_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_4073_, v_isHEq_4074_, v_rhs_4072_, v_lhs_4071_, v_a_4094_, v_a_4091_, v___y_4228_, v___y_4224_, v___x_4104_, v___y_4216_, v___y_4225_, v___y_4227_, v___y_4229_, v___y_4222_, v___y_4221_, v___y_4223_, v___y_4217_, v___y_4218_, v___y_4219_);
if (lean_ptr_tag(v___x_4230_) == 0)
{
lean_dec_ref_known(v___x_4230_, 1);
v___y_4200_ = v___y_4220_;
v___y_4201_ = v___y_4224_;
v___y_4202_ = v___y_4226_;
v___y_4203_ = v___y_4228_;
v___y_4204_ = v___y_4216_;
v___y_4205_ = v___y_4225_;
v___y_4206_ = v___y_4227_;
v___y_4207_ = v___y_4229_;
v___y_4208_ = v___y_4222_;
v___y_4209_ = v___y_4221_;
v___y_4210_ = v___y_4223_;
v___y_4211_ = v___y_4217_;
v___y_4212_ = v___y_4218_;
v___y_4213_ = v___y_4219_;
goto v___jp_4199_;
}
else
{
lean_dec_ref(v___y_4228_);
lean_dec_ref(v___y_4224_);
return v___x_4230_;
}
}
v___jp_4231_:
{
lean_object* v___x_4246_; 
lean_inc_ref(v___y_4244_);
lean_inc_ref(v___y_4240_);
v___x_4246_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_4073_, v_isHEq_4074_, v_lhs_4071_, v_rhs_4072_, v_a_4091_, v_a_4094_, v___y_4240_, v___y_4244_, v___x_4099_, v___y_4232_, v___y_4241_, v___y_4243_, v___y_4245_, v___y_4238_, v___y_4237_, v___y_4239_, v___y_4233_, v___y_4234_, v___y_4235_);
if (lean_ptr_tag(v___x_4246_) == 0)
{
lean_dec_ref_known(v___x_4246_, 1);
v___y_4200_ = v___y_4236_;
v___y_4201_ = v___y_4240_;
v___y_4202_ = v___y_4242_;
v___y_4203_ = v___y_4244_;
v___y_4204_ = v___y_4232_;
v___y_4205_ = v___y_4241_;
v___y_4206_ = v___y_4243_;
v___y_4207_ = v___y_4245_;
v___y_4208_ = v___y_4238_;
v___y_4209_ = v___y_4237_;
v___y_4210_ = v___y_4239_;
v___y_4211_ = v___y_4233_;
v___y_4212_ = v___y_4234_;
v___y_4213_ = v___y_4235_;
goto v___jp_4199_;
}
else
{
lean_dec_ref(v___y_4244_);
lean_dec_ref(v___y_4240_);
return v___x_4246_;
}
}
v___jp_4247_:
{
lean_object* v_size_4265_; uint8_t v___x_4266_; 
v_size_4265_ = lean_ctor_get(v___y_4256_, 6);
v___x_4266_ = lean_nat_dec_lt(v_size_4261_, v_size_4265_);
lean_dec(v_size_4261_);
if (v___x_4266_ == 0)
{
v___y_4232_ = v___y_4248_;
v___y_4233_ = v___y_4249_;
v___y_4234_ = v___y_4250_;
v___y_4235_ = v___y_4251_;
v___y_4236_ = v___y_4252_;
v___y_4237_ = v___y_4253_;
v___y_4238_ = v___y_4254_;
v___y_4239_ = v___y_4255_;
v___y_4240_ = v___y_4256_;
v___y_4241_ = v___y_4257_;
v___y_4242_ = v___y_4259_;
v___y_4243_ = v___y_4258_;
v___y_4244_ = v___y_4260_;
v___y_4245_ = v___y_4264_;
goto v___jp_4231_;
}
else
{
if (v_interpreted_4262_ == 0)
{
if (v_ctor_4263_ == 0)
{
v___y_4216_ = v___y_4248_;
v___y_4217_ = v___y_4249_;
v___y_4218_ = v___y_4250_;
v___y_4219_ = v___y_4251_;
v___y_4220_ = v___y_4252_;
v___y_4221_ = v___y_4253_;
v___y_4222_ = v___y_4254_;
v___y_4223_ = v___y_4255_;
v___y_4224_ = v___y_4256_;
v___y_4225_ = v___y_4257_;
v___y_4226_ = v___y_4259_;
v___y_4227_ = v___y_4258_;
v___y_4228_ = v___y_4260_;
v___y_4229_ = v___y_4264_;
goto v___jp_4215_;
}
else
{
v___y_4232_ = v___y_4248_;
v___y_4233_ = v___y_4249_;
v___y_4234_ = v___y_4250_;
v___y_4235_ = v___y_4251_;
v___y_4236_ = v___y_4252_;
v___y_4237_ = v___y_4253_;
v___y_4238_ = v___y_4254_;
v___y_4239_ = v___y_4255_;
v___y_4240_ = v___y_4256_;
v___y_4241_ = v___y_4257_;
v___y_4242_ = v___y_4259_;
v___y_4243_ = v___y_4258_;
v___y_4244_ = v___y_4260_;
v___y_4245_ = v___y_4264_;
goto v___jp_4231_;
}
}
else
{
v___y_4232_ = v___y_4248_;
v___y_4233_ = v___y_4249_;
v___y_4234_ = v___y_4250_;
v___y_4235_ = v___y_4251_;
v___y_4236_ = v___y_4252_;
v___y_4237_ = v___y_4253_;
v___y_4238_ = v___y_4254_;
v___y_4239_ = v___y_4255_;
v___y_4240_ = v___y_4256_;
v___y_4241_ = v___y_4257_;
v___y_4242_ = v___y_4259_;
v___y_4243_ = v___y_4258_;
v___y_4244_ = v___y_4260_;
v___y_4245_ = v___y_4264_;
goto v___jp_4231_;
}
}
}
v___jp_4267_:
{
if (v_ctor_4277_ == 0)
{
lean_object* v_size_4283_; uint8_t v_interpreted_4284_; uint8_t v_ctor_4285_; 
v_size_4283_ = lean_ctor_get(v___y_4281_, 6);
lean_inc(v_size_4283_);
v_interpreted_4284_ = lean_ctor_get_uint8(v___y_4281_, sizeof(void*)*12 + 1);
v_ctor_4285_ = lean_ctor_get_uint8(v___y_4281_, sizeof(void*)*12 + 2);
v___y_4248_ = v___y_4268_;
v___y_4249_ = v___y_4269_;
v___y_4250_ = v___y_4270_;
v___y_4251_ = v___y_4271_;
v___y_4252_ = v___y_4272_;
v___y_4253_ = v___y_4273_;
v___y_4254_ = v___y_4274_;
v___y_4255_ = v___y_4275_;
v___y_4256_ = v___y_4276_;
v___y_4257_ = v___y_4278_;
v___y_4258_ = v___y_4279_;
v___y_4259_ = v___y_4280_;
v___y_4260_ = v___y_4281_;
v_size_4261_ = v_size_4283_;
v_interpreted_4262_ = v_interpreted_4284_;
v_ctor_4263_ = v_ctor_4285_;
v___y_4264_ = v___y_4282_;
goto v___jp_4247_;
}
else
{
uint8_t v_ctor_4286_; 
v_ctor_4286_ = lean_ctor_get_uint8(v___y_4281_, sizeof(void*)*12 + 2);
if (v_ctor_4286_ == 0)
{
v___y_4216_ = v___y_4268_;
v___y_4217_ = v___y_4269_;
v___y_4218_ = v___y_4270_;
v___y_4219_ = v___y_4271_;
v___y_4220_ = v___y_4272_;
v___y_4221_ = v___y_4273_;
v___y_4222_ = v___y_4274_;
v___y_4223_ = v___y_4275_;
v___y_4224_ = v___y_4276_;
v___y_4225_ = v___y_4278_;
v___y_4226_ = v___y_4280_;
v___y_4227_ = v___y_4279_;
v___y_4228_ = v___y_4281_;
v___y_4229_ = v___y_4282_;
goto v___jp_4215_;
}
else
{
lean_object* v_size_4287_; uint8_t v_interpreted_4288_; 
v_size_4287_ = lean_ctor_get(v___y_4281_, 6);
lean_inc(v_size_4287_);
v_interpreted_4288_ = lean_ctor_get_uint8(v___y_4281_, sizeof(void*)*12 + 1);
v___y_4248_ = v___y_4268_;
v___y_4249_ = v___y_4269_;
v___y_4250_ = v___y_4270_;
v___y_4251_ = v___y_4271_;
v___y_4252_ = v___y_4272_;
v___y_4253_ = v___y_4273_;
v___y_4254_ = v___y_4274_;
v___y_4255_ = v___y_4275_;
v___y_4256_ = v___y_4276_;
v___y_4257_ = v___y_4278_;
v___y_4258_ = v___y_4279_;
v___y_4259_ = v___y_4280_;
v___y_4260_ = v___y_4281_;
v_size_4261_ = v_size_4287_;
v_interpreted_4262_ = v_interpreted_4288_;
v_ctor_4263_ = v_ctor_4286_;
v___y_4264_ = v___y_4282_;
goto v___jp_4247_;
}
}
}
v___jp_4289_:
{
uint8_t v_interpreted_4304_; 
v_interpreted_4304_ = lean_ctor_get_uint8(v___y_4290_, sizeof(void*)*12 + 1);
if (v_interpreted_4304_ == 0)
{
uint8_t v_ctor_4305_; 
v_ctor_4305_ = lean_ctor_get_uint8(v___y_4290_, sizeof(void*)*12 + 2);
v___y_4268_ = v___y_4294_;
v___y_4269_ = v___y_4301_;
v___y_4270_ = v___y_4302_;
v___y_4271_ = v___y_4303_;
v___y_4272_ = v_valueInconsistency_4292_;
v___y_4273_ = v___y_4299_;
v___y_4274_ = v___y_4298_;
v___y_4275_ = v___y_4300_;
v___y_4276_ = v___y_4290_;
v_ctor_4277_ = v_ctor_4305_;
v___y_4278_ = v___y_4295_;
v___y_4279_ = v___y_4296_;
v___y_4280_ = v_trueEqFalse_4293_;
v___y_4281_ = v___y_4291_;
v___y_4282_ = v___y_4297_;
goto v___jp_4267_;
}
else
{
uint8_t v_interpreted_4306_; 
v_interpreted_4306_ = lean_ctor_get_uint8(v___y_4291_, sizeof(void*)*12 + 1);
if (v_interpreted_4306_ == 0)
{
v___y_4216_ = v___y_4294_;
v___y_4217_ = v___y_4301_;
v___y_4218_ = v___y_4302_;
v___y_4219_ = v___y_4303_;
v___y_4220_ = v_valueInconsistency_4292_;
v___y_4221_ = v___y_4299_;
v___y_4222_ = v___y_4298_;
v___y_4223_ = v___y_4300_;
v___y_4224_ = v___y_4290_;
v___y_4225_ = v___y_4295_;
v___y_4226_ = v_trueEqFalse_4293_;
v___y_4227_ = v___y_4296_;
v___y_4228_ = v___y_4291_;
v___y_4229_ = v___y_4297_;
goto v___jp_4215_;
}
else
{
uint8_t v_ctor_4307_; 
v_ctor_4307_ = lean_ctor_get_uint8(v___y_4290_, sizeof(void*)*12 + 2);
v___y_4268_ = v___y_4294_;
v___y_4269_ = v___y_4301_;
v___y_4270_ = v___y_4302_;
v___y_4271_ = v___y_4303_;
v___y_4272_ = v_valueInconsistency_4292_;
v___y_4273_ = v___y_4299_;
v___y_4274_ = v___y_4298_;
v___y_4275_ = v___y_4300_;
v___y_4276_ = v___y_4290_;
v_ctor_4277_ = v_ctor_4307_;
v___y_4278_ = v___y_4295_;
v___y_4279_ = v___y_4296_;
v___y_4280_ = v_trueEqFalse_4293_;
v___y_4281_ = v___y_4291_;
v___y_4282_ = v___y_4297_;
goto v___jp_4267_;
}
}
}
v___jp_4308_:
{
lean_object* v___x_4321_; 
v___x_4321_ = l_Lean_Meta_Grind_markAsInconsistent___redArg(v___y_4310_, v___y_4317_, v___y_4309_, v___y_4313_, v___y_4316_);
if (lean_ptr_tag(v___x_4321_) == 0)
{
lean_dec_ref_known(v___x_4321_, 1);
v___y_4290_ = v___y_4315_;
v___y_4291_ = v___y_4319_;
v_valueInconsistency_4292_ = v___x_4099_;
v_trueEqFalse_4293_ = v___x_4104_;
v___y_4294_ = v___y_4310_;
v___y_4295_ = v___y_4318_;
v___y_4296_ = v___y_4312_;
v___y_4297_ = v___y_4311_;
v___y_4298_ = v___y_4320_;
v___y_4299_ = v___y_4314_;
v___y_4300_ = v___y_4317_;
v___y_4301_ = v___y_4309_;
v___y_4302_ = v___y_4313_;
v___y_4303_ = v___y_4316_;
goto v___jp_4289_;
}
else
{
lean_dec_ref(v___y_4319_);
lean_dec_ref(v___y_4315_);
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
return v___x_4321_;
}
}
v___jp_4322_:
{
lean_object* v___x_4337_; 
v___x_4337_ = l_Lean_Meta_Grind_hasSameType(v___y_4327_, v___y_4330_, v___y_4333_, v___y_4323_, v___y_4328_, v___y_4332_);
if (lean_ptr_tag(v___x_4337_) == 0)
{
lean_object* v_a_4338_; uint8_t v___x_4339_; 
v_a_4338_ = lean_ctor_get(v___x_4337_, 0);
lean_inc(v_a_4338_);
lean_dec_ref_known(v___x_4337_, 1);
v___x_4339_ = lean_unbox(v_a_4338_);
lean_dec(v_a_4338_);
if (v___x_4339_ == 0)
{
v___y_4290_ = v___y_4331_;
v___y_4291_ = v___y_4335_;
v_valueInconsistency_4292_ = v___x_4099_;
v_trueEqFalse_4293_ = v___x_4099_;
v___y_4294_ = v___y_4324_;
v___y_4295_ = v___y_4334_;
v___y_4296_ = v___y_4326_;
v___y_4297_ = v___y_4325_;
v___y_4298_ = v___y_4336_;
v___y_4299_ = v___y_4329_;
v___y_4300_ = v___y_4333_;
v___y_4301_ = v___y_4323_;
v___y_4302_ = v___y_4328_;
v___y_4303_ = v___y_4332_;
goto v___jp_4289_;
}
else
{
v___y_4290_ = v___y_4331_;
v___y_4291_ = v___y_4335_;
v_valueInconsistency_4292_ = v___x_4104_;
v_trueEqFalse_4293_ = v___x_4099_;
v___y_4294_ = v___y_4324_;
v___y_4295_ = v___y_4334_;
v___y_4296_ = v___y_4326_;
v___y_4297_ = v___y_4325_;
v___y_4298_ = v___y_4336_;
v___y_4299_ = v___y_4329_;
v___y_4300_ = v___y_4333_;
v___y_4301_ = v___y_4323_;
v___y_4302_ = v___y_4328_;
v___y_4303_ = v___y_4332_;
goto v___jp_4289_;
}
}
else
{
lean_object* v_a_4340_; lean_object* v___x_4342_; uint8_t v_isShared_4343_; uint8_t v_isSharedCheck_4347_; 
lean_dec_ref(v___y_4335_);
lean_dec_ref(v___y_4331_);
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
v_a_4340_ = lean_ctor_get(v___x_4337_, 0);
v_isSharedCheck_4347_ = !lean_is_exclusive(v___x_4337_);
if (v_isSharedCheck_4347_ == 0)
{
v___x_4342_ = v___x_4337_;
v_isShared_4343_ = v_isSharedCheck_4347_;
goto v_resetjp_4341_;
}
else
{
lean_inc(v_a_4340_);
lean_dec(v___x_4337_);
v___x_4342_ = lean_box(0);
v_isShared_4343_ = v_isSharedCheck_4347_;
goto v_resetjp_4341_;
}
v_resetjp_4341_:
{
lean_object* v___x_4345_; 
if (v_isShared_4343_ == 0)
{
v___x_4345_ = v___x_4342_;
goto v_reusejp_4344_;
}
else
{
lean_object* v_reuseFailAlloc_4346_; 
v_reuseFailAlloc_4346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4346_, 0, v_a_4340_);
v___x_4345_ = v_reuseFailAlloc_4346_;
goto v_reusejp_4344_;
}
v_reusejp_4344_:
{
return v___x_4345_;
}
}
}
}
v___jp_4348_:
{
lean_object* v___x_4359_; lean_object* v___x_4360_; 
v___x_4359_ = lean_st_ref_get(v___y_4349_);
lean_inc_ref(v_root_4095_);
v___x_4360_ = l_Lean_Meta_Grind_Goal_getENode(v___x_4359_, v_root_4095_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_);
lean_dec(v___x_4359_);
if (lean_ptr_tag(v___x_4360_) == 0)
{
lean_object* v_a_4361_; lean_object* v___x_4362_; lean_object* v___x_4363_; 
v_a_4361_ = lean_ctor_get(v___x_4360_, 0);
lean_inc(v_a_4361_);
lean_dec_ref_known(v___x_4360_, 1);
v___x_4362_ = lean_st_ref_get(v___y_4349_);
lean_inc_ref(v_root_4096_);
v___x_4363_ = l_Lean_Meta_Grind_Goal_getENode(v___x_4362_, v_root_4096_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_);
lean_dec(v___x_4362_);
if (lean_ptr_tag(v___x_4363_) == 0)
{
uint8_t v_interpreted_4364_; 
v_interpreted_4364_ = lean_ctor_get_uint8(v_a_4361_, sizeof(void*)*12 + 1);
if (v_interpreted_4364_ == 0)
{
lean_object* v_a_4365_; uint8_t v_ctor_4366_; 
v_a_4365_ = lean_ctor_get(v___x_4363_, 0);
lean_inc(v_a_4365_);
lean_dec_ref_known(v___x_4363_, 1);
v_ctor_4366_ = lean_ctor_get_uint8(v_a_4361_, sizeof(void*)*12 + 2);
v___y_4268_ = v___y_4349_;
v___y_4269_ = v___y_4356_;
v___y_4270_ = v___y_4357_;
v___y_4271_ = v___y_4358_;
v___y_4272_ = v___x_4099_;
v___y_4273_ = v___y_4354_;
v___y_4274_ = v___y_4353_;
v___y_4275_ = v___y_4355_;
v___y_4276_ = v_a_4361_;
v_ctor_4277_ = v_ctor_4366_;
v___y_4278_ = v___y_4350_;
v___y_4279_ = v___y_4351_;
v___y_4280_ = v___x_4099_;
v___y_4281_ = v_a_4365_;
v___y_4282_ = v___y_4352_;
goto v___jp_4267_;
}
else
{
lean_object* v_a_4367_; uint8_t v_interpreted_4368_; 
v_a_4367_ = lean_ctor_get(v___x_4363_, 0);
lean_inc(v_a_4367_);
lean_dec_ref_known(v___x_4363_, 1);
v_interpreted_4368_ = lean_ctor_get_uint8(v_a_4367_, sizeof(void*)*12 + 1);
if (v_interpreted_4368_ == 0)
{
v___y_4216_ = v___y_4349_;
v___y_4217_ = v___y_4356_;
v___y_4218_ = v___y_4357_;
v___y_4219_ = v___y_4358_;
v___y_4220_ = v___x_4099_;
v___y_4221_ = v___y_4354_;
v___y_4222_ = v___y_4353_;
v___y_4223_ = v___y_4355_;
v___y_4224_ = v_a_4361_;
v___y_4225_ = v___y_4350_;
v___y_4226_ = v___x_4099_;
v___y_4227_ = v___y_4351_;
v___y_4228_ = v_a_4367_;
v___y_4229_ = v___y_4352_;
goto v___jp_4215_;
}
else
{
lean_object* v_self_4369_; uint8_t v_ctor_4370_; uint8_t v_heqProofs_4371_; lean_object* v_self_4372_; uint8_t v_heqProofs_4373_; uint8_t v___x_4374_; 
v_self_4369_ = lean_ctor_get(v_a_4361_, 0);
v_ctor_4370_ = lean_ctor_get_uint8(v_a_4361_, sizeof(void*)*12 + 2);
v_heqProofs_4371_ = lean_ctor_get_uint8(v_a_4361_, sizeof(void*)*12 + 4);
v_self_4372_ = lean_ctor_get(v_a_4367_, 0);
v_heqProofs_4373_ = lean_ctor_get_uint8(v_a_4367_, sizeof(void*)*12 + 4);
v___x_4374_ = l_Lean_Expr_isTrue(v_root_4095_);
if (v___x_4374_ == 0)
{
uint8_t v___x_4375_; 
v___x_4375_ = l_Lean_Expr_isTrue(v_root_4096_);
if (v___x_4375_ == 0)
{
if (v_isHEq_4074_ == 0)
{
if (v_heqProofs_4371_ == 0)
{
if (v_heqProofs_4373_ == 0)
{
v___y_4268_ = v___y_4349_;
v___y_4269_ = v___y_4356_;
v___y_4270_ = v___y_4357_;
v___y_4271_ = v___y_4358_;
v___y_4272_ = v___x_4104_;
v___y_4273_ = v___y_4354_;
v___y_4274_ = v___y_4353_;
v___y_4275_ = v___y_4355_;
v___y_4276_ = v_a_4361_;
v_ctor_4277_ = v_ctor_4370_;
v___y_4278_ = v___y_4350_;
v___y_4279_ = v___y_4351_;
v___y_4280_ = v___x_4099_;
v___y_4281_ = v_a_4367_;
v___y_4282_ = v___y_4352_;
goto v___jp_4267_;
}
else
{
lean_inc_ref(v_self_4372_);
lean_inc_ref(v_self_4369_);
v___y_4323_ = v___y_4356_;
v___y_4324_ = v___y_4349_;
v___y_4325_ = v___y_4352_;
v___y_4326_ = v___y_4351_;
v___y_4327_ = v_self_4369_;
v___y_4328_ = v___y_4357_;
v___y_4329_ = v___y_4354_;
v___y_4330_ = v_self_4372_;
v___y_4331_ = v_a_4361_;
v___y_4332_ = v___y_4358_;
v___y_4333_ = v___y_4355_;
v___y_4334_ = v___y_4350_;
v___y_4335_ = v_a_4367_;
v___y_4336_ = v___y_4353_;
goto v___jp_4322_;
}
}
else
{
lean_inc_ref(v_self_4372_);
lean_inc_ref(v_self_4369_);
v___y_4323_ = v___y_4356_;
v___y_4324_ = v___y_4349_;
v___y_4325_ = v___y_4352_;
v___y_4326_ = v___y_4351_;
v___y_4327_ = v_self_4369_;
v___y_4328_ = v___y_4357_;
v___y_4329_ = v___y_4354_;
v___y_4330_ = v_self_4372_;
v___y_4331_ = v_a_4361_;
v___y_4332_ = v___y_4358_;
v___y_4333_ = v___y_4355_;
v___y_4334_ = v___y_4350_;
v___y_4335_ = v_a_4367_;
v___y_4336_ = v___y_4353_;
goto v___jp_4322_;
}
}
else
{
lean_inc_ref(v_self_4372_);
lean_inc_ref(v_self_4369_);
v___y_4323_ = v___y_4356_;
v___y_4324_ = v___y_4349_;
v___y_4325_ = v___y_4352_;
v___y_4326_ = v___y_4351_;
v___y_4327_ = v_self_4369_;
v___y_4328_ = v___y_4357_;
v___y_4329_ = v___y_4354_;
v___y_4330_ = v_self_4372_;
v___y_4331_ = v_a_4361_;
v___y_4332_ = v___y_4358_;
v___y_4333_ = v___y_4355_;
v___y_4334_ = v___y_4350_;
v___y_4335_ = v_a_4367_;
v___y_4336_ = v___y_4353_;
goto v___jp_4322_;
}
}
else
{
v___y_4309_ = v___y_4356_;
v___y_4310_ = v___y_4349_;
v___y_4311_ = v___y_4352_;
v___y_4312_ = v___y_4351_;
v___y_4313_ = v___y_4357_;
v___y_4314_ = v___y_4354_;
v___y_4315_ = v_a_4361_;
v___y_4316_ = v___y_4358_;
v___y_4317_ = v___y_4355_;
v___y_4318_ = v___y_4350_;
v___y_4319_ = v_a_4367_;
v___y_4320_ = v___y_4353_;
goto v___jp_4308_;
}
}
else
{
v___y_4309_ = v___y_4356_;
v___y_4310_ = v___y_4349_;
v___y_4311_ = v___y_4352_;
v___y_4312_ = v___y_4351_;
v___y_4313_ = v___y_4357_;
v___y_4314_ = v___y_4354_;
v___y_4315_ = v_a_4361_;
v___y_4316_ = v___y_4358_;
v___y_4317_ = v___y_4355_;
v___y_4318_ = v___y_4350_;
v___y_4319_ = v_a_4367_;
v___y_4320_ = v___y_4353_;
goto v___jp_4308_;
}
}
}
}
else
{
lean_object* v_a_4376_; lean_object* v___x_4378_; uint8_t v_isShared_4379_; uint8_t v_isSharedCheck_4383_; 
lean_dec(v_a_4361_);
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
v_a_4376_ = lean_ctor_get(v___x_4363_, 0);
v_isSharedCheck_4383_ = !lean_is_exclusive(v___x_4363_);
if (v_isSharedCheck_4383_ == 0)
{
v___x_4378_ = v___x_4363_;
v_isShared_4379_ = v_isSharedCheck_4383_;
goto v_resetjp_4377_;
}
else
{
lean_inc(v_a_4376_);
lean_dec(v___x_4363_);
v___x_4378_ = lean_box(0);
v_isShared_4379_ = v_isSharedCheck_4383_;
goto v_resetjp_4377_;
}
v_resetjp_4377_:
{
lean_object* v___x_4381_; 
if (v_isShared_4379_ == 0)
{
v___x_4381_ = v___x_4378_;
goto v_reusejp_4380_;
}
else
{
lean_object* v_reuseFailAlloc_4382_; 
v_reuseFailAlloc_4382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4382_, 0, v_a_4376_);
v___x_4381_ = v_reuseFailAlloc_4382_;
goto v_reusejp_4380_;
}
v_reusejp_4380_:
{
return v___x_4381_;
}
}
}
}
else
{
lean_object* v_a_4384_; lean_object* v___x_4386_; uint8_t v_isShared_4387_; uint8_t v_isSharedCheck_4391_; 
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
v_a_4384_ = lean_ctor_get(v___x_4360_, 0);
v_isSharedCheck_4391_ = !lean_is_exclusive(v___x_4360_);
if (v_isSharedCheck_4391_ == 0)
{
v___x_4386_ = v___x_4360_;
v_isShared_4387_ = v_isSharedCheck_4391_;
goto v_resetjp_4385_;
}
else
{
lean_inc(v_a_4384_);
lean_dec(v___x_4360_);
v___x_4386_ = lean_box(0);
v_isShared_4387_ = v_isSharedCheck_4391_;
goto v_resetjp_4385_;
}
v_resetjp_4385_:
{
lean_object* v___x_4389_; 
if (v_isShared_4387_ == 0)
{
v___x_4389_ = v___x_4386_;
goto v_reusejp_4388_;
}
else
{
lean_object* v_reuseFailAlloc_4390_; 
v_reuseFailAlloc_4390_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4390_, 0, v_a_4384_);
v___x_4389_ = v_reuseFailAlloc_4390_;
goto v_reusejp_4388_;
}
v_reusejp_4388_:
{
return v___x_4389_;
}
}
}
}
}
else
{
lean_object* v_toCold_4430_; lean_object* v_options_4431_; uint8_t v_hasTrace_4432_; 
lean_dec(v_a_4094_);
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
v_toCold_4430_ = lean_ctor_get(v_a_4083_, 0);
v_options_4431_ = lean_ctor_get(v_toCold_4430_, 2);
v_hasTrace_4432_ = lean_ctor_get_uint8(v_options_4431_, sizeof(void*)*1);
if (v_hasTrace_4432_ == 0)
{
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
goto v___jp_4086_;
}
else
{
lean_object* v_inheritedTraceOptions_4433_; lean_object* v___x_4434_; lean_object* v___x_4435_; uint8_t v___x_4436_; 
v_inheritedTraceOptions_4433_ = lean_ctor_get(v_toCold_4430_, 11);
v___x_4434_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_4435_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_4436_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4433_, v_options_4431_, v___x_4435_);
if (v___x_4436_ == 0)
{
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
goto v___jp_4086_;
}
else
{
lean_object* v___x_4437_; 
v___x_4437_ = l_Lean_Meta_Grind_updateLastTag(v_a_4075_, v_a_4076_, v_a_4077_, v_a_4078_, v_a_4079_, v_a_4080_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
if (lean_ptr_tag(v___x_4437_) == 0)
{
lean_object* v___x_4438_; 
lean_dec_ref_known(v___x_4437_, 1);
v___x_4438_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_4071_, v_a_4075_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
if (lean_ptr_tag(v___x_4438_) == 0)
{
lean_object* v_a_4439_; lean_object* v___x_4440_; 
v_a_4439_ = lean_ctor_get(v___x_4438_, 0);
lean_inc(v_a_4439_);
lean_dec_ref_known(v___x_4438_, 1);
v___x_4440_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_rhs_4072_, v_a_4075_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
if (lean_ptr_tag(v___x_4440_) == 0)
{
lean_object* v_a_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; lean_object* v___x_4444_; lean_object* v___x_4445_; lean_object* v___x_4446_; lean_object* v___x_4447_; 
v_a_4441_ = lean_ctor_get(v___x_4440_, 0);
lean_inc(v_a_4441_);
lean_dec_ref_known(v___x_4440_, 1);
v___x_4442_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6);
v___x_4443_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4443_, 0, v_a_4439_);
lean_ctor_set(v___x_4443_, 1, v___x_4442_);
v___x_4444_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4444_, 0, v___x_4443_);
lean_ctor_set(v___x_4444_, 1, v_a_4441_);
v___x_4445_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8);
v___x_4446_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4446_, 0, v___x_4444_);
lean_ctor_set(v___x_4446_, 1, v___x_4445_);
v___x_4447_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_4434_, v___x_4446_, v_a_4081_, v_a_4082_, v_a_4083_, v_a_4084_);
if (lean_ptr_tag(v___x_4447_) == 0)
{
lean_dec_ref_known(v___x_4447_, 1);
goto v___jp_4086_;
}
else
{
return v___x_4447_;
}
}
else
{
lean_object* v_a_4448_; lean_object* v___x_4450_; uint8_t v_isShared_4451_; uint8_t v_isSharedCheck_4455_; 
lean_dec(v_a_4439_);
v_a_4448_ = lean_ctor_get(v___x_4440_, 0);
v_isSharedCheck_4455_ = !lean_is_exclusive(v___x_4440_);
if (v_isSharedCheck_4455_ == 0)
{
v___x_4450_ = v___x_4440_;
v_isShared_4451_ = v_isSharedCheck_4455_;
goto v_resetjp_4449_;
}
else
{
lean_inc(v_a_4448_);
lean_dec(v___x_4440_);
v___x_4450_ = lean_box(0);
v_isShared_4451_ = v_isSharedCheck_4455_;
goto v_resetjp_4449_;
}
v_resetjp_4449_:
{
lean_object* v___x_4453_; 
if (v_isShared_4451_ == 0)
{
v___x_4453_ = v___x_4450_;
goto v_reusejp_4452_;
}
else
{
lean_object* v_reuseFailAlloc_4454_; 
v_reuseFailAlloc_4454_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4454_, 0, v_a_4448_);
v___x_4453_ = v_reuseFailAlloc_4454_;
goto v_reusejp_4452_;
}
v_reusejp_4452_:
{
return v___x_4453_;
}
}
}
}
else
{
lean_object* v_a_4456_; lean_object* v___x_4458_; uint8_t v_isShared_4459_; uint8_t v_isSharedCheck_4463_; 
lean_dec_ref(v_rhs_4072_);
v_a_4456_ = lean_ctor_get(v___x_4438_, 0);
v_isSharedCheck_4463_ = !lean_is_exclusive(v___x_4438_);
if (v_isSharedCheck_4463_ == 0)
{
v___x_4458_ = v___x_4438_;
v_isShared_4459_ = v_isSharedCheck_4463_;
goto v_resetjp_4457_;
}
else
{
lean_inc(v_a_4456_);
lean_dec(v___x_4438_);
v___x_4458_ = lean_box(0);
v_isShared_4459_ = v_isSharedCheck_4463_;
goto v_resetjp_4457_;
}
v_resetjp_4457_:
{
lean_object* v___x_4461_; 
if (v_isShared_4459_ == 0)
{
v___x_4461_ = v___x_4458_;
goto v_reusejp_4460_;
}
else
{
lean_object* v_reuseFailAlloc_4462_; 
v_reuseFailAlloc_4462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4462_, 0, v_a_4456_);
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
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
return v___x_4437_;
}
}
}
}
}
else
{
lean_object* v_a_4464_; lean_object* v___x_4466_; uint8_t v_isShared_4467_; uint8_t v_isSharedCheck_4471_; 
lean_dec(v_a_4091_);
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
v_a_4464_ = lean_ctor_get(v___x_4093_, 0);
v_isSharedCheck_4471_ = !lean_is_exclusive(v___x_4093_);
if (v_isSharedCheck_4471_ == 0)
{
v___x_4466_ = v___x_4093_;
v_isShared_4467_ = v_isSharedCheck_4471_;
goto v_resetjp_4465_;
}
else
{
lean_inc(v_a_4464_);
lean_dec(v___x_4093_);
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
lean_dec_ref(v_proof_4073_);
lean_dec_ref(v_rhs_4072_);
lean_dec_ref(v_lhs_4071_);
v_a_4472_ = lean_ctor_get(v___x_4090_, 0);
v_isSharedCheck_4479_ = !lean_is_exclusive(v___x_4090_);
if (v_isSharedCheck_4479_ == 0)
{
v___x_4474_ = v___x_4090_;
v_isShared_4475_ = v_isSharedCheck_4479_;
goto v_resetjp_4473_;
}
else
{
lean_inc(v_a_4472_);
lean_dec(v___x_4090_);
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
v___jp_4086_:
{
lean_object* v___x_4087_; lean_object* v___x_4088_; 
v___x_4087_ = lean_box(0);
v___x_4088_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4088_, 0, v___x_4087_);
return v___x_4088_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___boxed(lean_object* v_lhs_4480_, lean_object* v_rhs_4481_, lean_object* v_proof_4482_, lean_object* v_isHEq_4483_, lean_object* v_a_4484_, lean_object* v_a_4485_, lean_object* v_a_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_, lean_object* v_a_4491_, lean_object* v_a_4492_, lean_object* v_a_4493_, lean_object* v_a_4494_){
_start:
{
uint8_t v_isHEq_boxed_4495_; lean_object* v_res_4496_; 
v_isHEq_boxed_4495_ = lean_unbox(v_isHEq_4483_);
v_res_4496_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_4480_, v_rhs_4481_, v_proof_4482_, v_isHEq_boxed_4495_, v_a_4484_, v_a_4485_, v_a_4486_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_, v_a_4491_, v_a_4492_, v_a_4493_);
lean_dec(v_a_4493_);
lean_dec_ref(v_a_4492_);
lean_dec(v_a_4491_);
lean_dec_ref(v_a_4490_);
lean_dec(v_a_4489_);
lean_dec_ref(v_a_4488_);
lean_dec(v_a_4487_);
lean_dec_ref(v_a_4486_);
lean_dec(v_a_4485_);
lean_dec(v_a_4484_);
return v_res_4496_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(lean_object* v_a_4499_){
_start:
{
lean_object* v___x_4501_; lean_object* v_toGoalState_4502_; lean_object* v_mvarId_4503_; lean_object* v___x_4505_; uint8_t v_isShared_4506_; uint8_t v_isSharedCheck_4545_; 
v___x_4501_ = lean_st_ref_take(v_a_4499_);
v_toGoalState_4502_ = lean_ctor_get(v___x_4501_, 0);
v_mvarId_4503_ = lean_ctor_get(v___x_4501_, 1);
v_isSharedCheck_4545_ = !lean_is_exclusive(v___x_4501_);
if (v_isSharedCheck_4545_ == 0)
{
v___x_4505_ = v___x_4501_;
v_isShared_4506_ = v_isSharedCheck_4545_;
goto v_resetjp_4504_;
}
else
{
lean_inc(v_mvarId_4503_);
lean_inc(v_toGoalState_4502_);
lean_dec(v___x_4501_);
v___x_4505_ = lean_box(0);
v_isShared_4506_ = v_isSharedCheck_4545_;
goto v_resetjp_4504_;
}
v_resetjp_4504_:
{
lean_object* v_nextDeclIdx_4507_; lean_object* v_enodeMap_4508_; lean_object* v_exprs_4509_; lean_object* v_parents_4510_; lean_object* v_congrTable_4511_; lean_object* v_appMap_4512_; lean_object* v_indicesFound_4513_; lean_object* v_internalizing_4514_; uint8_t v_inconsistent_4515_; lean_object* v_nextIdx_4516_; lean_object* v_newRawFacts_4517_; lean_object* v_facts_4518_; lean_object* v_extThms_4519_; lean_object* v_numExtInstances_4520_; lean_object* v_ematch_4521_; lean_object* v_inj_4522_; lean_object* v_split_4523_; lean_object* v_clean_4524_; lean_object* v_sstates_4525_; lean_object* v_goalStack_4526_; uint64_t v_introBase_4527_; lean_object* v_numIntros_4528_; lean_object* v_relevance_4529_; lean_object* v___x_4531_; uint8_t v_isShared_4532_; uint8_t v_isSharedCheck_4543_; 
v_nextDeclIdx_4507_ = lean_ctor_get(v_toGoalState_4502_, 0);
v_enodeMap_4508_ = lean_ctor_get(v_toGoalState_4502_, 1);
v_exprs_4509_ = lean_ctor_get(v_toGoalState_4502_, 2);
v_parents_4510_ = lean_ctor_get(v_toGoalState_4502_, 3);
v_congrTable_4511_ = lean_ctor_get(v_toGoalState_4502_, 4);
v_appMap_4512_ = lean_ctor_get(v_toGoalState_4502_, 5);
v_indicesFound_4513_ = lean_ctor_get(v_toGoalState_4502_, 6);
v_internalizing_4514_ = lean_ctor_get(v_toGoalState_4502_, 8);
v_inconsistent_4515_ = lean_ctor_get_uint8(v_toGoalState_4502_, sizeof(void*)*22 + 8);
v_nextIdx_4516_ = lean_ctor_get(v_toGoalState_4502_, 9);
v_newRawFacts_4517_ = lean_ctor_get(v_toGoalState_4502_, 10);
v_facts_4518_ = lean_ctor_get(v_toGoalState_4502_, 11);
v_extThms_4519_ = lean_ctor_get(v_toGoalState_4502_, 12);
v_numExtInstances_4520_ = lean_ctor_get(v_toGoalState_4502_, 13);
v_ematch_4521_ = lean_ctor_get(v_toGoalState_4502_, 14);
v_inj_4522_ = lean_ctor_get(v_toGoalState_4502_, 15);
v_split_4523_ = lean_ctor_get(v_toGoalState_4502_, 16);
v_clean_4524_ = lean_ctor_get(v_toGoalState_4502_, 17);
v_sstates_4525_ = lean_ctor_get(v_toGoalState_4502_, 18);
v_goalStack_4526_ = lean_ctor_get(v_toGoalState_4502_, 19);
v_introBase_4527_ = lean_ctor_get_uint64(v_toGoalState_4502_, sizeof(void*)*22);
v_numIntros_4528_ = lean_ctor_get(v_toGoalState_4502_, 20);
v_relevance_4529_ = lean_ctor_get(v_toGoalState_4502_, 21);
v_isSharedCheck_4543_ = !lean_is_exclusive(v_toGoalState_4502_);
if (v_isSharedCheck_4543_ == 0)
{
lean_object* v_unused_4544_; 
v_unused_4544_ = lean_ctor_get(v_toGoalState_4502_, 7);
lean_dec(v_unused_4544_);
v___x_4531_ = v_toGoalState_4502_;
v_isShared_4532_ = v_isSharedCheck_4543_;
goto v_resetjp_4530_;
}
else
{
lean_inc(v_relevance_4529_);
lean_inc(v_numIntros_4528_);
lean_inc(v_goalStack_4526_);
lean_inc(v_sstates_4525_);
lean_inc(v_clean_4524_);
lean_inc(v_split_4523_);
lean_inc(v_inj_4522_);
lean_inc(v_ematch_4521_);
lean_inc(v_numExtInstances_4520_);
lean_inc(v_extThms_4519_);
lean_inc(v_facts_4518_);
lean_inc(v_newRawFacts_4517_);
lean_inc(v_nextIdx_4516_);
lean_inc(v_internalizing_4514_);
lean_inc(v_indicesFound_4513_);
lean_inc(v_appMap_4512_);
lean_inc(v_congrTable_4511_);
lean_inc(v_parents_4510_);
lean_inc(v_exprs_4509_);
lean_inc(v_enodeMap_4508_);
lean_inc(v_nextDeclIdx_4507_);
lean_dec(v_toGoalState_4502_);
v___x_4531_ = lean_box(0);
v_isShared_4532_ = v_isSharedCheck_4543_;
goto v_resetjp_4530_;
}
v_resetjp_4530_:
{
lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4536_; 
v___x_4533_ = lean_box(0);
v___x_4534_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0));
if (v_isShared_4532_ == 0)
{
lean_ctor_set(v___x_4531_, 7, v___x_4534_);
v___x_4536_ = v___x_4531_;
goto v_reusejp_4535_;
}
else
{
lean_object* v_reuseFailAlloc_4542_; 
v_reuseFailAlloc_4542_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4542_, 0, v_nextDeclIdx_4507_);
lean_ctor_set(v_reuseFailAlloc_4542_, 1, v_enodeMap_4508_);
lean_ctor_set(v_reuseFailAlloc_4542_, 2, v_exprs_4509_);
lean_ctor_set(v_reuseFailAlloc_4542_, 3, v_parents_4510_);
lean_ctor_set(v_reuseFailAlloc_4542_, 4, v_congrTable_4511_);
lean_ctor_set(v_reuseFailAlloc_4542_, 5, v_appMap_4512_);
lean_ctor_set(v_reuseFailAlloc_4542_, 6, v_indicesFound_4513_);
lean_ctor_set(v_reuseFailAlloc_4542_, 7, v___x_4534_);
lean_ctor_set(v_reuseFailAlloc_4542_, 8, v_internalizing_4514_);
lean_ctor_set(v_reuseFailAlloc_4542_, 9, v_nextIdx_4516_);
lean_ctor_set(v_reuseFailAlloc_4542_, 10, v_newRawFacts_4517_);
lean_ctor_set(v_reuseFailAlloc_4542_, 11, v_facts_4518_);
lean_ctor_set(v_reuseFailAlloc_4542_, 12, v_extThms_4519_);
lean_ctor_set(v_reuseFailAlloc_4542_, 13, v_numExtInstances_4520_);
lean_ctor_set(v_reuseFailAlloc_4542_, 14, v_ematch_4521_);
lean_ctor_set(v_reuseFailAlloc_4542_, 15, v_inj_4522_);
lean_ctor_set(v_reuseFailAlloc_4542_, 16, v_split_4523_);
lean_ctor_set(v_reuseFailAlloc_4542_, 17, v_clean_4524_);
lean_ctor_set(v_reuseFailAlloc_4542_, 18, v_sstates_4525_);
lean_ctor_set(v_reuseFailAlloc_4542_, 19, v_goalStack_4526_);
lean_ctor_set(v_reuseFailAlloc_4542_, 20, v_numIntros_4528_);
lean_ctor_set(v_reuseFailAlloc_4542_, 21, v_relevance_4529_);
lean_ctor_set_uint8(v_reuseFailAlloc_4542_, sizeof(void*)*22 + 8, v_inconsistent_4515_);
lean_ctor_set_uint64(v_reuseFailAlloc_4542_, sizeof(void*)*22, v_introBase_4527_);
v___x_4536_ = v_reuseFailAlloc_4542_;
goto v_reusejp_4535_;
}
v_reusejp_4535_:
{
lean_object* v___x_4538_; 
if (v_isShared_4506_ == 0)
{
lean_ctor_set(v___x_4505_, 0, v___x_4536_);
v___x_4538_ = v___x_4505_;
goto v_reusejp_4537_;
}
else
{
lean_object* v_reuseFailAlloc_4541_; 
v_reuseFailAlloc_4541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4541_, 0, v___x_4536_);
lean_ctor_set(v_reuseFailAlloc_4541_, 1, v_mvarId_4503_);
v___x_4538_ = v_reuseFailAlloc_4541_;
goto v_reusejp_4537_;
}
v_reusejp_4537_:
{
lean_object* v___x_4539_; lean_object* v___x_4540_; 
v___x_4539_ = lean_st_ref_put(v_a_4499_, v___x_4538_);
v___x_4540_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4540_, 0, v___x_4533_);
return v___x_4540_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___boxed(lean_object* v_a_4546_, lean_object* v_a_4547_){
_start:
{
lean_object* v_res_4548_; 
v_res_4548_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v_a_4546_);
lean_dec(v_a_4546_);
return v_res_4548_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess(lean_object* v_a_4549_, lean_object* v_a_4550_, lean_object* v_a_4551_, lean_object* v_a_4552_, lean_object* v_a_4553_, lean_object* v_a_4554_, lean_object* v_a_4555_, lean_object* v_a_4556_, lean_object* v_a_4557_, lean_object* v_a_4558_){
_start:
{
lean_object* v___x_4560_; 
v___x_4560_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v_a_4549_);
return v___x_4560_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___boxed(lean_object* v_a_4561_, lean_object* v_a_4562_, lean_object* v_a_4563_, lean_object* v_a_4564_, lean_object* v_a_4565_, lean_object* v_a_4566_, lean_object* v_a_4567_, lean_object* v_a_4568_, lean_object* v_a_4569_, lean_object* v_a_4570_, lean_object* v_a_4571_){
_start:
{
lean_object* v_res_4572_; 
v_res_4572_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess(v_a_4561_, v_a_4562_, v_a_4563_, v_a_4564_, v_a_4565_, v_a_4566_, v_a_4567_, v_a_4568_, v_a_4569_, v_a_4570_);
lean_dec(v_a_4570_);
lean_dec_ref(v_a_4569_);
lean_dec(v_a_4568_);
lean_dec_ref(v_a_4567_);
lean_dec(v_a_4566_);
lean_dec_ref(v_a_4565_);
lean_dec(v_a_4564_);
lean_dec_ref(v_a_4563_);
lean_dec(v_a_4562_);
lean_dec(v_a_4561_);
return v_res_4572_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(lean_object* v_a_4573_){
_start:
{
lean_object* v___x_4575_; lean_object* v_toGoalState_4576_; lean_object* v_toProcess_4577_; lean_object* v___x_4578_; lean_object* v___x_4579_; lean_object* v___x_4580_; uint8_t v___x_4581_; 
v___x_4575_ = lean_st_ref_get(v_a_4573_);
v_toGoalState_4576_ = lean_ctor_get(v___x_4575_, 0);
lean_inc_ref(v_toGoalState_4576_);
lean_dec(v___x_4575_);
v_toProcess_4577_ = lean_ctor_get(v_toGoalState_4576_, 7);
lean_inc_ref(v_toProcess_4577_);
lean_dec_ref(v_toGoalState_4576_);
v___x_4578_ = lean_array_get_size(v_toProcess_4577_);
v___x_4579_ = lean_unsigned_to_nat(1u);
v___x_4580_ = lean_nat_sub(v___x_4578_, v___x_4579_);
v___x_4581_ = lean_nat_dec_lt(v___x_4580_, v___x_4578_);
if (v___x_4581_ == 0)
{
lean_object* v___x_4582_; lean_object* v___x_4583_; 
lean_dec(v___x_4580_);
lean_dec_ref(v_toProcess_4577_);
v___x_4582_ = lean_box(0);
v___x_4583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4583_, 0, v___x_4582_);
return v___x_4583_;
}
else
{
lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v_toGoalState_4587_; lean_object* v_mvarId_4588_; lean_object* v___x_4590_; uint8_t v_isShared_4591_; uint8_t v_isSharedCheck_4629_; 
v___x_4584_ = lean_array_fget(v_toProcess_4577_, v___x_4580_);
lean_dec(v___x_4580_);
lean_dec_ref(v_toProcess_4577_);
v___x_4585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4585_, 0, v___x_4584_);
v___x_4586_ = lean_st_ref_take(v_a_4573_);
v_toGoalState_4587_ = lean_ctor_get(v___x_4586_, 0);
v_mvarId_4588_ = lean_ctor_get(v___x_4586_, 1);
v_isSharedCheck_4629_ = !lean_is_exclusive(v___x_4586_);
if (v_isSharedCheck_4629_ == 0)
{
v___x_4590_ = v___x_4586_;
v_isShared_4591_ = v_isSharedCheck_4629_;
goto v_resetjp_4589_;
}
else
{
lean_inc(v_mvarId_4588_);
lean_inc(v_toGoalState_4587_);
lean_dec(v___x_4586_);
v___x_4590_ = lean_box(0);
v_isShared_4591_ = v_isSharedCheck_4629_;
goto v_resetjp_4589_;
}
v_resetjp_4589_:
{
lean_object* v_nextDeclIdx_4592_; lean_object* v_enodeMap_4593_; lean_object* v_exprs_4594_; lean_object* v_parents_4595_; lean_object* v_congrTable_4596_; lean_object* v_appMap_4597_; lean_object* v_indicesFound_4598_; lean_object* v_toProcess_4599_; lean_object* v_internalizing_4600_; uint8_t v_inconsistent_4601_; lean_object* v_nextIdx_4602_; lean_object* v_newRawFacts_4603_; lean_object* v_facts_4604_; lean_object* v_extThms_4605_; lean_object* v_numExtInstances_4606_; lean_object* v_ematch_4607_; lean_object* v_inj_4608_; lean_object* v_split_4609_; lean_object* v_clean_4610_; lean_object* v_sstates_4611_; lean_object* v_goalStack_4612_; uint64_t v_introBase_4613_; lean_object* v_numIntros_4614_; lean_object* v_relevance_4615_; lean_object* v___x_4617_; uint8_t v_isShared_4618_; uint8_t v_isSharedCheck_4628_; 
v_nextDeclIdx_4592_ = lean_ctor_get(v_toGoalState_4587_, 0);
v_enodeMap_4593_ = lean_ctor_get(v_toGoalState_4587_, 1);
v_exprs_4594_ = lean_ctor_get(v_toGoalState_4587_, 2);
v_parents_4595_ = lean_ctor_get(v_toGoalState_4587_, 3);
v_congrTable_4596_ = lean_ctor_get(v_toGoalState_4587_, 4);
v_appMap_4597_ = lean_ctor_get(v_toGoalState_4587_, 5);
v_indicesFound_4598_ = lean_ctor_get(v_toGoalState_4587_, 6);
v_toProcess_4599_ = lean_ctor_get(v_toGoalState_4587_, 7);
v_internalizing_4600_ = lean_ctor_get(v_toGoalState_4587_, 8);
v_inconsistent_4601_ = lean_ctor_get_uint8(v_toGoalState_4587_, sizeof(void*)*22 + 8);
v_nextIdx_4602_ = lean_ctor_get(v_toGoalState_4587_, 9);
v_newRawFacts_4603_ = lean_ctor_get(v_toGoalState_4587_, 10);
v_facts_4604_ = lean_ctor_get(v_toGoalState_4587_, 11);
v_extThms_4605_ = lean_ctor_get(v_toGoalState_4587_, 12);
v_numExtInstances_4606_ = lean_ctor_get(v_toGoalState_4587_, 13);
v_ematch_4607_ = lean_ctor_get(v_toGoalState_4587_, 14);
v_inj_4608_ = lean_ctor_get(v_toGoalState_4587_, 15);
v_split_4609_ = lean_ctor_get(v_toGoalState_4587_, 16);
v_clean_4610_ = lean_ctor_get(v_toGoalState_4587_, 17);
v_sstates_4611_ = lean_ctor_get(v_toGoalState_4587_, 18);
v_goalStack_4612_ = lean_ctor_get(v_toGoalState_4587_, 19);
v_introBase_4613_ = lean_ctor_get_uint64(v_toGoalState_4587_, sizeof(void*)*22);
v_numIntros_4614_ = lean_ctor_get(v_toGoalState_4587_, 20);
v_relevance_4615_ = lean_ctor_get(v_toGoalState_4587_, 21);
v_isSharedCheck_4628_ = !lean_is_exclusive(v_toGoalState_4587_);
if (v_isSharedCheck_4628_ == 0)
{
v___x_4617_ = v_toGoalState_4587_;
v_isShared_4618_ = v_isSharedCheck_4628_;
goto v_resetjp_4616_;
}
else
{
lean_inc(v_relevance_4615_);
lean_inc(v_numIntros_4614_);
lean_inc(v_goalStack_4612_);
lean_inc(v_sstates_4611_);
lean_inc(v_clean_4610_);
lean_inc(v_split_4609_);
lean_inc(v_inj_4608_);
lean_inc(v_ematch_4607_);
lean_inc(v_numExtInstances_4606_);
lean_inc(v_extThms_4605_);
lean_inc(v_facts_4604_);
lean_inc(v_newRawFacts_4603_);
lean_inc(v_nextIdx_4602_);
lean_inc(v_internalizing_4600_);
lean_inc(v_toProcess_4599_);
lean_inc(v_indicesFound_4598_);
lean_inc(v_appMap_4597_);
lean_inc(v_congrTable_4596_);
lean_inc(v_parents_4595_);
lean_inc(v_exprs_4594_);
lean_inc(v_enodeMap_4593_);
lean_inc(v_nextDeclIdx_4592_);
lean_dec(v_toGoalState_4587_);
v___x_4617_ = lean_box(0);
v_isShared_4618_ = v_isSharedCheck_4628_;
goto v_resetjp_4616_;
}
v_resetjp_4616_:
{
lean_object* v___x_4619_; lean_object* v___x_4621_; 
v___x_4619_ = lean_array_pop(v_toProcess_4599_);
if (v_isShared_4618_ == 0)
{
lean_ctor_set(v___x_4617_, 7, v___x_4619_);
v___x_4621_ = v___x_4617_;
goto v_reusejp_4620_;
}
else
{
lean_object* v_reuseFailAlloc_4627_; 
v_reuseFailAlloc_4627_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4627_, 0, v_nextDeclIdx_4592_);
lean_ctor_set(v_reuseFailAlloc_4627_, 1, v_enodeMap_4593_);
lean_ctor_set(v_reuseFailAlloc_4627_, 2, v_exprs_4594_);
lean_ctor_set(v_reuseFailAlloc_4627_, 3, v_parents_4595_);
lean_ctor_set(v_reuseFailAlloc_4627_, 4, v_congrTable_4596_);
lean_ctor_set(v_reuseFailAlloc_4627_, 5, v_appMap_4597_);
lean_ctor_set(v_reuseFailAlloc_4627_, 6, v_indicesFound_4598_);
lean_ctor_set(v_reuseFailAlloc_4627_, 7, v___x_4619_);
lean_ctor_set(v_reuseFailAlloc_4627_, 8, v_internalizing_4600_);
lean_ctor_set(v_reuseFailAlloc_4627_, 9, v_nextIdx_4602_);
lean_ctor_set(v_reuseFailAlloc_4627_, 10, v_newRawFacts_4603_);
lean_ctor_set(v_reuseFailAlloc_4627_, 11, v_facts_4604_);
lean_ctor_set(v_reuseFailAlloc_4627_, 12, v_extThms_4605_);
lean_ctor_set(v_reuseFailAlloc_4627_, 13, v_numExtInstances_4606_);
lean_ctor_set(v_reuseFailAlloc_4627_, 14, v_ematch_4607_);
lean_ctor_set(v_reuseFailAlloc_4627_, 15, v_inj_4608_);
lean_ctor_set(v_reuseFailAlloc_4627_, 16, v_split_4609_);
lean_ctor_set(v_reuseFailAlloc_4627_, 17, v_clean_4610_);
lean_ctor_set(v_reuseFailAlloc_4627_, 18, v_sstates_4611_);
lean_ctor_set(v_reuseFailAlloc_4627_, 19, v_goalStack_4612_);
lean_ctor_set(v_reuseFailAlloc_4627_, 20, v_numIntros_4614_);
lean_ctor_set(v_reuseFailAlloc_4627_, 21, v_relevance_4615_);
lean_ctor_set_uint8(v_reuseFailAlloc_4627_, sizeof(void*)*22 + 8, v_inconsistent_4601_);
lean_ctor_set_uint64(v_reuseFailAlloc_4627_, sizeof(void*)*22, v_introBase_4613_);
v___x_4621_ = v_reuseFailAlloc_4627_;
goto v_reusejp_4620_;
}
v_reusejp_4620_:
{
lean_object* v___x_4623_; 
if (v_isShared_4591_ == 0)
{
lean_ctor_set(v___x_4590_, 0, v___x_4621_);
v___x_4623_ = v___x_4590_;
goto v_reusejp_4622_;
}
else
{
lean_object* v_reuseFailAlloc_4626_; 
v_reuseFailAlloc_4626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4626_, 0, v___x_4621_);
lean_ctor_set(v_reuseFailAlloc_4626_, 1, v_mvarId_4588_);
v___x_4623_ = v_reuseFailAlloc_4626_;
goto v_reusejp_4622_;
}
v_reusejp_4622_:
{
lean_object* v___x_4624_; lean_object* v___x_4625_; 
v___x_4624_ = lean_st_ref_put(v_a_4573_, v___x_4623_);
v___x_4625_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4625_, 0, v___x_4585_);
return v___x_4625_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg___boxed(lean_object* v_a_4630_, lean_object* v_a_4631_){
_start:
{
lean_object* v_res_4632_; 
v_res_4632_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v_a_4630_);
lean_dec(v_a_4630_);
return v_res_4632_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f(lean_object* v_a_4633_, lean_object* v_a_4634_, lean_object* v_a_4635_, lean_object* v_a_4636_, lean_object* v_a_4637_, lean_object* v_a_4638_, lean_object* v_a_4639_, lean_object* v_a_4640_, lean_object* v_a_4641_, lean_object* v_a_4642_){
_start:
{
lean_object* v___x_4644_; 
v___x_4644_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v_a_4633_);
return v___x_4644_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___boxed(lean_object* v_a_4645_, lean_object* v_a_4646_, lean_object* v_a_4647_, lean_object* v_a_4648_, lean_object* v_a_4649_, lean_object* v_a_4650_, lean_object* v_a_4651_, lean_object* v_a_4652_, lean_object* v_a_4653_, lean_object* v_a_4654_, lean_object* v_a_4655_){
_start:
{
lean_object* v_res_4656_; 
v_res_4656_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f(v_a_4645_, v_a_4646_, v_a_4647_, v_a_4648_, v_a_4649_, v_a_4650_, v_a_4651_, v_a_4652_, v_a_4653_, v_a_4654_);
lean_dec(v_a_4654_);
lean_dec_ref(v_a_4653_);
lean_dec(v_a_4652_);
lean_dec_ref(v_a_4651_);
lean_dec(v_a_4650_);
lean_dec_ref(v_a_4649_);
lean_dec(v_a_4648_);
lean_dec_ref(v_a_4647_);
lean_dec(v_a_4646_);
lean_dec(v_a_4645_);
return v_res_4656_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(lean_object* v_lhs_4657_, lean_object* v_rhs_4658_, lean_object* v_proof_4659_, uint8_t v_isHEq_4660_, lean_object* v_a_4661_, lean_object* v_a_4662_, lean_object* v_a_4663_, lean_object* v_a_4664_, lean_object* v_a_4665_, lean_object* v_a_4666_, lean_object* v_a_4667_, lean_object* v_a_4668_, lean_object* v_a_4669_, lean_object* v_a_4670_){
_start:
{
lean_object* v___x_4672_; 
v___x_4672_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_4657_, v_rhs_4658_, v_proof_4659_, v_isHEq_4660_, v_a_4661_, v_a_4662_, v_a_4663_, v_a_4664_, v_a_4665_, v_a_4666_, v_a_4667_, v_a_4668_, v_a_4669_, v_a_4670_);
if (lean_ptr_tag(v___x_4672_) == 0)
{
lean_object* v___x_4673_; 
lean_dec_ref_known(v___x_4672_, 1);
v___x_4673_ = lean_grind_process_to_do(v_a_4661_, v_a_4662_, v_a_4663_, v_a_4664_, v_a_4665_, v_a_4666_, v_a_4667_, v_a_4668_, v_a_4669_, v_a_4670_);
return v___x_4673_;
}
else
{
return v___x_4672_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore___boxed(lean_object* v_lhs_4674_, lean_object* v_rhs_4675_, lean_object* v_proof_4676_, lean_object* v_isHEq_4677_, lean_object* v_a_4678_, lean_object* v_a_4679_, lean_object* v_a_4680_, lean_object* v_a_4681_, lean_object* v_a_4682_, lean_object* v_a_4683_, lean_object* v_a_4684_, lean_object* v_a_4685_, lean_object* v_a_4686_, lean_object* v_a_4687_, lean_object* v_a_4688_){
_start:
{
uint8_t v_isHEq_boxed_4689_; lean_object* v_res_4690_; 
v_isHEq_boxed_4689_ = lean_unbox(v_isHEq_4677_);
v_res_4690_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4674_, v_rhs_4675_, v_proof_4676_, v_isHEq_boxed_4689_, v_a_4678_, v_a_4679_, v_a_4680_, v_a_4681_, v_a_4682_, v_a_4683_, v_a_4684_, v_a_4685_, v_a_4686_, v_a_4687_);
lean_dec(v_a_4687_);
lean_dec_ref(v_a_4686_);
lean_dec(v_a_4685_);
lean_dec_ref(v_a_4684_);
lean_dec(v_a_4683_);
lean_dec_ref(v_a_4682_);
lean_dec(v_a_4681_);
lean_dec_ref(v_a_4680_);
lean_dec(v_a_4679_);
lean_dec(v_a_4678_);
return v_res_4690_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(lean_object* v_lhs_4691_, lean_object* v_rhs_4692_, lean_object* v_proof_4693_, lean_object* v_a_4694_, lean_object* v_a_4695_, lean_object* v_a_4696_, lean_object* v_a_4697_, lean_object* v_a_4698_, lean_object* v_a_4699_, lean_object* v_a_4700_, lean_object* v_a_4701_, lean_object* v_a_4702_, lean_object* v_a_4703_){
_start:
{
uint8_t v___x_4705_; lean_object* v___x_4706_; 
v___x_4705_ = 0;
v___x_4706_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4691_, v_rhs_4692_, v_proof_4693_, v___x_4705_, v_a_4694_, v_a_4695_, v_a_4696_, v_a_4697_, v_a_4698_, v_a_4699_, v_a_4700_, v_a_4701_, v_a_4702_, v_a_4703_);
return v___x_4706_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq___boxed(lean_object* v_lhs_4707_, lean_object* v_rhs_4708_, lean_object* v_proof_4709_, lean_object* v_a_4710_, lean_object* v_a_4711_, lean_object* v_a_4712_, lean_object* v_a_4713_, lean_object* v_a_4714_, lean_object* v_a_4715_, lean_object* v_a_4716_, lean_object* v_a_4717_, lean_object* v_a_4718_, lean_object* v_a_4719_, lean_object* v_a_4720_){
_start:
{
lean_object* v_res_4721_; 
v_res_4721_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_lhs_4707_, v_rhs_4708_, v_proof_4709_, v_a_4710_, v_a_4711_, v_a_4712_, v_a_4713_, v_a_4714_, v_a_4715_, v_a_4716_, v_a_4717_, v_a_4718_, v_a_4719_);
lean_dec(v_a_4719_);
lean_dec_ref(v_a_4718_);
lean_dec(v_a_4717_);
lean_dec_ref(v_a_4716_);
lean_dec(v_a_4715_);
lean_dec_ref(v_a_4714_);
lean_dec(v_a_4713_);
lean_dec_ref(v_a_4712_);
lean_dec(v_a_4711_);
lean_dec(v_a_4710_);
return v_res_4721_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq(lean_object* v_lhs_4722_, lean_object* v_rhs_4723_, lean_object* v_proof_4724_, lean_object* v_a_4725_, lean_object* v_a_4726_, lean_object* v_a_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_, lean_object* v_a_4730_, lean_object* v_a_4731_, lean_object* v_a_4732_, lean_object* v_a_4733_, lean_object* v_a_4734_){
_start:
{
uint8_t v___x_4736_; lean_object* v___x_4737_; 
v___x_4736_ = 1;
v___x_4737_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4722_, v_rhs_4723_, v_proof_4724_, v___x_4736_, v_a_4725_, v_a_4726_, v_a_4727_, v_a_4728_, v_a_4729_, v_a_4730_, v_a_4731_, v_a_4732_, v_a_4733_, v_a_4734_);
return v___x_4737_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq___boxed(lean_object* v_lhs_4738_, lean_object* v_rhs_4739_, lean_object* v_proof_4740_, lean_object* v_a_4741_, lean_object* v_a_4742_, lean_object* v_a_4743_, lean_object* v_a_4744_, lean_object* v_a_4745_, lean_object* v_a_4746_, lean_object* v_a_4747_, lean_object* v_a_4748_, lean_object* v_a_4749_, lean_object* v_a_4750_, lean_object* v_a_4751_){
_start:
{
lean_object* v_res_4752_; 
v_res_4752_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq(v_lhs_4738_, v_rhs_4739_, v_proof_4740_, v_a_4741_, v_a_4742_, v_a_4743_, v_a_4744_, v_a_4745_, v_a_4746_, v_a_4747_, v_a_4748_, v_a_4749_, v_a_4750_);
lean_dec(v_a_4750_);
lean_dec_ref(v_a_4749_);
lean_dec(v_a_4748_);
lean_dec_ref(v_a_4747_);
lean_dec(v_a_4746_);
lean_dec_ref(v_a_4745_);
lean_dec(v_a_4744_);
lean_dec_ref(v_a_4743_);
lean_dec(v_a_4742_);
lean_dec(v_a_4741_);
return v_res_4752_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(lean_object* v_fact_4753_, lean_object* v_a_4754_){
_start:
{
lean_object* v___x_4756_; lean_object* v_toGoalState_4757_; lean_object* v_mvarId_4758_; lean_object* v___x_4760_; uint8_t v_isShared_4761_; uint8_t v_isSharedCheck_4800_; 
v___x_4756_ = lean_st_ref_take(v_a_4754_);
v_toGoalState_4757_ = lean_ctor_get(v___x_4756_, 0);
v_mvarId_4758_ = lean_ctor_get(v___x_4756_, 1);
v_isSharedCheck_4800_ = !lean_is_exclusive(v___x_4756_);
if (v_isSharedCheck_4800_ == 0)
{
v___x_4760_ = v___x_4756_;
v_isShared_4761_ = v_isSharedCheck_4800_;
goto v_resetjp_4759_;
}
else
{
lean_inc(v_mvarId_4758_);
lean_inc(v_toGoalState_4757_);
lean_dec(v___x_4756_);
v___x_4760_ = lean_box(0);
v_isShared_4761_ = v_isSharedCheck_4800_;
goto v_resetjp_4759_;
}
v_resetjp_4759_:
{
lean_object* v_nextDeclIdx_4762_; lean_object* v_enodeMap_4763_; lean_object* v_exprs_4764_; lean_object* v_parents_4765_; lean_object* v_congrTable_4766_; lean_object* v_appMap_4767_; lean_object* v_indicesFound_4768_; lean_object* v_toProcess_4769_; lean_object* v_internalizing_4770_; uint8_t v_inconsistent_4771_; lean_object* v_nextIdx_4772_; lean_object* v_newRawFacts_4773_; lean_object* v_facts_4774_; lean_object* v_extThms_4775_; lean_object* v_numExtInstances_4776_; lean_object* v_ematch_4777_; lean_object* v_inj_4778_; lean_object* v_split_4779_; lean_object* v_clean_4780_; lean_object* v_sstates_4781_; lean_object* v_goalStack_4782_; uint64_t v_introBase_4783_; lean_object* v_numIntros_4784_; lean_object* v_relevance_4785_; lean_object* v___x_4787_; uint8_t v_isShared_4788_; uint8_t v_isSharedCheck_4799_; 
v_nextDeclIdx_4762_ = lean_ctor_get(v_toGoalState_4757_, 0);
v_enodeMap_4763_ = lean_ctor_get(v_toGoalState_4757_, 1);
v_exprs_4764_ = lean_ctor_get(v_toGoalState_4757_, 2);
v_parents_4765_ = lean_ctor_get(v_toGoalState_4757_, 3);
v_congrTable_4766_ = lean_ctor_get(v_toGoalState_4757_, 4);
v_appMap_4767_ = lean_ctor_get(v_toGoalState_4757_, 5);
v_indicesFound_4768_ = lean_ctor_get(v_toGoalState_4757_, 6);
v_toProcess_4769_ = lean_ctor_get(v_toGoalState_4757_, 7);
v_internalizing_4770_ = lean_ctor_get(v_toGoalState_4757_, 8);
v_inconsistent_4771_ = lean_ctor_get_uint8(v_toGoalState_4757_, sizeof(void*)*22 + 8);
v_nextIdx_4772_ = lean_ctor_get(v_toGoalState_4757_, 9);
v_newRawFacts_4773_ = lean_ctor_get(v_toGoalState_4757_, 10);
v_facts_4774_ = lean_ctor_get(v_toGoalState_4757_, 11);
v_extThms_4775_ = lean_ctor_get(v_toGoalState_4757_, 12);
v_numExtInstances_4776_ = lean_ctor_get(v_toGoalState_4757_, 13);
v_ematch_4777_ = lean_ctor_get(v_toGoalState_4757_, 14);
v_inj_4778_ = lean_ctor_get(v_toGoalState_4757_, 15);
v_split_4779_ = lean_ctor_get(v_toGoalState_4757_, 16);
v_clean_4780_ = lean_ctor_get(v_toGoalState_4757_, 17);
v_sstates_4781_ = lean_ctor_get(v_toGoalState_4757_, 18);
v_goalStack_4782_ = lean_ctor_get(v_toGoalState_4757_, 19);
v_introBase_4783_ = lean_ctor_get_uint64(v_toGoalState_4757_, sizeof(void*)*22);
v_numIntros_4784_ = lean_ctor_get(v_toGoalState_4757_, 20);
v_relevance_4785_ = lean_ctor_get(v_toGoalState_4757_, 21);
v_isSharedCheck_4799_ = !lean_is_exclusive(v_toGoalState_4757_);
if (v_isSharedCheck_4799_ == 0)
{
v___x_4787_ = v_toGoalState_4757_;
v_isShared_4788_ = v_isSharedCheck_4799_;
goto v_resetjp_4786_;
}
else
{
lean_inc(v_relevance_4785_);
lean_inc(v_numIntros_4784_);
lean_inc(v_goalStack_4782_);
lean_inc(v_sstates_4781_);
lean_inc(v_clean_4780_);
lean_inc(v_split_4779_);
lean_inc(v_inj_4778_);
lean_inc(v_ematch_4777_);
lean_inc(v_numExtInstances_4776_);
lean_inc(v_extThms_4775_);
lean_inc(v_facts_4774_);
lean_inc(v_newRawFacts_4773_);
lean_inc(v_nextIdx_4772_);
lean_inc(v_internalizing_4770_);
lean_inc(v_toProcess_4769_);
lean_inc(v_indicesFound_4768_);
lean_inc(v_appMap_4767_);
lean_inc(v_congrTable_4766_);
lean_inc(v_parents_4765_);
lean_inc(v_exprs_4764_);
lean_inc(v_enodeMap_4763_);
lean_inc(v_nextDeclIdx_4762_);
lean_dec(v_toGoalState_4757_);
v___x_4787_ = lean_box(0);
v_isShared_4788_ = v_isSharedCheck_4799_;
goto v_resetjp_4786_;
}
v_resetjp_4786_:
{
lean_object* v___x_4789_; lean_object* v___x_4790_; lean_object* v___x_4792_; 
v___x_4789_ = lean_box(0);
v___x_4790_ = l_Lean_PersistentArray_push___redArg(v_facts_4774_, v_fact_4753_);
if (v_isShared_4788_ == 0)
{
lean_ctor_set(v___x_4787_, 11, v___x_4790_);
v___x_4792_ = v___x_4787_;
goto v_reusejp_4791_;
}
else
{
lean_object* v_reuseFailAlloc_4798_; 
v_reuseFailAlloc_4798_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4798_, 0, v_nextDeclIdx_4762_);
lean_ctor_set(v_reuseFailAlloc_4798_, 1, v_enodeMap_4763_);
lean_ctor_set(v_reuseFailAlloc_4798_, 2, v_exprs_4764_);
lean_ctor_set(v_reuseFailAlloc_4798_, 3, v_parents_4765_);
lean_ctor_set(v_reuseFailAlloc_4798_, 4, v_congrTable_4766_);
lean_ctor_set(v_reuseFailAlloc_4798_, 5, v_appMap_4767_);
lean_ctor_set(v_reuseFailAlloc_4798_, 6, v_indicesFound_4768_);
lean_ctor_set(v_reuseFailAlloc_4798_, 7, v_toProcess_4769_);
lean_ctor_set(v_reuseFailAlloc_4798_, 8, v_internalizing_4770_);
lean_ctor_set(v_reuseFailAlloc_4798_, 9, v_nextIdx_4772_);
lean_ctor_set(v_reuseFailAlloc_4798_, 10, v_newRawFacts_4773_);
lean_ctor_set(v_reuseFailAlloc_4798_, 11, v___x_4790_);
lean_ctor_set(v_reuseFailAlloc_4798_, 12, v_extThms_4775_);
lean_ctor_set(v_reuseFailAlloc_4798_, 13, v_numExtInstances_4776_);
lean_ctor_set(v_reuseFailAlloc_4798_, 14, v_ematch_4777_);
lean_ctor_set(v_reuseFailAlloc_4798_, 15, v_inj_4778_);
lean_ctor_set(v_reuseFailAlloc_4798_, 16, v_split_4779_);
lean_ctor_set(v_reuseFailAlloc_4798_, 17, v_clean_4780_);
lean_ctor_set(v_reuseFailAlloc_4798_, 18, v_sstates_4781_);
lean_ctor_set(v_reuseFailAlloc_4798_, 19, v_goalStack_4782_);
lean_ctor_set(v_reuseFailAlloc_4798_, 20, v_numIntros_4784_);
lean_ctor_set(v_reuseFailAlloc_4798_, 21, v_relevance_4785_);
lean_ctor_set_uint8(v_reuseFailAlloc_4798_, sizeof(void*)*22 + 8, v_inconsistent_4771_);
lean_ctor_set_uint64(v_reuseFailAlloc_4798_, sizeof(void*)*22, v_introBase_4783_);
v___x_4792_ = v_reuseFailAlloc_4798_;
goto v_reusejp_4791_;
}
v_reusejp_4791_:
{
lean_object* v___x_4794_; 
if (v_isShared_4761_ == 0)
{
lean_ctor_set(v___x_4760_, 0, v___x_4792_);
v___x_4794_ = v___x_4760_;
goto v_reusejp_4793_;
}
else
{
lean_object* v_reuseFailAlloc_4797_; 
v_reuseFailAlloc_4797_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4797_, 0, v___x_4792_);
lean_ctor_set(v_reuseFailAlloc_4797_, 1, v_mvarId_4758_);
v___x_4794_ = v_reuseFailAlloc_4797_;
goto v_reusejp_4793_;
}
v_reusejp_4793_:
{
lean_object* v___x_4795_; lean_object* v___x_4796_; 
v___x_4795_ = lean_st_ref_put(v_a_4754_, v___x_4794_);
v___x_4796_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4796_, 0, v___x_4789_);
return v___x_4796_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg___boxed(lean_object* v_fact_4801_, lean_object* v_a_4802_, lean_object* v_a_4803_){
_start:
{
lean_object* v_res_4804_; 
v_res_4804_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_4801_, v_a_4802_);
lean_dec(v_a_4802_);
return v_res_4804_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact(lean_object* v_fact_4805_, lean_object* v_a_4806_, lean_object* v_a_4807_, lean_object* v_a_4808_, lean_object* v_a_4809_, lean_object* v_a_4810_, lean_object* v_a_4811_, lean_object* v_a_4812_, lean_object* v_a_4813_, lean_object* v_a_4814_, lean_object* v_a_4815_){
_start:
{
lean_object* v___x_4817_; 
v___x_4817_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_4805_, v_a_4806_);
return v___x_4817_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___boxed(lean_object* v_fact_4818_, lean_object* v_a_4819_, lean_object* v_a_4820_, lean_object* v_a_4821_, lean_object* v_a_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_, lean_object* v_a_4825_, lean_object* v_a_4826_, lean_object* v_a_4827_, lean_object* v_a_4828_, lean_object* v_a_4829_){
_start:
{
lean_object* v_res_4830_; 
v_res_4830_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact(v_fact_4818_, v_a_4819_, v_a_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_, v_a_4825_, v_a_4826_, v_a_4827_, v_a_4828_);
lean_dec(v_a_4828_);
lean_dec_ref(v_a_4827_);
lean_dec(v_a_4826_);
lean_dec_ref(v_a_4825_);
lean_dec(v_a_4824_);
lean_dec_ref(v_a_4823_);
lean_dec(v_a_4822_);
lean_dec_ref(v_a_4821_);
lean_dec(v_a_4820_);
lean_dec(v_a_4819_);
return v_res_4830_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNewEq(lean_object* v_lhs_4831_, lean_object* v_rhs_4832_, lean_object* v_proof_4833_, lean_object* v_generation_4834_, lean_object* v_a_4835_, lean_object* v_a_4836_, lean_object* v_a_4837_, lean_object* v_a_4838_, lean_object* v_a_4839_, lean_object* v_a_4840_, lean_object* v_a_4841_, lean_object* v_a_4842_, lean_object* v_a_4843_, lean_object* v_a_4844_){
_start:
{
lean_object* v___x_4846_; 
lean_inc_ref(v_rhs_4832_);
lean_inc_ref(v_lhs_4831_);
v___x_4846_ = l_Lean_Meta_mkEq(v_lhs_4831_, v_rhs_4832_, v_a_4841_, v_a_4842_, v_a_4843_, v_a_4844_);
if (lean_ptr_tag(v___x_4846_) == 0)
{
lean_object* v_a_4847_; lean_object* v___x_4848_; lean_object* v___x_4850_; uint8_t v_isShared_4851_; uint8_t v_isSharedCheck_4858_; 
v_a_4847_ = lean_ctor_get(v___x_4846_, 0);
lean_inc_n(v_a_4847_, 2);
lean_dec_ref_known(v___x_4846_, 1);
v___x_4848_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_a_4847_, v_a_4835_);
v_isSharedCheck_4858_ = !lean_is_exclusive(v___x_4848_);
if (v_isSharedCheck_4858_ == 0)
{
lean_object* v_unused_4859_; 
v_unused_4859_ = lean_ctor_get(v___x_4848_, 0);
lean_dec(v_unused_4859_);
v___x_4850_ = v___x_4848_;
v_isShared_4851_ = v_isSharedCheck_4858_;
goto v_resetjp_4849_;
}
else
{
lean_dec(v___x_4848_);
v___x_4850_ = lean_box(0);
v_isShared_4851_ = v_isSharedCheck_4858_;
goto v_resetjp_4849_;
}
v_resetjp_4849_:
{
lean_object* v___x_4853_; 
if (v_isShared_4851_ == 0)
{
lean_ctor_set_tag(v___x_4850_, 1);
lean_ctor_set(v___x_4850_, 0, v_a_4847_);
v___x_4853_ = v___x_4850_;
goto v_reusejp_4852_;
}
else
{
lean_object* v_reuseFailAlloc_4857_; 
v_reuseFailAlloc_4857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4857_, 0, v_a_4847_);
v___x_4853_ = v_reuseFailAlloc_4857_;
goto v_reusejp_4852_;
}
v_reusejp_4852_:
{
lean_object* v___x_4854_; 
lean_inc_ref(v___x_4853_);
lean_inc(v_generation_4834_);
lean_inc_ref(v_lhs_4831_);
v___x_4854_ = lean_grind_internalize(v_lhs_4831_, v_generation_4834_, v___x_4853_, v_a_4835_, v_a_4836_, v_a_4837_, v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_, v_a_4843_, v_a_4844_);
if (lean_ptr_tag(v___x_4854_) == 0)
{
lean_object* v___x_4855_; 
lean_dec_ref_known(v___x_4854_, 1);
lean_inc_ref(v_rhs_4832_);
v___x_4855_ = lean_grind_internalize(v_rhs_4832_, v_generation_4834_, v___x_4853_, v_a_4835_, v_a_4836_, v_a_4837_, v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_, v_a_4843_, v_a_4844_);
if (lean_ptr_tag(v___x_4855_) == 0)
{
lean_object* v___x_4856_; 
lean_dec_ref_known(v___x_4855_, 1);
v___x_4856_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_lhs_4831_, v_rhs_4832_, v_proof_4833_, v_a_4835_, v_a_4836_, v_a_4837_, v_a_4838_, v_a_4839_, v_a_4840_, v_a_4841_, v_a_4842_, v_a_4843_, v_a_4844_);
return v___x_4856_;
}
else
{
lean_dec_ref(v_proof_4833_);
lean_dec_ref(v_rhs_4832_);
lean_dec_ref(v_lhs_4831_);
return v___x_4855_;
}
}
else
{
lean_dec_ref(v___x_4853_);
lean_dec(v_generation_4834_);
lean_dec_ref(v_proof_4833_);
lean_dec_ref(v_rhs_4832_);
lean_dec_ref(v_lhs_4831_);
return v___x_4854_;
}
}
}
}
else
{
lean_object* v_a_4860_; lean_object* v___x_4862_; uint8_t v_isShared_4863_; uint8_t v_isSharedCheck_4867_; 
lean_dec(v_generation_4834_);
lean_dec_ref(v_proof_4833_);
lean_dec_ref(v_rhs_4832_);
lean_dec_ref(v_lhs_4831_);
v_a_4860_ = lean_ctor_get(v___x_4846_, 0);
v_isSharedCheck_4867_ = !lean_is_exclusive(v___x_4846_);
if (v_isSharedCheck_4867_ == 0)
{
v___x_4862_ = v___x_4846_;
v_isShared_4863_ = v_isSharedCheck_4867_;
goto v_resetjp_4861_;
}
else
{
lean_inc(v_a_4860_);
lean_dec(v___x_4846_);
v___x_4862_ = lean_box(0);
v_isShared_4863_ = v_isSharedCheck_4867_;
goto v_resetjp_4861_;
}
v_resetjp_4861_:
{
lean_object* v___x_4865_; 
if (v_isShared_4863_ == 0)
{
v___x_4865_ = v___x_4862_;
goto v_reusejp_4864_;
}
else
{
lean_object* v_reuseFailAlloc_4866_; 
v_reuseFailAlloc_4866_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4866_, 0, v_a_4860_);
v___x_4865_ = v_reuseFailAlloc_4866_;
goto v_reusejp_4864_;
}
v_reusejp_4864_:
{
return v___x_4865_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNewEq___boxed(lean_object* v_lhs_4868_, lean_object* v_rhs_4869_, lean_object* v_proof_4870_, lean_object* v_generation_4871_, lean_object* v_a_4872_, lean_object* v_a_4873_, lean_object* v_a_4874_, lean_object* v_a_4875_, lean_object* v_a_4876_, lean_object* v_a_4877_, lean_object* v_a_4878_, lean_object* v_a_4879_, lean_object* v_a_4880_, lean_object* v_a_4881_, lean_object* v_a_4882_){
_start:
{
lean_object* v_res_4883_; 
v_res_4883_ = l_Lean_Meta_Grind_addNewEq(v_lhs_4868_, v_rhs_4869_, v_proof_4870_, v_generation_4871_, v_a_4872_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_, v_a_4878_, v_a_4879_, v_a_4880_, v_a_4881_);
lean_dec(v_a_4881_);
lean_dec_ref(v_a_4880_);
lean_dec(v_a_4879_);
lean_dec_ref(v_a_4878_);
lean_dec(v_a_4877_);
lean_dec_ref(v_a_4876_);
lean_dec(v_a_4875_);
lean_dec_ref(v_a_4874_);
lean_dec(v_a_4873_);
lean_dec(v_a_4872_);
return v_res_4883_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(lean_object* v_proof_4884_, lean_object* v_generation_4885_, lean_object* v_p_4886_, uint8_t v_isNeg_4887_, lean_object* v_a_4888_, lean_object* v_a_4889_, lean_object* v_a_4890_, lean_object* v_a_4891_, lean_object* v_a_4892_, lean_object* v_a_4893_, lean_object* v_a_4894_, lean_object* v_a_4895_, lean_object* v_a_4896_, lean_object* v_a_4897_){
_start:
{
lean_object* v___x_4899_; lean_object* v___x_4900_; 
v___x_4899_ = lean_box(0);
lean_inc_ref(v_p_4886_);
v___x_4900_ = lean_grind_internalize(v_p_4886_, v_generation_4885_, v___x_4899_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_, v_a_4897_);
if (lean_ptr_tag(v___x_4900_) == 0)
{
lean_dec_ref_known(v___x_4900_, 1);
if (v_isNeg_4887_ == 0)
{
lean_object* v___x_4901_; 
v___x_4901_ = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_4892_);
if (lean_ptr_tag(v___x_4901_) == 0)
{
lean_object* v_a_4902_; lean_object* v___x_4903_; 
v_a_4902_ = lean_ctor_get(v___x_4901_, 0);
lean_inc(v_a_4902_);
lean_dec_ref_known(v___x_4901_, 1);
v___x_4903_ = l_Lean_Meta_mkEqTrue(v_proof_4884_, v_a_4894_, v_a_4895_, v_a_4896_, v_a_4897_);
if (lean_ptr_tag(v___x_4903_) == 0)
{
lean_object* v_a_4904_; lean_object* v___x_4905_; 
v_a_4904_ = lean_ctor_get(v___x_4903_, 0);
lean_inc(v_a_4904_);
lean_dec_ref_known(v___x_4903_, 1);
v___x_4905_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4886_, v_a_4902_, v_a_4904_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_, v_a_4897_);
return v___x_4905_;
}
else
{
lean_object* v_a_4906_; lean_object* v___x_4908_; uint8_t v_isShared_4909_; uint8_t v_isSharedCheck_4913_; 
lean_dec(v_a_4902_);
lean_dec_ref(v_p_4886_);
v_a_4906_ = lean_ctor_get(v___x_4903_, 0);
v_isSharedCheck_4913_ = !lean_is_exclusive(v___x_4903_);
if (v_isSharedCheck_4913_ == 0)
{
v___x_4908_ = v___x_4903_;
v_isShared_4909_ = v_isSharedCheck_4913_;
goto v_resetjp_4907_;
}
else
{
lean_inc(v_a_4906_);
lean_dec(v___x_4903_);
v___x_4908_ = lean_box(0);
v_isShared_4909_ = v_isSharedCheck_4913_;
goto v_resetjp_4907_;
}
v_resetjp_4907_:
{
lean_object* v___x_4911_; 
if (v_isShared_4909_ == 0)
{
v___x_4911_ = v___x_4908_;
goto v_reusejp_4910_;
}
else
{
lean_object* v_reuseFailAlloc_4912_; 
v_reuseFailAlloc_4912_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4912_, 0, v_a_4906_);
v___x_4911_ = v_reuseFailAlloc_4912_;
goto v_reusejp_4910_;
}
v_reusejp_4910_:
{
return v___x_4911_;
}
}
}
}
else
{
lean_object* v_a_4914_; lean_object* v___x_4916_; uint8_t v_isShared_4917_; uint8_t v_isSharedCheck_4921_; 
lean_dec_ref(v_p_4886_);
lean_dec_ref(v_proof_4884_);
v_a_4914_ = lean_ctor_get(v___x_4901_, 0);
v_isSharedCheck_4921_ = !lean_is_exclusive(v___x_4901_);
if (v_isSharedCheck_4921_ == 0)
{
v___x_4916_ = v___x_4901_;
v_isShared_4917_ = v_isSharedCheck_4921_;
goto v_resetjp_4915_;
}
else
{
lean_inc(v_a_4914_);
lean_dec(v___x_4901_);
v___x_4916_ = lean_box(0);
v_isShared_4917_ = v_isSharedCheck_4921_;
goto v_resetjp_4915_;
}
v_resetjp_4915_:
{
lean_object* v___x_4919_; 
if (v_isShared_4917_ == 0)
{
v___x_4919_ = v___x_4916_;
goto v_reusejp_4918_;
}
else
{
lean_object* v_reuseFailAlloc_4920_; 
v_reuseFailAlloc_4920_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4920_, 0, v_a_4914_);
v___x_4919_ = v_reuseFailAlloc_4920_;
goto v_reusejp_4918_;
}
v_reusejp_4918_:
{
return v___x_4919_;
}
}
}
}
else
{
lean_object* v___x_4922_; 
v___x_4922_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_4892_);
if (lean_ptr_tag(v___x_4922_) == 0)
{
lean_object* v_a_4923_; lean_object* v___x_4924_; 
v_a_4923_ = lean_ctor_get(v___x_4922_, 0);
lean_inc(v_a_4923_);
lean_dec_ref_known(v___x_4922_, 1);
v___x_4924_ = l_Lean_Meta_mkEqFalse(v_proof_4884_, v_a_4894_, v_a_4895_, v_a_4896_, v_a_4897_);
if (lean_ptr_tag(v___x_4924_) == 0)
{
lean_object* v_a_4925_; lean_object* v___x_4926_; 
v_a_4925_ = lean_ctor_get(v___x_4924_, 0);
lean_inc(v_a_4925_);
lean_dec_ref_known(v___x_4924_, 1);
v___x_4926_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4886_, v_a_4923_, v_a_4925_, v_a_4888_, v_a_4889_, v_a_4890_, v_a_4891_, v_a_4892_, v_a_4893_, v_a_4894_, v_a_4895_, v_a_4896_, v_a_4897_);
return v___x_4926_;
}
else
{
lean_object* v_a_4927_; lean_object* v___x_4929_; uint8_t v_isShared_4930_; uint8_t v_isSharedCheck_4934_; 
lean_dec(v_a_4923_);
lean_dec_ref(v_p_4886_);
v_a_4927_ = lean_ctor_get(v___x_4924_, 0);
v_isSharedCheck_4934_ = !lean_is_exclusive(v___x_4924_);
if (v_isSharedCheck_4934_ == 0)
{
v___x_4929_ = v___x_4924_;
v_isShared_4930_ = v_isSharedCheck_4934_;
goto v_resetjp_4928_;
}
else
{
lean_inc(v_a_4927_);
lean_dec(v___x_4924_);
v___x_4929_ = lean_box(0);
v_isShared_4930_ = v_isSharedCheck_4934_;
goto v_resetjp_4928_;
}
v_resetjp_4928_:
{
lean_object* v___x_4932_; 
if (v_isShared_4930_ == 0)
{
v___x_4932_ = v___x_4929_;
goto v_reusejp_4931_;
}
else
{
lean_object* v_reuseFailAlloc_4933_; 
v_reuseFailAlloc_4933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4933_, 0, v_a_4927_);
v___x_4932_ = v_reuseFailAlloc_4933_;
goto v_reusejp_4931_;
}
v_reusejp_4931_:
{
return v___x_4932_;
}
}
}
}
else
{
lean_object* v_a_4935_; lean_object* v___x_4937_; uint8_t v_isShared_4938_; uint8_t v_isSharedCheck_4942_; 
lean_dec_ref(v_p_4886_);
lean_dec_ref(v_proof_4884_);
v_a_4935_ = lean_ctor_get(v___x_4922_, 0);
v_isSharedCheck_4942_ = !lean_is_exclusive(v___x_4922_);
if (v_isSharedCheck_4942_ == 0)
{
v___x_4937_ = v___x_4922_;
v_isShared_4938_ = v_isSharedCheck_4942_;
goto v_resetjp_4936_;
}
else
{
lean_inc(v_a_4935_);
lean_dec(v___x_4922_);
v___x_4937_ = lean_box(0);
v_isShared_4938_ = v_isSharedCheck_4942_;
goto v_resetjp_4936_;
}
v_resetjp_4936_:
{
lean_object* v___x_4940_; 
if (v_isShared_4938_ == 0)
{
v___x_4940_ = v___x_4937_;
goto v_reusejp_4939_;
}
else
{
lean_object* v_reuseFailAlloc_4941_; 
v_reuseFailAlloc_4941_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4941_, 0, v_a_4935_);
v___x_4940_ = v_reuseFailAlloc_4941_;
goto v_reusejp_4939_;
}
v_reusejp_4939_:
{
return v___x_4940_;
}
}
}
}
}
else
{
lean_dec_ref(v_p_4886_);
lean_dec_ref(v_proof_4884_);
return v___x_4900_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact___boxed(lean_object* v_proof_4943_, lean_object* v_generation_4944_, lean_object* v_p_4945_, lean_object* v_isNeg_4946_, lean_object* v_a_4947_, lean_object* v_a_4948_, lean_object* v_a_4949_, lean_object* v_a_4950_, lean_object* v_a_4951_, lean_object* v_a_4952_, lean_object* v_a_4953_, lean_object* v_a_4954_, lean_object* v_a_4955_, lean_object* v_a_4956_, lean_object* v_a_4957_){
_start:
{
uint8_t v_isNeg_boxed_4958_; lean_object* v_res_4959_; 
v_isNeg_boxed_4958_ = lean_unbox(v_isNeg_4946_);
v_res_4959_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4943_, v_generation_4944_, v_p_4945_, v_isNeg_boxed_4958_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_);
lean_dec(v_a_4956_);
lean_dec_ref(v_a_4955_);
lean_dec(v_a_4954_);
lean_dec_ref(v_a_4953_);
lean_dec(v_a_4952_);
lean_dec_ref(v_a_4951_);
lean_dec(v_a_4950_);
lean_dec_ref(v_a_4949_);
lean_dec(v_a_4948_);
lean_dec(v_a_4947_);
return v_res_4959_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(lean_object* v_proof_4960_, lean_object* v_generation_4961_, lean_object* v_p_4962_, lean_object* v_lhs_4963_, lean_object* v_rhs_4964_, uint8_t v_isNeg_4965_, uint8_t v_isHEq_4966_, lean_object* v_a_4967_, lean_object* v_a_4968_, lean_object* v_a_4969_, lean_object* v_a_4970_, lean_object* v_a_4971_, lean_object* v_a_4972_, lean_object* v_a_4973_, lean_object* v_a_4974_, lean_object* v_a_4975_, lean_object* v_a_4976_){
_start:
{
if (v_isNeg_4965_ == 0)
{
lean_object* v___x_4978_; lean_object* v___x_4979_; 
lean_inc_ref(v_p_4962_);
v___x_4978_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4978_, 0, v_p_4962_);
lean_inc_ref(v___x_4978_);
lean_inc(v_generation_4961_);
lean_inc_ref(v_lhs_4963_);
v___x_4979_ = lean_grind_internalize(v_lhs_4963_, v_generation_4961_, v___x_4978_, v_a_4967_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_, v_a_4975_, v_a_4976_);
if (lean_ptr_tag(v___x_4979_) == 0)
{
lean_object* v___x_4980_; 
lean_dec_ref_known(v___x_4979_, 1);
lean_inc_ref(v_rhs_4964_);
v___x_4980_ = lean_grind_internalize(v_rhs_4964_, v_generation_4961_, v___x_4978_, v_a_4967_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_, v_a_4975_, v_a_4976_);
if (lean_ptr_tag(v___x_4980_) == 0)
{
lean_object* v___x_4981_; lean_object* v___x_4982_; 
lean_dec_ref_known(v___x_4980_, 1);
v___x_4981_ = lean_box(0);
v___x_4982_ = l_Lean_Meta_Grind_Solvers_internalize(v_p_4962_, v___x_4981_, v_a_4967_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_, v_a_4975_, v_a_4976_);
if (lean_ptr_tag(v___x_4982_) == 0)
{
lean_object* v___x_4983_; 
lean_dec_ref_known(v___x_4982_, 1);
v___x_4983_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4963_, v_rhs_4964_, v_proof_4960_, v_isHEq_4966_, v_a_4967_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_, v_a_4975_, v_a_4976_);
return v___x_4983_;
}
else
{
lean_dec_ref(v_rhs_4964_);
lean_dec_ref(v_lhs_4963_);
lean_dec_ref(v_proof_4960_);
return v___x_4982_;
}
}
else
{
lean_dec_ref(v_rhs_4964_);
lean_dec_ref(v_lhs_4963_);
lean_dec_ref(v_p_4962_);
lean_dec_ref(v_proof_4960_);
return v___x_4980_;
}
}
else
{
lean_dec_ref_known(v___x_4978_, 1);
lean_dec_ref(v_rhs_4964_);
lean_dec_ref(v_lhs_4963_);
lean_dec_ref(v_p_4962_);
lean_dec(v_generation_4961_);
lean_dec_ref(v_proof_4960_);
return v___x_4979_;
}
}
else
{
lean_object* v___x_4984_; lean_object* v___x_4985_; 
lean_dec_ref(v_rhs_4964_);
lean_dec_ref(v_lhs_4963_);
v___x_4984_ = lean_box(0);
lean_inc_ref(v_p_4962_);
v___x_4985_ = lean_grind_internalize(v_p_4962_, v_generation_4961_, v___x_4984_, v_a_4967_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_, v_a_4975_, v_a_4976_);
if (lean_ptr_tag(v___x_4985_) == 0)
{
lean_object* v___x_4986_; 
lean_dec_ref_known(v___x_4985_, 1);
v___x_4986_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_4971_);
if (lean_ptr_tag(v___x_4986_) == 0)
{
lean_object* v_a_4987_; lean_object* v___x_4988_; 
v_a_4987_ = lean_ctor_get(v___x_4986_, 0);
lean_inc(v_a_4987_);
lean_dec_ref_known(v___x_4986_, 1);
v___x_4988_ = l_Lean_Meta_mkEqFalse(v_proof_4960_, v_a_4973_, v_a_4974_, v_a_4975_, v_a_4976_);
if (lean_ptr_tag(v___x_4988_) == 0)
{
lean_object* v_a_4989_; lean_object* v___x_4990_; 
v_a_4989_ = lean_ctor_get(v___x_4988_, 0);
lean_inc(v_a_4989_);
lean_dec_ref_known(v___x_4988_, 1);
v___x_4990_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4962_, v_a_4987_, v_a_4989_, v_a_4967_, v_a_4968_, v_a_4969_, v_a_4970_, v_a_4971_, v_a_4972_, v_a_4973_, v_a_4974_, v_a_4975_, v_a_4976_);
return v___x_4990_;
}
else
{
lean_object* v_a_4991_; lean_object* v___x_4993_; uint8_t v_isShared_4994_; uint8_t v_isSharedCheck_4998_; 
lean_dec(v_a_4987_);
lean_dec_ref(v_p_4962_);
v_a_4991_ = lean_ctor_get(v___x_4988_, 0);
v_isSharedCheck_4998_ = !lean_is_exclusive(v___x_4988_);
if (v_isSharedCheck_4998_ == 0)
{
v___x_4993_ = v___x_4988_;
v_isShared_4994_ = v_isSharedCheck_4998_;
goto v_resetjp_4992_;
}
else
{
lean_inc(v_a_4991_);
lean_dec(v___x_4988_);
v___x_4993_ = lean_box(0);
v_isShared_4994_ = v_isSharedCheck_4998_;
goto v_resetjp_4992_;
}
v_resetjp_4992_:
{
lean_object* v___x_4996_; 
if (v_isShared_4994_ == 0)
{
v___x_4996_ = v___x_4993_;
goto v_reusejp_4995_;
}
else
{
lean_object* v_reuseFailAlloc_4997_; 
v_reuseFailAlloc_4997_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4997_, 0, v_a_4991_);
v___x_4996_ = v_reuseFailAlloc_4997_;
goto v_reusejp_4995_;
}
v_reusejp_4995_:
{
return v___x_4996_;
}
}
}
}
else
{
lean_object* v_a_4999_; lean_object* v___x_5001_; uint8_t v_isShared_5002_; uint8_t v_isSharedCheck_5006_; 
lean_dec_ref(v_p_4962_);
lean_dec_ref(v_proof_4960_);
v_a_4999_ = lean_ctor_get(v___x_4986_, 0);
v_isSharedCheck_5006_ = !lean_is_exclusive(v___x_4986_);
if (v_isSharedCheck_5006_ == 0)
{
v___x_5001_ = v___x_4986_;
v_isShared_5002_ = v_isSharedCheck_5006_;
goto v_resetjp_5000_;
}
else
{
lean_inc(v_a_4999_);
lean_dec(v___x_4986_);
v___x_5001_ = lean_box(0);
v_isShared_5002_ = v_isSharedCheck_5006_;
goto v_resetjp_5000_;
}
v_resetjp_5000_:
{
lean_object* v___x_5004_; 
if (v_isShared_5002_ == 0)
{
v___x_5004_ = v___x_5001_;
goto v_reusejp_5003_;
}
else
{
lean_object* v_reuseFailAlloc_5005_; 
v_reuseFailAlloc_5005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5005_, 0, v_a_4999_);
v___x_5004_ = v_reuseFailAlloc_5005_;
goto v_reusejp_5003_;
}
v_reusejp_5003_:
{
return v___x_5004_;
}
}
}
}
else
{
lean_dec_ref(v_p_4962_);
lean_dec_ref(v_proof_4960_);
return v___x_4985_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq___boxed(lean_object** _args){
lean_object* v_proof_5007_ = _args[0];
lean_object* v_generation_5008_ = _args[1];
lean_object* v_p_5009_ = _args[2];
lean_object* v_lhs_5010_ = _args[3];
lean_object* v_rhs_5011_ = _args[4];
lean_object* v_isNeg_5012_ = _args[5];
lean_object* v_isHEq_5013_ = _args[6];
lean_object* v_a_5014_ = _args[7];
lean_object* v_a_5015_ = _args[8];
lean_object* v_a_5016_ = _args[9];
lean_object* v_a_5017_ = _args[10];
lean_object* v_a_5018_ = _args[11];
lean_object* v_a_5019_ = _args[12];
lean_object* v_a_5020_ = _args[13];
lean_object* v_a_5021_ = _args[14];
lean_object* v_a_5022_ = _args[15];
lean_object* v_a_5023_ = _args[16];
lean_object* v_a_5024_ = _args[17];
_start:
{
uint8_t v_isNeg_boxed_5025_; uint8_t v_isHEq_boxed_5026_; lean_object* v_res_5027_; 
v_isNeg_boxed_5025_ = lean_unbox(v_isNeg_5012_);
v_isHEq_boxed_5026_ = lean_unbox(v_isHEq_5013_);
v_res_5027_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_5007_, v_generation_5008_, v_p_5009_, v_lhs_5010_, v_rhs_5011_, v_isNeg_boxed_5025_, v_isHEq_boxed_5026_, v_a_5014_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_);
lean_dec(v_a_5023_);
lean_dec_ref(v_a_5022_);
lean_dec(v_a_5021_);
lean_dec_ref(v_a_5020_);
lean_dec(v_a_5019_);
lean_dec_ref(v_a_5018_);
lean_dec(v_a_5017_);
lean_dec_ref(v_a_5016_);
lean_dec(v_a_5015_);
lean_dec(v_a_5014_);
return v_res_5027_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(lean_object* v_proof_5031_, lean_object* v_generation_5032_, lean_object* v_p_5033_, uint8_t v_isNeg_5034_, lean_object* v_a_5035_, lean_object* v_a_5036_, lean_object* v_a_5037_, lean_object* v_a_5038_, lean_object* v_a_5039_, lean_object* v_a_5040_, lean_object* v_a_5041_, lean_object* v_a_5042_, lean_object* v_a_5043_, lean_object* v_a_5044_){
_start:
{
lean_object* v___x_5046_; 
lean_inc_ref(v_p_5033_);
v___x_5046_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_p_5033_, v_a_5042_);
if (lean_ptr_tag(v___x_5046_) == 0)
{
lean_object* v_a_5047_; lean_object* v___x_5048_; uint8_t v___x_5049_; 
v_a_5047_ = lean_ctor_get(v___x_5046_, 0);
lean_inc(v_a_5047_);
lean_dec_ref_known(v___x_5046_, 1);
v___x_5048_ = l_Lean_Expr_cleanupAnnotations(v_a_5047_);
lean_dec(v_a_5047_);
v___x_5049_ = l_Lean_Expr_isApp(v___x_5048_);
if (v___x_5049_ == 0)
{
lean_object* v___x_5050_; 
lean_dec_ref(v___x_5048_);
v___x_5050_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5031_, v_generation_5032_, v_p_5033_, v_isNeg_5034_, v_a_5035_, v_a_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_);
return v___x_5050_;
}
else
{
lean_object* v___x_5051_; uint8_t v___x_5052_; 
v___x_5051_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5048_);
v___x_5052_ = l_Lean_Expr_isApp(v___x_5051_);
if (v___x_5052_ == 0)
{
lean_object* v___x_5053_; 
lean_dec_ref(v___x_5051_);
lean_dec_ref(v___x_5048_);
v___x_5053_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5031_, v_generation_5032_, v_p_5033_, v_isNeg_5034_, v_a_5035_, v_a_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_);
return v___x_5053_;
}
else
{
lean_object* v___x_5054_; uint8_t v___x_5055_; 
v___x_5054_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5051_);
v___x_5055_ = l_Lean_Expr_isApp(v___x_5054_);
if (v___x_5055_ == 0)
{
lean_object* v___x_5056_; 
lean_dec_ref(v___x_5054_);
lean_dec_ref(v___x_5051_);
lean_dec_ref(v___x_5048_);
v___x_5056_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5031_, v_generation_5032_, v_p_5033_, v_isNeg_5034_, v_a_5035_, v_a_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_);
return v___x_5056_;
}
else
{
lean_object* v_arg_5057_; lean_object* v_arg_5058_; lean_object* v___x_5059_; lean_object* v___x_5060_; uint8_t v___x_5061_; 
v_arg_5057_ = lean_ctor_get(v___x_5048_, 1);
lean_inc_ref(v_arg_5057_);
lean_dec_ref(v___x_5048_);
v_arg_5058_ = lean_ctor_get(v___x_5054_, 1);
lean_inc_ref(v_arg_5058_);
v___x_5059_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5054_);
lean_dec_ref(v___x_5054_);
v___x_5060_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1));
v___x_5061_ = l_Lean_Expr_isConstOf(v___x_5059_, v___x_5060_);
if (v___x_5061_ == 0)
{
uint8_t v___x_5062_; 
lean_dec_ref(v___x_5051_);
v___x_5062_ = l_Lean_Expr_isApp(v___x_5059_);
if (v___x_5062_ == 0)
{
lean_object* v___x_5063_; 
lean_dec_ref(v___x_5059_);
lean_dec_ref(v_arg_5058_);
lean_dec_ref(v_arg_5057_);
v___x_5063_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5031_, v_generation_5032_, v_p_5033_, v_isNeg_5034_, v_a_5035_, v_a_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_);
return v___x_5063_;
}
else
{
lean_object* v___x_5064_; lean_object* v___x_5065_; uint8_t v___x_5066_; 
v___x_5064_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5059_);
lean_dec_ref(v___x_5059_);
v___x_5065_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1));
v___x_5066_ = l_Lean_Expr_isConstOf(v___x_5064_, v___x_5065_);
lean_dec_ref(v___x_5064_);
if (v___x_5066_ == 0)
{
lean_object* v___x_5067_; 
lean_dec_ref(v_arg_5058_);
lean_dec_ref(v_arg_5057_);
v___x_5067_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5031_, v_generation_5032_, v_p_5033_, v_isNeg_5034_, v_a_5035_, v_a_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_);
return v___x_5067_;
}
else
{
lean_object* v___x_5068_; 
v___x_5068_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_5031_, v_generation_5032_, v_p_5033_, v_arg_5058_, v_arg_5057_, v_isNeg_5034_, v___x_5066_, v_a_5035_, v_a_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_);
return v___x_5068_;
}
}
}
else
{
uint8_t v___x_5069_; 
lean_dec_ref(v___x_5059_);
v___x_5069_ = l_Lean_Expr_isProp(v_arg_5058_);
lean_dec_ref(v_arg_5058_);
if (v___x_5069_ == 0)
{
lean_object* v_arg_5070_; lean_object* v___x_5071_; 
v_arg_5070_ = lean_ctor_get(v___x_5051_, 1);
lean_inc_ref(v_arg_5070_);
lean_dec_ref(v___x_5051_);
v___x_5071_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_5031_, v_generation_5032_, v_p_5033_, v_arg_5070_, v_arg_5057_, v_isNeg_5034_, v___x_5069_, v_a_5035_, v_a_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_);
return v___x_5071_;
}
else
{
lean_object* v___x_5072_; 
lean_dec_ref(v_arg_5057_);
lean_dec_ref(v___x_5051_);
v___x_5072_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5031_, v_generation_5032_, v_p_5033_, v_isNeg_5034_, v_a_5035_, v_a_5036_, v_a_5037_, v_a_5038_, v_a_5039_, v_a_5040_, v_a_5041_, v_a_5042_, v_a_5043_, v_a_5044_);
return v___x_5072_;
}
}
}
}
}
}
else
{
lean_object* v_a_5073_; lean_object* v___x_5075_; uint8_t v_isShared_5076_; uint8_t v_isSharedCheck_5080_; 
lean_dec_ref(v_p_5033_);
lean_dec(v_generation_5032_);
lean_dec_ref(v_proof_5031_);
v_a_5073_ = lean_ctor_get(v___x_5046_, 0);
v_isSharedCheck_5080_ = !lean_is_exclusive(v___x_5046_);
if (v_isSharedCheck_5080_ == 0)
{
v___x_5075_ = v___x_5046_;
v_isShared_5076_ = v_isSharedCheck_5080_;
goto v_resetjp_5074_;
}
else
{
lean_inc(v_a_5073_);
lean_dec(v___x_5046_);
v___x_5075_ = lean_box(0);
v_isShared_5076_ = v_isSharedCheck_5080_;
goto v_resetjp_5074_;
}
v_resetjp_5074_:
{
lean_object* v___x_5078_; 
if (v_isShared_5076_ == 0)
{
v___x_5078_ = v___x_5075_;
goto v_reusejp_5077_;
}
else
{
lean_object* v_reuseFailAlloc_5079_; 
v_reuseFailAlloc_5079_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5079_, 0, v_a_5073_);
v___x_5078_ = v_reuseFailAlloc_5079_;
goto v_reusejp_5077_;
}
v_reusejp_5077_:
{
return v___x_5078_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___boxed(lean_object* v_proof_5081_, lean_object* v_generation_5082_, lean_object* v_p_5083_, lean_object* v_isNeg_5084_, lean_object* v_a_5085_, lean_object* v_a_5086_, lean_object* v_a_5087_, lean_object* v_a_5088_, lean_object* v_a_5089_, lean_object* v_a_5090_, lean_object* v_a_5091_, lean_object* v_a_5092_, lean_object* v_a_5093_, lean_object* v_a_5094_, lean_object* v_a_5095_){
_start:
{
uint8_t v_isNeg_boxed_5096_; lean_object* v_res_5097_; 
v_isNeg_boxed_5096_ = lean_unbox(v_isNeg_5084_);
v_res_5097_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_5081_, v_generation_5082_, v_p_5083_, v_isNeg_boxed_5096_, v_a_5085_, v_a_5086_, v_a_5087_, v_a_5088_, v_a_5089_, v_a_5090_, v_a_5091_, v_a_5092_, v_a_5093_, v_a_5094_);
lean_dec(v_a_5094_);
lean_dec_ref(v_a_5093_);
lean_dec(v_a_5092_);
lean_dec_ref(v_a_5091_);
lean_dec(v_a_5090_);
lean_dec_ref(v_a_5089_);
lean_dec(v_a_5088_);
lean_dec_ref(v_a_5087_);
lean_dec(v_a_5086_);
lean_dec(v_a_5085_);
return v_res_5097_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4(void){
_start:
{
lean_object* v___x_5105_; lean_object* v___x_5106_; lean_object* v___x_5107_; 
v___x_5105_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3));
v___x_5106_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_5107_ = l_Lean_Name_append(v___x_5106_, v___x_5105_);
return v___x_5107_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(lean_object* v_fact_5108_, lean_object* v_proof_5109_, lean_object* v_generation_5110_, lean_object* v_a_5111_, lean_object* v_a_5112_, lean_object* v_a_5113_, lean_object* v_a_5114_, lean_object* v_a_5115_, lean_object* v_a_5116_, lean_object* v_a_5117_, lean_object* v_a_5118_, lean_object* v_a_5119_, lean_object* v_a_5120_){
_start:
{
lean_object* v___y_5123_; lean_object* v___y_5124_; lean_object* v___y_5125_; lean_object* v___y_5126_; lean_object* v___y_5127_; lean_object* v___y_5128_; lean_object* v___y_5129_; lean_object* v___y_5130_; lean_object* v___y_5131_; lean_object* v___y_5132_; lean_object* v___y_5136_; lean_object* v___y_5137_; lean_object* v___y_5138_; lean_object* v___y_5139_; lean_object* v___y_5140_; lean_object* v___y_5141_; lean_object* v___y_5142_; lean_object* v___y_5143_; lean_object* v___y_5144_; lean_object* v___y_5145_; lean_object* v___x_5153_; lean_object* v_toCold_5154_; lean_object* v_options_5155_; uint8_t v_hasTrace_5156_; 
lean_inc_ref(v_fact_5108_);
v___x_5153_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_5108_, v_a_5111_);
lean_dec_ref(v___x_5153_);
v_toCold_5154_ = lean_ctor_get(v_a_5119_, 0);
v_options_5155_ = lean_ctor_get(v_toCold_5154_, 2);
v_hasTrace_5156_ = lean_ctor_get_uint8(v_options_5155_, sizeof(void*)*1);
if (v_hasTrace_5156_ == 0)
{
v___y_5136_ = v_a_5111_;
v___y_5137_ = v_a_5112_;
v___y_5138_ = v_a_5113_;
v___y_5139_ = v_a_5114_;
v___y_5140_ = v_a_5115_;
v___y_5141_ = v_a_5116_;
v___y_5142_ = v_a_5117_;
v___y_5143_ = v_a_5118_;
v___y_5144_ = v_a_5119_;
v___y_5145_ = v_a_5120_;
goto v___jp_5135_;
}
else
{
lean_object* v_inheritedTraceOptions_5157_; lean_object* v___x_5158_; lean_object* v___x_5159_; uint8_t v___x_5160_; 
v_inheritedTraceOptions_5157_ = lean_ctor_get(v_toCold_5154_, 11);
v___x_5158_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3));
v___x_5159_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4);
v___x_5160_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5157_, v_options_5155_, v___x_5159_);
if (v___x_5160_ == 0)
{
v___y_5136_ = v_a_5111_;
v___y_5137_ = v_a_5112_;
v___y_5138_ = v_a_5113_;
v___y_5139_ = v_a_5114_;
v___y_5140_ = v_a_5115_;
v___y_5141_ = v_a_5116_;
v___y_5142_ = v_a_5117_;
v___y_5143_ = v_a_5118_;
v___y_5144_ = v_a_5119_;
v___y_5145_ = v_a_5120_;
goto v___jp_5135_;
}
else
{
lean_object* v___x_5161_; 
v___x_5161_ = l_Lean_Meta_Grind_updateLastTag(v_a_5111_, v_a_5112_, v_a_5113_, v_a_5114_, v_a_5115_, v_a_5116_, v_a_5117_, v_a_5118_, v_a_5119_, v_a_5120_);
if (lean_ptr_tag(v___x_5161_) == 0)
{
lean_object* v___x_5162_; lean_object* v___x_5163_; 
lean_dec_ref_known(v___x_5161_, 1);
lean_inc_ref(v_fact_5108_);
v___x_5162_ = l_Lean_MessageData_ofExpr(v_fact_5108_);
v___x_5163_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_5158_, v___x_5162_, v_a_5117_, v_a_5118_, v_a_5119_, v_a_5120_);
if (lean_ptr_tag(v___x_5163_) == 0)
{
lean_dec_ref_known(v___x_5163_, 1);
v___y_5136_ = v_a_5111_;
v___y_5137_ = v_a_5112_;
v___y_5138_ = v_a_5113_;
v___y_5139_ = v_a_5114_;
v___y_5140_ = v_a_5115_;
v___y_5141_ = v_a_5116_;
v___y_5142_ = v_a_5117_;
v___y_5143_ = v_a_5118_;
v___y_5144_ = v_a_5119_;
v___y_5145_ = v_a_5120_;
goto v___jp_5135_;
}
else
{
lean_dec(v_generation_5110_);
lean_dec_ref(v_proof_5109_);
lean_dec_ref(v_fact_5108_);
return v___x_5163_;
}
}
else
{
lean_dec(v_generation_5110_);
lean_dec_ref(v_proof_5109_);
lean_dec_ref(v_fact_5108_);
return v___x_5161_;
}
}
}
v___jp_5122_:
{
uint8_t v___x_5133_; lean_object* v___x_5134_; 
v___x_5133_ = 0;
v___x_5134_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_5109_, v_generation_5110_, v_fact_5108_, v___x_5133_, v___y_5123_, v___y_5124_, v___y_5125_, v___y_5126_, v___y_5127_, v___y_5128_, v___y_5129_, v___y_5130_, v___y_5131_, v___y_5132_);
return v___x_5134_;
}
v___jp_5135_:
{
lean_object* v___x_5146_; uint8_t v___x_5147_; 
v___x_5146_ = l_Lean_Expr_cleanupAnnotations(v_fact_5108_);
v___x_5147_ = l_Lean_Expr_isApp(v___x_5146_);
if (v___x_5147_ == 0)
{
lean_dec_ref(v___x_5146_);
v___y_5123_ = v___y_5136_;
v___y_5124_ = v___y_5137_;
v___y_5125_ = v___y_5138_;
v___y_5126_ = v___y_5139_;
v___y_5127_ = v___y_5140_;
v___y_5128_ = v___y_5141_;
v___y_5129_ = v___y_5142_;
v___y_5130_ = v___y_5143_;
v___y_5131_ = v___y_5144_;
v___y_5132_ = v___y_5145_;
goto v___jp_5122_;
}
else
{
lean_object* v___x_5148_; lean_object* v___x_5149_; uint8_t v___x_5150_; 
v___x_5148_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5146_);
v___x_5149_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__1));
v___x_5150_ = l_Lean_Expr_isConstOf(v___x_5148_, v___x_5149_);
lean_dec_ref(v___x_5148_);
if (v___x_5150_ == 0)
{
lean_dec_ref(v___x_5146_);
v___y_5123_ = v___y_5136_;
v___y_5124_ = v___y_5137_;
v___y_5125_ = v___y_5138_;
v___y_5126_ = v___y_5139_;
v___y_5127_ = v___y_5140_;
v___y_5128_ = v___y_5141_;
v___y_5129_ = v___y_5142_;
v___y_5130_ = v___y_5143_;
v___y_5131_ = v___y_5144_;
v___y_5132_ = v___y_5145_;
goto v___jp_5122_;
}
else
{
lean_object* v_arg_5151_; lean_object* v___x_5152_; 
lean_dec_ref(v_fact_5108_);
v_arg_5151_ = lean_ctor_get(v___x_5146_, 1);
lean_inc_ref(v_arg_5151_);
lean_dec_ref(v___x_5146_);
v___x_5152_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_5109_, v_generation_5110_, v_arg_5151_, v___x_5150_, v___y_5136_, v___y_5137_, v___y_5138_, v___y_5139_, v___y_5140_, v___y_5141_, v___y_5142_, v___y_5143_, v___y_5144_, v___y_5145_);
return v___x_5152_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___boxed(lean_object* v_fact_5164_, lean_object* v_proof_5165_, lean_object* v_generation_5166_, lean_object* v_a_5167_, lean_object* v_a_5168_, lean_object* v_a_5169_, lean_object* v_a_5170_, lean_object* v_a_5171_, lean_object* v_a_5172_, lean_object* v_a_5173_, lean_object* v_a_5174_, lean_object* v_a_5175_, lean_object* v_a_5176_, lean_object* v_a_5177_){
_start:
{
lean_object* v_res_5178_; 
v_res_5178_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_fact_5164_, v_proof_5165_, v_generation_5166_, v_a_5167_, v_a_5168_, v_a_5169_, v_a_5170_, v_a_5171_, v_a_5172_, v_a_5173_, v_a_5174_, v_a_5175_, v_a_5176_);
lean_dec(v_a_5176_);
lean_dec_ref(v_a_5175_);
lean_dec(v_a_5174_);
lean_dec_ref(v_a_5173_);
lean_dec(v_a_5172_);
lean_dec_ref(v_a_5171_);
lean_dec(v_a_5170_);
lean_dec_ref(v_a_5169_);
lean_dec(v_a_5168_);
lean_dec(v_a_5167_);
return v_res_5178_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(lean_object* v___y_5182_, lean_object* v___y_5183_, lean_object* v___y_5184_, lean_object* v___y_5185_, lean_object* v___y_5186_, lean_object* v___y_5187_, lean_object* v___y_5188_, lean_object* v___y_5189_, lean_object* v___y_5190_, lean_object* v___y_5191_){
_start:
{
lean_object* v___x_5193_; 
v___x_5193_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_5182_);
if (lean_ptr_tag(v___x_5193_) == 0)
{
lean_object* v_a_5194_; uint8_t v___x_5195_; 
v_a_5194_ = lean_ctor_get(v___x_5193_, 0);
lean_inc(v_a_5194_);
lean_dec_ref_known(v___x_5193_, 1);
v___x_5195_ = lean_unbox(v_a_5194_);
if (v___x_5195_ == 0)
{
lean_object* v___x_5196_; lean_object* v___x_5197_; 
v___x_5196_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0));
v___x_5197_ = l_Lean_Core_checkSystem(v___x_5196_, v___y_5190_, v___y_5191_);
if (lean_ptr_tag(v___x_5197_) == 0)
{
lean_object* v___x_5198_; 
lean_dec_ref_known(v___x_5197_, 1);
v___x_5198_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v___y_5182_);
if (lean_ptr_tag(v___x_5198_) == 0)
{
lean_object* v_a_5199_; lean_object* v___x_5201_; uint8_t v_isShared_5202_; uint8_t v_isSharedCheck_5297_; 
v_a_5199_ = lean_ctor_get(v___x_5198_, 0);
v_isSharedCheck_5297_ = !lean_is_exclusive(v___x_5198_);
if (v_isSharedCheck_5297_ == 0)
{
v___x_5201_ = v___x_5198_;
v_isShared_5202_ = v_isSharedCheck_5297_;
goto v_resetjp_5200_;
}
else
{
lean_inc(v_a_5199_);
lean_dec(v___x_5198_);
v___x_5201_ = lean_box(0);
v_isShared_5202_ = v_isSharedCheck_5297_;
goto v_resetjp_5200_;
}
v_resetjp_5200_:
{
if (lean_obj_tag(v_a_5199_) == 1)
{
lean_object* v_val_5203_; 
lean_del_object(v___x_5201_);
v_val_5203_ = lean_ctor_get(v_a_5199_, 0);
lean_inc(v_val_5203_);
lean_dec_ref_known(v_a_5199_, 1);
switch(lean_obj_tag(v_val_5203_))
{
case 0:
{
lean_object* v_lhs_5204_; lean_object* v_rhs_5205_; lean_object* v_proof_5206_; uint8_t v_isHEq_5207_; lean_object* v___x_5208_; 
lean_dec(v_a_5194_);
v_lhs_5204_ = lean_ctor_get(v_val_5203_, 0);
lean_inc_ref(v_lhs_5204_);
v_rhs_5205_ = lean_ctor_get(v_val_5203_, 1);
lean_inc_ref(v_rhs_5205_);
v_proof_5206_ = lean_ctor_get(v_val_5203_, 2);
lean_inc_ref(v_proof_5206_);
v_isHEq_5207_ = lean_ctor_get_uint8(v_val_5203_, sizeof(void*)*3);
lean_dec_ref_known(v_val_5203_, 3);
v___x_5208_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_5204_, v_rhs_5205_, v_proof_5206_, v_isHEq_5207_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_);
if (lean_ptr_tag(v___x_5208_) == 0)
{
lean_dec_ref_known(v___x_5208_, 1);
goto _start;
}
else
{
lean_object* v_a_5210_; lean_object* v___x_5212_; uint8_t v_isShared_5213_; uint8_t v_isSharedCheck_5217_; 
v_a_5210_ = lean_ctor_get(v___x_5208_, 0);
v_isSharedCheck_5217_ = !lean_is_exclusive(v___x_5208_);
if (v_isSharedCheck_5217_ == 0)
{
v___x_5212_ = v___x_5208_;
v_isShared_5213_ = v_isSharedCheck_5217_;
goto v_resetjp_5211_;
}
else
{
lean_inc(v_a_5210_);
lean_dec(v___x_5208_);
v___x_5212_ = lean_box(0);
v_isShared_5213_ = v_isSharedCheck_5217_;
goto v_resetjp_5211_;
}
v_resetjp_5211_:
{
lean_object* v___x_5215_; 
if (v_isShared_5213_ == 0)
{
v___x_5215_ = v___x_5212_;
goto v_reusejp_5214_;
}
else
{
lean_object* v_reuseFailAlloc_5216_; 
v_reuseFailAlloc_5216_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5216_, 0, v_a_5210_);
v___x_5215_ = v_reuseFailAlloc_5216_;
goto v_reusejp_5214_;
}
v_reusejp_5214_:
{
return v___x_5215_;
}
}
}
}
case 1:
{
lean_object* v_prop_5218_; lean_object* v_proof_5219_; lean_object* v_generation_5220_; lean_object* v___x_5221_; 
lean_dec(v_a_5194_);
v_prop_5218_ = lean_ctor_get(v_val_5203_, 0);
lean_inc_ref(v_prop_5218_);
v_proof_5219_ = lean_ctor_get(v_val_5203_, 1);
lean_inc_ref(v_proof_5219_);
v_generation_5220_ = lean_ctor_get(v_val_5203_, 2);
lean_inc(v_generation_5220_);
lean_dec_ref_known(v_val_5203_, 3);
v___x_5221_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_prop_5218_, v_proof_5219_, v_generation_5220_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_);
if (lean_ptr_tag(v___x_5221_) == 0)
{
lean_dec_ref_known(v___x_5221_, 1);
goto _start;
}
else
{
lean_object* v_a_5223_; lean_object* v___x_5225_; uint8_t v_isShared_5226_; uint8_t v_isSharedCheck_5230_; 
v_a_5223_ = lean_ctor_get(v___x_5221_, 0);
v_isSharedCheck_5230_ = !lean_is_exclusive(v___x_5221_);
if (v_isSharedCheck_5230_ == 0)
{
v___x_5225_ = v___x_5221_;
v_isShared_5226_ = v_isSharedCheck_5230_;
goto v_resetjp_5224_;
}
else
{
lean_inc(v_a_5223_);
lean_dec(v___x_5221_);
v___x_5225_ = lean_box(0);
v_isShared_5226_ = v_isSharedCheck_5230_;
goto v_resetjp_5224_;
}
v_resetjp_5224_:
{
lean_object* v___x_5228_; 
if (v_isShared_5226_ == 0)
{
v___x_5228_ = v___x_5225_;
goto v_reusejp_5227_;
}
else
{
lean_object* v_reuseFailAlloc_5229_; 
v_reuseFailAlloc_5229_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5229_, 0, v_a_5223_);
v___x_5228_ = v_reuseFailAlloc_5229_;
goto v_reusejp_5227_;
}
v_reusejp_5227_:
{
return v___x_5228_;
}
}
}
}
case 2:
{
lean_object* v_e_5231_; lean_object* v___x_5232_; 
lean_dec(v_a_5194_);
v_e_5231_ = lean_ctor_get(v_val_5203_, 0);
lean_inc_ref(v_e_5231_);
lean_dec_ref_known(v_val_5203_, 1);
v___x_5232_ = l_Lean_Meta_Grind_propagateUp(v_e_5231_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_);
if (lean_ptr_tag(v___x_5232_) == 0)
{
lean_dec_ref_known(v___x_5232_, 1);
goto _start;
}
else
{
lean_object* v_a_5234_; lean_object* v___x_5236_; uint8_t v_isShared_5237_; uint8_t v_isSharedCheck_5241_; 
v_a_5234_ = lean_ctor_get(v___x_5232_, 0);
v_isSharedCheck_5241_ = !lean_is_exclusive(v___x_5232_);
if (v_isSharedCheck_5241_ == 0)
{
v___x_5236_ = v___x_5232_;
v_isShared_5237_ = v_isSharedCheck_5241_;
goto v_resetjp_5235_;
}
else
{
lean_inc(v_a_5234_);
lean_dec(v___x_5232_);
v___x_5236_ = lean_box(0);
v_isShared_5237_ = v_isSharedCheck_5241_;
goto v_resetjp_5235_;
}
v_resetjp_5235_:
{
lean_object* v___x_5239_; 
if (v_isShared_5237_ == 0)
{
v___x_5239_ = v___x_5236_;
goto v_reusejp_5238_;
}
else
{
lean_object* v_reuseFailAlloc_5240_; 
v_reuseFailAlloc_5240_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5240_, 0, v_a_5234_);
v___x_5239_ = v_reuseFailAlloc_5240_;
goto v_reusejp_5238_;
}
v_reusejp_5238_:
{
return v___x_5239_;
}
}
}
}
case 3:
{
lean_object* v_lhs_5242_; lean_object* v_rhs_5243_; lean_object* v_proof_5244_; lean_object* v_generation_5245_; lean_object* v___x_5246_; lean_object* v___x_5247_; 
v_lhs_5242_ = lean_ctor_get(v_val_5203_, 0);
lean_inc_ref(v_lhs_5242_);
v_rhs_5243_ = lean_ctor_get(v_val_5203_, 1);
lean_inc_ref_n(v_rhs_5243_, 2);
v_proof_5244_ = lean_ctor_get(v_val_5203_, 2);
lean_inc_ref(v_proof_5244_);
v_generation_5245_ = lean_ctor_get(v_val_5203_, 3);
lean_inc(v_generation_5245_);
lean_dec_ref_known(v_val_5203_, 4);
v___x_5246_ = lean_box(0);
v___x_5247_ = lean_grind_internalize(v_rhs_5243_, v_generation_5245_, v___x_5246_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_);
if (lean_ptr_tag(v___x_5247_) == 0)
{
uint8_t v___x_5248_; lean_object* v___x_5249_; 
lean_dec_ref_known(v___x_5247_, 1);
v___x_5248_ = lean_unbox(v_a_5194_);
lean_dec(v_a_5194_);
v___x_5249_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_5242_, v_rhs_5243_, v_proof_5244_, v___x_5248_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_);
if (lean_ptr_tag(v___x_5249_) == 0)
{
lean_dec_ref_known(v___x_5249_, 1);
goto _start;
}
else
{
lean_object* v_a_5251_; lean_object* v___x_5253_; uint8_t v_isShared_5254_; uint8_t v_isSharedCheck_5258_; 
v_a_5251_ = lean_ctor_get(v___x_5249_, 0);
v_isSharedCheck_5258_ = !lean_is_exclusive(v___x_5249_);
if (v_isSharedCheck_5258_ == 0)
{
v___x_5253_ = v___x_5249_;
v_isShared_5254_ = v_isSharedCheck_5258_;
goto v_resetjp_5252_;
}
else
{
lean_inc(v_a_5251_);
lean_dec(v___x_5249_);
v___x_5253_ = lean_box(0);
v_isShared_5254_ = v_isSharedCheck_5258_;
goto v_resetjp_5252_;
}
v_resetjp_5252_:
{
lean_object* v___x_5256_; 
if (v_isShared_5254_ == 0)
{
v___x_5256_ = v___x_5253_;
goto v_reusejp_5255_;
}
else
{
lean_object* v_reuseFailAlloc_5257_; 
v_reuseFailAlloc_5257_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5257_, 0, v_a_5251_);
v___x_5256_ = v_reuseFailAlloc_5257_;
goto v_reusejp_5255_;
}
v_reusejp_5255_:
{
return v___x_5256_;
}
}
}
}
else
{
lean_object* v_a_5259_; lean_object* v___x_5261_; uint8_t v_isShared_5262_; uint8_t v_isSharedCheck_5266_; 
lean_dec_ref(v_proof_5244_);
lean_dec_ref(v_rhs_5243_);
lean_dec_ref(v_lhs_5242_);
lean_dec(v_a_5194_);
v_a_5259_ = lean_ctor_get(v___x_5247_, 0);
v_isSharedCheck_5266_ = !lean_is_exclusive(v___x_5247_);
if (v_isSharedCheck_5266_ == 0)
{
v___x_5261_ = v___x_5247_;
v_isShared_5262_ = v_isSharedCheck_5266_;
goto v_resetjp_5260_;
}
else
{
lean_inc(v_a_5259_);
lean_dec(v___x_5247_);
v___x_5261_ = lean_box(0);
v_isShared_5262_ = v_isSharedCheck_5266_;
goto v_resetjp_5260_;
}
v_resetjp_5260_:
{
lean_object* v___x_5264_; 
if (v_isShared_5262_ == 0)
{
v___x_5264_ = v___x_5261_;
goto v_reusejp_5263_;
}
else
{
lean_object* v_reuseFailAlloc_5265_; 
v_reuseFailAlloc_5265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5265_, 0, v_a_5259_);
v___x_5264_ = v_reuseFailAlloc_5265_;
goto v_reusejp_5263_;
}
v_reusejp_5263_:
{
return v___x_5264_;
}
}
}
}
case 4:
{
lean_object* v_solverId_5267_; lean_object* v_lhs_5268_; lean_object* v_rhs_5269_; lean_object* v___x_5270_; 
lean_dec(v_a_5194_);
v_solverId_5267_ = lean_ctor_get(v_val_5203_, 0);
lean_inc(v_solverId_5267_);
v_lhs_5268_ = lean_ctor_get(v_val_5203_, 1);
lean_inc_ref(v_lhs_5268_);
v_rhs_5269_ = lean_ctor_get(v_val_5203_, 2);
lean_inc_ref(v_rhs_5269_);
lean_dec_ref_known(v_val_5203_, 3);
v___x_5270_ = l_Lean_Meta_Grind_Solvers_newEq(v_solverId_5267_, v_lhs_5268_, v_rhs_5269_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_);
lean_dec(v_solverId_5267_);
if (lean_ptr_tag(v___x_5270_) == 0)
{
lean_dec_ref_known(v___x_5270_, 1);
goto _start;
}
else
{
lean_object* v_a_5272_; lean_object* v___x_5274_; uint8_t v_isShared_5275_; uint8_t v_isSharedCheck_5279_; 
v_a_5272_ = lean_ctor_get(v___x_5270_, 0);
v_isSharedCheck_5279_ = !lean_is_exclusive(v___x_5270_);
if (v_isSharedCheck_5279_ == 0)
{
v___x_5274_ = v___x_5270_;
v_isShared_5275_ = v_isSharedCheck_5279_;
goto v_resetjp_5273_;
}
else
{
lean_inc(v_a_5272_);
lean_dec(v___x_5270_);
v___x_5274_ = lean_box(0);
v_isShared_5275_ = v_isSharedCheck_5279_;
goto v_resetjp_5273_;
}
v_resetjp_5273_:
{
lean_object* v___x_5277_; 
if (v_isShared_5275_ == 0)
{
v___x_5277_ = v___x_5274_;
goto v_reusejp_5276_;
}
else
{
lean_object* v_reuseFailAlloc_5278_; 
v_reuseFailAlloc_5278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5278_, 0, v_a_5272_);
v___x_5277_ = v_reuseFailAlloc_5278_;
goto v_reusejp_5276_;
}
v_reusejp_5276_:
{
return v___x_5277_;
}
}
}
}
case 5:
{
lean_object* v_solverId_5280_; lean_object* v_lhs_5281_; lean_object* v_rhs_5282_; lean_object* v___x_5283_; 
lean_dec(v_a_5194_);
v_solverId_5280_ = lean_ctor_get(v_val_5203_, 0);
lean_inc(v_solverId_5280_);
v_lhs_5281_ = lean_ctor_get(v_val_5203_, 1);
lean_inc_ref(v_lhs_5281_);
v_rhs_5282_ = lean_ctor_get(v_val_5203_, 2);
lean_inc_ref(v_rhs_5282_);
lean_dec_ref_known(v_val_5203_, 3);
v___x_5283_ = l_Lean_Meta_Grind_Solvers_newDiseq(v_solverId_5280_, v_lhs_5281_, v_rhs_5282_, v___y_5182_, v___y_5183_, v___y_5184_, v___y_5185_, v___y_5186_, v___y_5187_, v___y_5188_, v___y_5189_, v___y_5190_, v___y_5191_);
lean_dec(v_solverId_5280_);
if (lean_ptr_tag(v___x_5283_) == 0)
{
lean_dec_ref_known(v___x_5283_, 1);
goto _start;
}
else
{
lean_object* v_a_5285_; lean_object* v___x_5287_; uint8_t v_isShared_5288_; uint8_t v_isSharedCheck_5292_; 
v_a_5285_ = lean_ctor_get(v___x_5283_, 0);
v_isSharedCheck_5292_ = !lean_is_exclusive(v___x_5283_);
if (v_isSharedCheck_5292_ == 0)
{
v___x_5287_ = v___x_5283_;
v_isShared_5288_ = v_isSharedCheck_5292_;
goto v_resetjp_5286_;
}
else
{
lean_inc(v_a_5285_);
lean_dec(v___x_5283_);
v___x_5287_ = lean_box(0);
v_isShared_5288_ = v_isSharedCheck_5292_;
goto v_resetjp_5286_;
}
v_resetjp_5286_:
{
lean_object* v___x_5290_; 
if (v_isShared_5288_ == 0)
{
v___x_5290_ = v___x_5287_;
goto v_reusejp_5289_;
}
else
{
lean_object* v_reuseFailAlloc_5291_; 
v_reuseFailAlloc_5291_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5291_, 0, v_a_5285_);
v___x_5290_ = v_reuseFailAlloc_5291_;
goto v_reusejp_5289_;
}
v_reusejp_5289_:
{
return v___x_5290_;
}
}
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v___x_5293_; lean_object* v___x_5295_; 
lean_dec(v_a_5199_);
lean_dec(v_a_5194_);
v___x_5293_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0));
if (v_isShared_5202_ == 0)
{
lean_ctor_set(v___x_5201_, 0, v___x_5293_);
v___x_5295_ = v___x_5201_;
goto v_reusejp_5294_;
}
else
{
lean_object* v_reuseFailAlloc_5296_; 
v_reuseFailAlloc_5296_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5296_, 0, v___x_5293_);
v___x_5295_ = v_reuseFailAlloc_5296_;
goto v_reusejp_5294_;
}
v_reusejp_5294_:
{
return v___x_5295_;
}
}
}
}
else
{
lean_object* v_a_5298_; lean_object* v___x_5300_; uint8_t v_isShared_5301_; uint8_t v_isSharedCheck_5305_; 
lean_dec(v_a_5194_);
v_a_5298_ = lean_ctor_get(v___x_5198_, 0);
v_isSharedCheck_5305_ = !lean_is_exclusive(v___x_5198_);
if (v_isSharedCheck_5305_ == 0)
{
v___x_5300_ = v___x_5198_;
v_isShared_5301_ = v_isSharedCheck_5305_;
goto v_resetjp_5299_;
}
else
{
lean_inc(v_a_5298_);
lean_dec(v___x_5198_);
v___x_5300_ = lean_box(0);
v_isShared_5301_ = v_isSharedCheck_5305_;
goto v_resetjp_5299_;
}
v_resetjp_5299_:
{
lean_object* v___x_5303_; 
if (v_isShared_5301_ == 0)
{
v___x_5303_ = v___x_5300_;
goto v_reusejp_5302_;
}
else
{
lean_object* v_reuseFailAlloc_5304_; 
v_reuseFailAlloc_5304_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5304_, 0, v_a_5298_);
v___x_5303_ = v_reuseFailAlloc_5304_;
goto v_reusejp_5302_;
}
v_reusejp_5302_:
{
return v___x_5303_;
}
}
}
}
else
{
lean_object* v_a_5306_; lean_object* v___x_5308_; uint8_t v_isShared_5309_; uint8_t v_isSharedCheck_5313_; 
lean_dec(v_a_5194_);
v_a_5306_ = lean_ctor_get(v___x_5197_, 0);
v_isSharedCheck_5313_ = !lean_is_exclusive(v___x_5197_);
if (v_isSharedCheck_5313_ == 0)
{
v___x_5308_ = v___x_5197_;
v_isShared_5309_ = v_isSharedCheck_5313_;
goto v_resetjp_5307_;
}
else
{
lean_inc(v_a_5306_);
lean_dec(v___x_5197_);
v___x_5308_ = lean_box(0);
v_isShared_5309_ = v_isSharedCheck_5313_;
goto v_resetjp_5307_;
}
v_resetjp_5307_:
{
lean_object* v___x_5311_; 
if (v_isShared_5309_ == 0)
{
v___x_5311_ = v___x_5308_;
goto v_reusejp_5310_;
}
else
{
lean_object* v_reuseFailAlloc_5312_; 
v_reuseFailAlloc_5312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5312_, 0, v_a_5306_);
v___x_5311_ = v_reuseFailAlloc_5312_;
goto v_reusejp_5310_;
}
v_reusejp_5310_:
{
return v___x_5311_;
}
}
}
}
else
{
lean_object* v___x_5314_; 
lean_dec(v_a_5194_);
v___x_5314_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v___y_5182_);
if (lean_ptr_tag(v___x_5314_) == 0)
{
lean_object* v___x_5316_; uint8_t v_isShared_5317_; uint8_t v_isSharedCheck_5322_; 
v_isSharedCheck_5322_ = !lean_is_exclusive(v___x_5314_);
if (v_isSharedCheck_5322_ == 0)
{
lean_object* v_unused_5323_; 
v_unused_5323_ = lean_ctor_get(v___x_5314_, 0);
lean_dec(v_unused_5323_);
v___x_5316_ = v___x_5314_;
v_isShared_5317_ = v_isSharedCheck_5322_;
goto v_resetjp_5315_;
}
else
{
lean_dec(v___x_5314_);
v___x_5316_ = lean_box(0);
v_isShared_5317_ = v_isSharedCheck_5322_;
goto v_resetjp_5315_;
}
v_resetjp_5315_:
{
lean_object* v___x_5318_; lean_object* v___x_5320_; 
v___x_5318_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0));
if (v_isShared_5317_ == 0)
{
lean_ctor_set(v___x_5316_, 0, v___x_5318_);
v___x_5320_ = v___x_5316_;
goto v_reusejp_5319_;
}
else
{
lean_object* v_reuseFailAlloc_5321_; 
v_reuseFailAlloc_5321_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5321_, 0, v___x_5318_);
v___x_5320_ = v_reuseFailAlloc_5321_;
goto v_reusejp_5319_;
}
v_reusejp_5319_:
{
return v___x_5320_;
}
}
}
else
{
lean_object* v_a_5324_; lean_object* v___x_5326_; uint8_t v_isShared_5327_; uint8_t v_isSharedCheck_5331_; 
v_a_5324_ = lean_ctor_get(v___x_5314_, 0);
v_isSharedCheck_5331_ = !lean_is_exclusive(v___x_5314_);
if (v_isSharedCheck_5331_ == 0)
{
v___x_5326_ = v___x_5314_;
v_isShared_5327_ = v_isSharedCheck_5331_;
goto v_resetjp_5325_;
}
else
{
lean_inc(v_a_5324_);
lean_dec(v___x_5314_);
v___x_5326_ = lean_box(0);
v_isShared_5327_ = v_isSharedCheck_5331_;
goto v_resetjp_5325_;
}
v_resetjp_5325_:
{
lean_object* v___x_5329_; 
if (v_isShared_5327_ == 0)
{
v___x_5329_ = v___x_5326_;
goto v_reusejp_5328_;
}
else
{
lean_object* v_reuseFailAlloc_5330_; 
v_reuseFailAlloc_5330_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5330_, 0, v_a_5324_);
v___x_5329_ = v_reuseFailAlloc_5330_;
goto v_reusejp_5328_;
}
v_reusejp_5328_:
{
return v___x_5329_;
}
}
}
}
}
else
{
lean_object* v_a_5332_; lean_object* v___x_5334_; uint8_t v_isShared_5335_; uint8_t v_isSharedCheck_5339_; 
v_a_5332_ = lean_ctor_get(v___x_5193_, 0);
v_isSharedCheck_5339_ = !lean_is_exclusive(v___x_5193_);
if (v_isSharedCheck_5339_ == 0)
{
v___x_5334_ = v___x_5193_;
v_isShared_5335_ = v_isSharedCheck_5339_;
goto v_resetjp_5333_;
}
else
{
lean_inc(v_a_5332_);
lean_dec(v___x_5193_);
v___x_5334_ = lean_box(0);
v_isShared_5335_ = v_isSharedCheck_5339_;
goto v_resetjp_5333_;
}
v_resetjp_5333_:
{
lean_object* v___x_5337_; 
if (v_isShared_5335_ == 0)
{
v___x_5337_ = v___x_5334_;
goto v_reusejp_5336_;
}
else
{
lean_object* v_reuseFailAlloc_5338_; 
v_reuseFailAlloc_5338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5338_, 0, v_a_5332_);
v___x_5337_ = v_reuseFailAlloc_5338_;
goto v_reusejp_5336_;
}
v_reusejp_5336_:
{
return v___x_5337_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___boxed(lean_object* v___y_5340_, lean_object* v___y_5341_, lean_object* v___y_5342_, lean_object* v___y_5343_, lean_object* v___y_5344_, lean_object* v___y_5345_, lean_object* v___y_5346_, lean_object* v___y_5347_, lean_object* v___y_5348_, lean_object* v___y_5349_, lean_object* v___y_5350_){
_start:
{
lean_object* v_res_5351_; 
v_res_5351_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v___y_5340_, v___y_5341_, v___y_5342_, v___y_5343_, v___y_5344_, v___y_5345_, v___y_5346_, v___y_5347_, v___y_5348_, v___y_5349_);
lean_dec(v___y_5349_);
lean_dec_ref(v___y_5348_);
lean_dec(v___y_5347_);
lean_dec_ref(v___y_5346_);
lean_dec(v___y_5345_);
lean_dec_ref(v___y_5344_);
lean_dec(v___y_5343_);
lean_dec_ref(v___y_5342_);
lean_dec(v___y_5341_);
lean_dec(v___y_5340_);
return v_res_5351_;
}
}
LEAN_EXPORT lean_object* lean_grind_process_to_do(lean_object* v_a_5352_, lean_object* v_a_5353_, lean_object* v_a_5354_, lean_object* v_a_5355_, lean_object* v_a_5356_, lean_object* v_a_5357_, lean_object* v_a_5358_, lean_object* v_a_5359_, lean_object* v_a_5360_, lean_object* v_a_5361_){
_start:
{
lean_object* v___x_5363_; lean_object* v___x_5364_; 
v___x_5363_ = lean_box(0);
v___x_5364_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v_a_5352_, v_a_5353_, v_a_5354_, v_a_5355_, v_a_5356_, v_a_5357_, v_a_5358_, v_a_5359_, v_a_5360_, v_a_5361_);
if (lean_ptr_tag(v___x_5364_) == 0)
{
lean_object* v_a_5365_; lean_object* v___x_5367_; uint8_t v_isShared_5368_; uint8_t v_isSharedCheck_5377_; 
v_a_5365_ = lean_ctor_get(v___x_5364_, 0);
v_isSharedCheck_5377_ = !lean_is_exclusive(v___x_5364_);
if (v_isSharedCheck_5377_ == 0)
{
v___x_5367_ = v___x_5364_;
v_isShared_5368_ = v_isSharedCheck_5377_;
goto v_resetjp_5366_;
}
else
{
lean_inc(v_a_5365_);
lean_dec(v___x_5364_);
v___x_5367_ = lean_box(0);
v_isShared_5368_ = v_isSharedCheck_5377_;
goto v_resetjp_5366_;
}
v_resetjp_5366_:
{
lean_object* v_fst_5369_; 
v_fst_5369_ = lean_ctor_get(v_a_5365_, 0);
lean_inc(v_fst_5369_);
lean_dec(v_a_5365_);
if (!lean_is_scalar(v_fst_5369_))
{
lean_object* v_val_5373_; lean_object* v___x_5375_; 
v_val_5373_ = lean_ctor_get(v_fst_5369_, 0);
lean_inc(v_val_5373_);
lean_dec_ref_known(v_fst_5369_, 1);
if (v_isShared_5368_ == 0)
{
lean_ctor_set(v___x_5367_, 0, v_val_5373_);
v___x_5375_ = v___x_5367_;
goto v_reusejp_5374_;
}
else
{
lean_object* v_reuseFailAlloc_5376_; 
v_reuseFailAlloc_5376_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5376_, 0, v_val_5373_);
v___x_5375_ = v_reuseFailAlloc_5376_;
goto v_reusejp_5374_;
}
v_reusejp_5374_:
{
return v___x_5375_;
}
}
else
{
lean_object* v___x_5371_; 
if (v_isShared_5368_ == 0)
{
lean_ctor_set(v___x_5367_, 0, v___x_5363_);
v___x_5371_ = v___x_5367_;
goto v_reusejp_5370_;
}
else
{
lean_object* v_reuseFailAlloc_5372_; 
v_reuseFailAlloc_5372_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5372_, 0, v___x_5363_);
v___x_5371_ = v_reuseFailAlloc_5372_;
goto v_reusejp_5370_;
}
v_reusejp_5370_:
{
return v___x_5371_;
}
}
}
}
else
{
lean_object* v_a_5378_; lean_object* v___x_5380_; uint8_t v_isShared_5381_; uint8_t v_isSharedCheck_5385_; 
v_a_5378_ = lean_ctor_get(v___x_5364_, 0);
v_isSharedCheck_5385_ = !lean_is_exclusive(v___x_5364_);
if (v_isSharedCheck_5385_ == 0)
{
v___x_5380_ = v___x_5364_;
v_isShared_5381_ = v_isSharedCheck_5385_;
goto v_resetjp_5379_;
}
else
{
lean_inc(v_a_5378_);
lean_dec(v___x_5364_);
v___x_5380_ = lean_box(0);
v_isShared_5381_ = v_isSharedCheck_5385_;
goto v_resetjp_5379_;
}
v_resetjp_5379_:
{
lean_object* v___x_5383_; 
if (v_isShared_5381_ == 0)
{
v___x_5383_ = v___x_5380_;
goto v_reusejp_5382_;
}
else
{
lean_object* v_reuseFailAlloc_5384_; 
v_reuseFailAlloc_5384_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5384_, 0, v_a_5378_);
v___x_5383_ = v_reuseFailAlloc_5384_;
goto v_reusejp_5382_;
}
v_reusejp_5382_:
{
return v___x_5383_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl___boxed(lean_object* v_a_5386_, lean_object* v_a_5387_, lean_object* v_a_5388_, lean_object* v_a_5389_, lean_object* v_a_5390_, lean_object* v_a_5391_, lean_object* v_a_5392_, lean_object* v_a_5393_, lean_object* v_a_5394_, lean_object* v_a_5395_, lean_object* v_a_5396_){
_start:
{
lean_object* v_res_5397_; 
v_res_5397_ = lean_grind_process_to_do(v_a_5386_, v_a_5387_, v_a_5388_, v_a_5389_, v_a_5390_, v_a_5391_, v_a_5392_, v_a_5393_, v_a_5394_, v_a_5395_);
lean_dec(v_a_5395_);
lean_dec_ref(v_a_5394_);
lean_dec(v_a_5393_);
lean_dec_ref(v_a_5392_);
lean_dec(v_a_5391_);
lean_dec_ref(v_a_5390_);
lean_dec(v_a_5389_);
lean_dec_ref(v_a_5388_);
lean_dec(v_a_5387_);
lean_dec(v_a_5386_);
return v_res_5397_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0(lean_object* v_inst_5398_, lean_object* v_a_5399_, lean_object* v___y_5400_, lean_object* v___y_5401_, lean_object* v___y_5402_, lean_object* v___y_5403_, lean_object* v___y_5404_, lean_object* v___y_5405_, lean_object* v___y_5406_, lean_object* v___y_5407_, lean_object* v___y_5408_, lean_object* v___y_5409_){
_start:
{
lean_object* v___x_5411_; 
v___x_5411_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v___y_5400_, v___y_5401_, v___y_5402_, v___y_5403_, v___y_5404_, v___y_5405_, v___y_5406_, v___y_5407_, v___y_5408_, v___y_5409_);
return v___x_5411_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___boxed(lean_object* v_inst_5412_, lean_object* v_a_5413_, lean_object* v___y_5414_, lean_object* v___y_5415_, lean_object* v___y_5416_, lean_object* v___y_5417_, lean_object* v___y_5418_, lean_object* v___y_5419_, lean_object* v___y_5420_, lean_object* v___y_5421_, lean_object* v___y_5422_, lean_object* v___y_5423_, lean_object* v___y_5424_){
_start:
{
lean_object* v_res_5425_; 
v_res_5425_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0(v_inst_5412_, v_a_5413_, v___y_5414_, v___y_5415_, v___y_5416_, v___y_5417_, v___y_5418_, v___y_5419_, v___y_5420_, v___y_5421_, v___y_5422_, v___y_5423_);
lean_dec(v___y_5423_);
lean_dec_ref(v___y_5422_);
lean_dec(v___y_5421_);
lean_dec_ref(v___y_5420_);
lean_dec(v___y_5419_);
lean_dec_ref(v___y_5418_);
lean_dec(v___y_5417_);
lean_dec_ref(v___y_5416_);
lean_dec(v___y_5415_);
lean_dec(v___y_5414_);
lean_dec_ref(v_a_5413_);
return v_res_5425_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_add(lean_object* v_fact_5426_, lean_object* v_proof_5427_, lean_object* v_generation_5428_, lean_object* v_a_5429_, lean_object* v_a_5430_, lean_object* v_a_5431_, lean_object* v_a_5432_, lean_object* v_a_5433_, lean_object* v_a_5434_, lean_object* v_a_5435_, lean_object* v_a_5436_, lean_object* v_a_5437_, lean_object* v_a_5438_){
_start:
{
uint8_t v___x_5440_; 
v___x_5440_ = l_Lean_Expr_isTrue(v_fact_5426_);
if (v___x_5440_ == 0)
{
lean_object* v___x_5441_; 
v___x_5441_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_5429_);
if (lean_ptr_tag(v___x_5441_) == 0)
{
lean_object* v_a_5442_; lean_object* v___x_5444_; uint8_t v_isShared_5445_; uint8_t v_isSharedCheck_5472_; 
v_a_5442_ = lean_ctor_get(v___x_5441_, 0);
v_isSharedCheck_5472_ = !lean_is_exclusive(v___x_5441_);
if (v_isSharedCheck_5472_ == 0)
{
v___x_5444_ = v___x_5441_;
v_isShared_5445_ = v_isSharedCheck_5472_;
goto v_resetjp_5443_;
}
else
{
lean_inc(v_a_5442_);
lean_dec(v___x_5441_);
v___x_5444_ = lean_box(0);
v_isShared_5445_ = v_isSharedCheck_5472_;
goto v_resetjp_5443_;
}
v_resetjp_5443_:
{
uint8_t v___x_5446_; 
v___x_5446_ = lean_unbox(v_a_5442_);
lean_dec(v_a_5442_);
if (v___x_5446_ == 0)
{
lean_object* v___x_5447_; 
lean_del_object(v___x_5444_);
v___x_5447_ = lean_grind_process_to_do(v_a_5429_, v_a_5430_, v_a_5431_, v_a_5432_, v_a_5433_, v_a_5434_, v_a_5435_, v_a_5436_, v_a_5437_, v_a_5438_);
if (lean_ptr_tag(v___x_5447_) == 0)
{
lean_object* v___x_5448_; 
lean_dec_ref_known(v___x_5447_, 1);
v___x_5448_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_5429_);
if (lean_ptr_tag(v___x_5448_) == 0)
{
lean_object* v_a_5449_; lean_object* v___x_5451_; uint8_t v_isShared_5452_; uint8_t v_isSharedCheck_5459_; 
v_a_5449_ = lean_ctor_get(v___x_5448_, 0);
v_isSharedCheck_5459_ = !lean_is_exclusive(v___x_5448_);
if (v_isSharedCheck_5459_ == 0)
{
v___x_5451_ = v___x_5448_;
v_isShared_5452_ = v_isSharedCheck_5459_;
goto v_resetjp_5450_;
}
else
{
lean_inc(v_a_5449_);
lean_dec(v___x_5448_);
v___x_5451_ = lean_box(0);
v_isShared_5452_ = v_isSharedCheck_5459_;
goto v_resetjp_5450_;
}
v_resetjp_5450_:
{
uint8_t v___x_5453_; 
v___x_5453_ = lean_unbox(v_a_5449_);
lean_dec(v_a_5449_);
if (v___x_5453_ == 0)
{
lean_object* v___x_5454_; 
lean_del_object(v___x_5451_);
v___x_5454_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_fact_5426_, v_proof_5427_, v_generation_5428_, v_a_5429_, v_a_5430_, v_a_5431_, v_a_5432_, v_a_5433_, v_a_5434_, v_a_5435_, v_a_5436_, v_a_5437_, v_a_5438_);
return v___x_5454_;
}
else
{
lean_object* v___x_5455_; lean_object* v___x_5457_; 
lean_dec(v_generation_5428_);
lean_dec_ref(v_proof_5427_);
lean_dec_ref(v_fact_5426_);
v___x_5455_ = lean_box(0);
if (v_isShared_5452_ == 0)
{
lean_ctor_set(v___x_5451_, 0, v___x_5455_);
v___x_5457_ = v___x_5451_;
goto v_reusejp_5456_;
}
else
{
lean_object* v_reuseFailAlloc_5458_; 
v_reuseFailAlloc_5458_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5458_, 0, v___x_5455_);
v___x_5457_ = v_reuseFailAlloc_5458_;
goto v_reusejp_5456_;
}
v_reusejp_5456_:
{
return v___x_5457_;
}
}
}
}
else
{
lean_object* v_a_5460_; lean_object* v___x_5462_; uint8_t v_isShared_5463_; uint8_t v_isSharedCheck_5467_; 
lean_dec(v_generation_5428_);
lean_dec_ref(v_proof_5427_);
lean_dec_ref(v_fact_5426_);
v_a_5460_ = lean_ctor_get(v___x_5448_, 0);
v_isSharedCheck_5467_ = !lean_is_exclusive(v___x_5448_);
if (v_isSharedCheck_5467_ == 0)
{
v___x_5462_ = v___x_5448_;
v_isShared_5463_ = v_isSharedCheck_5467_;
goto v_resetjp_5461_;
}
else
{
lean_inc(v_a_5460_);
lean_dec(v___x_5448_);
v___x_5462_ = lean_box(0);
v_isShared_5463_ = v_isSharedCheck_5467_;
goto v_resetjp_5461_;
}
v_resetjp_5461_:
{
lean_object* v___x_5465_; 
if (v_isShared_5463_ == 0)
{
v___x_5465_ = v___x_5462_;
goto v_reusejp_5464_;
}
else
{
lean_object* v_reuseFailAlloc_5466_; 
v_reuseFailAlloc_5466_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5466_, 0, v_a_5460_);
v___x_5465_ = v_reuseFailAlloc_5466_;
goto v_reusejp_5464_;
}
v_reusejp_5464_:
{
return v___x_5465_;
}
}
}
}
else
{
lean_dec(v_generation_5428_);
lean_dec_ref(v_proof_5427_);
lean_dec_ref(v_fact_5426_);
return v___x_5447_;
}
}
else
{
lean_object* v___x_5468_; lean_object* v___x_5470_; 
lean_dec(v_generation_5428_);
lean_dec_ref(v_proof_5427_);
lean_dec_ref(v_fact_5426_);
v___x_5468_ = lean_box(0);
if (v_isShared_5445_ == 0)
{
lean_ctor_set(v___x_5444_, 0, v___x_5468_);
v___x_5470_ = v___x_5444_;
goto v_reusejp_5469_;
}
else
{
lean_object* v_reuseFailAlloc_5471_; 
v_reuseFailAlloc_5471_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5471_, 0, v___x_5468_);
v___x_5470_ = v_reuseFailAlloc_5471_;
goto v_reusejp_5469_;
}
v_reusejp_5469_:
{
return v___x_5470_;
}
}
}
}
else
{
lean_object* v_a_5473_; lean_object* v___x_5475_; uint8_t v_isShared_5476_; uint8_t v_isSharedCheck_5480_; 
lean_dec(v_generation_5428_);
lean_dec_ref(v_proof_5427_);
lean_dec_ref(v_fact_5426_);
v_a_5473_ = lean_ctor_get(v___x_5441_, 0);
v_isSharedCheck_5480_ = !lean_is_exclusive(v___x_5441_);
if (v_isSharedCheck_5480_ == 0)
{
v___x_5475_ = v___x_5441_;
v_isShared_5476_ = v_isSharedCheck_5480_;
goto v_resetjp_5474_;
}
else
{
lean_inc(v_a_5473_);
lean_dec(v___x_5441_);
v___x_5475_ = lean_box(0);
v_isShared_5476_ = v_isSharedCheck_5480_;
goto v_resetjp_5474_;
}
v_resetjp_5474_:
{
lean_object* v___x_5478_; 
if (v_isShared_5476_ == 0)
{
v___x_5478_ = v___x_5475_;
goto v_reusejp_5477_;
}
else
{
lean_object* v_reuseFailAlloc_5479_; 
v_reuseFailAlloc_5479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5479_, 0, v_a_5473_);
v___x_5478_ = v_reuseFailAlloc_5479_;
goto v_reusejp_5477_;
}
v_reusejp_5477_:
{
return v___x_5478_;
}
}
}
}
else
{
lean_object* v___x_5481_; lean_object* v___x_5482_; 
lean_dec(v_generation_5428_);
lean_dec_ref(v_proof_5427_);
lean_dec_ref(v_fact_5426_);
v___x_5481_ = lean_box(0);
v___x_5482_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5482_, 0, v___x_5481_);
return v___x_5482_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_add___boxed(lean_object* v_fact_5483_, lean_object* v_proof_5484_, lean_object* v_generation_5485_, lean_object* v_a_5486_, lean_object* v_a_5487_, lean_object* v_a_5488_, lean_object* v_a_5489_, lean_object* v_a_5490_, lean_object* v_a_5491_, lean_object* v_a_5492_, lean_object* v_a_5493_, lean_object* v_a_5494_, lean_object* v_a_5495_, lean_object* v_a_5496_){
_start:
{
lean_object* v_res_5497_; 
v_res_5497_ = l_Lean_Meta_Grind_add(v_fact_5483_, v_proof_5484_, v_generation_5485_, v_a_5486_, v_a_5487_, v_a_5488_, v_a_5489_, v_a_5490_, v_a_5491_, v_a_5492_, v_a_5493_, v_a_5494_, v_a_5495_);
lean_dec(v_a_5495_);
lean_dec_ref(v_a_5494_);
lean_dec(v_a_5493_);
lean_dec_ref(v_a_5492_);
lean_dec(v_a_5491_);
lean_dec_ref(v_a_5490_);
lean_dec(v_a_5489_);
lean_dec_ref(v_a_5488_);
lean_dec(v_a_5487_);
lean_dec(v_a_5486_);
return v_res_5497_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addHypothesis(lean_object* v_fvarId_5498_, lean_object* v_generation_5499_, lean_object* v_a_5500_, lean_object* v_a_5501_, lean_object* v_a_5502_, lean_object* v_a_5503_, lean_object* v_a_5504_, lean_object* v_a_5505_, lean_object* v_a_5506_, lean_object* v_a_5507_, lean_object* v_a_5508_, lean_object* v_a_5509_){
_start:
{
lean_object* v___x_5511_; 
lean_inc(v_fvarId_5498_);
v___x_5511_ = l_Lean_FVarId_getType___redArg(v_fvarId_5498_, v_a_5506_, v_a_5508_, v_a_5509_);
if (lean_ptr_tag(v___x_5511_) == 0)
{
lean_object* v_a_5512_; lean_object* v___x_5513_; lean_object* v___x_5514_; 
v_a_5512_ = lean_ctor_get(v___x_5511_, 0);
lean_inc(v_a_5512_);
lean_dec_ref_known(v___x_5511_, 1);
v___x_5513_ = l_Lean_mkFVar(v_fvarId_5498_);
v___x_5514_ = l_Lean_Meta_Grind_add(v_a_5512_, v___x_5513_, v_generation_5499_, v_a_5500_, v_a_5501_, v_a_5502_, v_a_5503_, v_a_5504_, v_a_5505_, v_a_5506_, v_a_5507_, v_a_5508_, v_a_5509_);
return v___x_5514_;
}
else
{
lean_object* v_a_5515_; lean_object* v___x_5517_; uint8_t v_isShared_5518_; uint8_t v_isSharedCheck_5522_; 
lean_dec(v_generation_5499_);
lean_dec(v_fvarId_5498_);
v_a_5515_ = lean_ctor_get(v___x_5511_, 0);
v_isSharedCheck_5522_ = !lean_is_exclusive(v___x_5511_);
if (v_isSharedCheck_5522_ == 0)
{
v___x_5517_ = v___x_5511_;
v_isShared_5518_ = v_isSharedCheck_5522_;
goto v_resetjp_5516_;
}
else
{
lean_inc(v_a_5515_);
lean_dec(v___x_5511_);
v___x_5517_ = lean_box(0);
v_isShared_5518_ = v_isSharedCheck_5522_;
goto v_resetjp_5516_;
}
v_resetjp_5516_:
{
lean_object* v___x_5520_; 
if (v_isShared_5518_ == 0)
{
v___x_5520_ = v___x_5517_;
goto v_reusejp_5519_;
}
else
{
lean_object* v_reuseFailAlloc_5521_; 
v_reuseFailAlloc_5521_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5521_, 0, v_a_5515_);
v___x_5520_ = v_reuseFailAlloc_5521_;
goto v_reusejp_5519_;
}
v_reusejp_5519_:
{
return v___x_5520_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addHypothesis___boxed(lean_object* v_fvarId_5523_, lean_object* v_generation_5524_, lean_object* v_a_5525_, lean_object* v_a_5526_, lean_object* v_a_5527_, lean_object* v_a_5528_, lean_object* v_a_5529_, lean_object* v_a_5530_, lean_object* v_a_5531_, lean_object* v_a_5532_, lean_object* v_a_5533_, lean_object* v_a_5534_, lean_object* v_a_5535_){
_start:
{
lean_object* v_res_5536_; 
v_res_5536_ = l_Lean_Meta_Grind_addHypothesis(v_fvarId_5523_, v_generation_5524_, v_a_5525_, v_a_5526_, v_a_5527_, v_a_5528_, v_a_5529_, v_a_5530_, v_a_5531_, v_a_5532_, v_a_5533_, v_a_5534_);
lean_dec(v_a_5534_);
lean_dec_ref(v_a_5533_);
lean_dec(v_a_5532_);
lean_dec_ref(v_a_5531_);
lean_dec(v_a_5530_);
lean_dec_ref(v_a_5529_);
lean_dec(v_a_5528_);
lean_dec_ref(v_a_5527_);
lean_dec(v_a_5526_);
lean_dec(v_a_5525_);
return v_res_5536_;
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
