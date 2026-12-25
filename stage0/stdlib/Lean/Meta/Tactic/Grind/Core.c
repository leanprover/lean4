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
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Meta_Grind_propagateDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
lean_object* l_Lean_Core_checkSystem(lean_object*, lean_object*, lean_object*);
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
double lean_float_of_nat(lean_object*);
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
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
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
static lean_once_cell_t l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static double l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0;
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__2_value;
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
if (lean_obj_tag(v___x_12_) == 0)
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
if (lean_obj_tag(v___x_49_) == 0)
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
v___x_176_ = lean_alloc_ctor(3, 2, 0);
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
static double _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_185_; double v___x_186_; 
v___x_185_ = lean_unsigned_to_nat(0u);
v___x_186_ = lean_float_of_nat(v___x_185_);
return v___x_186_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(lean_object* v_cls_190_, lean_object* v_msg_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_){
_start:
{
lean_object* v_ref_197_; lean_object* v___x_198_; lean_object* v_a_199_; lean_object* v___x_201_; uint8_t v_isShared_202_; uint8_t v_isSharedCheck_244_; 
v_ref_197_ = lean_ctor_get(v___y_194_, 2);
v___x_198_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1_spec__2(v_msg_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
v_a_199_ = lean_ctor_get(v___x_198_, 0);
v_isSharedCheck_244_ = !lean_is_exclusive(v___x_198_);
if (v_isSharedCheck_244_ == 0)
{
v___x_201_ = v___x_198_;
v_isShared_202_ = v_isSharedCheck_244_;
goto v_resetjp_200_;
}
else
{
lean_inc(v_a_199_);
lean_dec(v___x_198_);
v___x_201_ = lean_box(0);
v_isShared_202_ = v_isSharedCheck_244_;
goto v_resetjp_200_;
}
v_resetjp_200_:
{
lean_object* v___x_203_; lean_object* v_traceState_204_; lean_object* v_env_205_; lean_object* v_nextMacroScope_206_; lean_object* v_ngen_207_; lean_object* v_auxDeclNGen_208_; lean_object* v_cache_209_; lean_object* v_recordedDeps_210_; lean_object* v_messages_211_; lean_object* v_infoState_212_; lean_object* v_snapshotTasks_213_; lean_object* v___x_215_; uint8_t v_isShared_216_; uint8_t v_isSharedCheck_243_; 
v___x_203_ = lean_st_ref_take(v___y_195_);
v_traceState_204_ = lean_ctor_get(v___x_203_, 4);
v_env_205_ = lean_ctor_get(v___x_203_, 0);
v_nextMacroScope_206_ = lean_ctor_get(v___x_203_, 1);
v_ngen_207_ = lean_ctor_get(v___x_203_, 2);
v_auxDeclNGen_208_ = lean_ctor_get(v___x_203_, 3);
v_cache_209_ = lean_ctor_get(v___x_203_, 5);
v_recordedDeps_210_ = lean_ctor_get(v___x_203_, 6);
v_messages_211_ = lean_ctor_get(v___x_203_, 7);
v_infoState_212_ = lean_ctor_get(v___x_203_, 8);
v_snapshotTasks_213_ = lean_ctor_get(v___x_203_, 9);
v_isSharedCheck_243_ = !lean_is_exclusive(v___x_203_);
if (v_isSharedCheck_243_ == 0)
{
v___x_215_ = v___x_203_;
v_isShared_216_ = v_isSharedCheck_243_;
goto v_resetjp_214_;
}
else
{
lean_inc(v_snapshotTasks_213_);
lean_inc(v_infoState_212_);
lean_inc(v_messages_211_);
lean_inc(v_recordedDeps_210_);
lean_inc(v_cache_209_);
lean_inc(v_traceState_204_);
lean_inc(v_auxDeclNGen_208_);
lean_inc(v_ngen_207_);
lean_inc(v_nextMacroScope_206_);
lean_inc(v_env_205_);
lean_dec(v___x_203_);
v___x_215_ = lean_box(0);
v_isShared_216_ = v_isSharedCheck_243_;
goto v_resetjp_214_;
}
v_resetjp_214_:
{
uint64_t v_tid_217_; lean_object* v_traces_218_; lean_object* v___x_220_; uint8_t v_isShared_221_; uint8_t v_isSharedCheck_242_; 
v_tid_217_ = lean_ctor_get_uint64(v_traceState_204_, sizeof(void*)*1);
v_traces_218_ = lean_ctor_get(v_traceState_204_, 0);
v_isSharedCheck_242_ = !lean_is_exclusive(v_traceState_204_);
if (v_isSharedCheck_242_ == 0)
{
v___x_220_ = v_traceState_204_;
v_isShared_221_ = v_isSharedCheck_242_;
goto v_resetjp_219_;
}
else
{
lean_inc(v_traces_218_);
lean_dec(v_traceState_204_);
v___x_220_ = lean_box(0);
v_isShared_221_ = v_isSharedCheck_242_;
goto v_resetjp_219_;
}
v_resetjp_219_:
{
lean_object* v___x_222_; lean_object* v___x_223_; double v___x_224_; uint8_t v___x_225_; lean_object* v___x_226_; lean_object* v___x_227_; lean_object* v___x_228_; lean_object* v___x_229_; lean_object* v___x_230_; lean_object* v___x_231_; lean_object* v___x_233_; 
v___x_222_ = lean_box(0);
v___x_223_ = lean_box(0);
v___x_224_ = lean_float_once(&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0, &l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0_once, _init_l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__0);
v___x_225_ = 0;
v___x_226_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__1));
v___x_227_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_227_, 0, v_cls_190_);
lean_ctor_set(v___x_227_, 1, v___x_223_);
lean_ctor_set(v___x_227_, 2, v___x_226_);
lean_ctor_set_float(v___x_227_, sizeof(void*)*3, v___x_224_);
lean_ctor_set_float(v___x_227_, sizeof(void*)*3 + 8, v___x_224_);
lean_ctor_set_uint8(v___x_227_, sizeof(void*)*3 + 16, v___x_225_);
v___x_228_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___closed__2));
v___x_229_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_229_, 0, v___x_227_);
lean_ctor_set(v___x_229_, 1, v_a_199_);
lean_ctor_set(v___x_229_, 2, v___x_228_);
lean_inc(v_ref_197_);
v___x_230_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_230_, 0, v_ref_197_);
lean_ctor_set(v___x_230_, 1, v___x_229_);
v___x_231_ = l_Lean_PersistentArray_push___redArg(v_traces_218_, v___x_230_);
if (v_isShared_221_ == 0)
{
lean_ctor_set(v___x_220_, 0, v___x_231_);
v___x_233_ = v___x_220_;
goto v_reusejp_232_;
}
else
{
lean_object* v_reuseFailAlloc_241_; 
v_reuseFailAlloc_241_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_241_, 0, v___x_231_);
lean_ctor_set_uint64(v_reuseFailAlloc_241_, sizeof(void*)*1, v_tid_217_);
v___x_233_ = v_reuseFailAlloc_241_;
goto v_reusejp_232_;
}
v_reusejp_232_:
{
lean_object* v___x_235_; 
if (v_isShared_216_ == 0)
{
lean_ctor_set(v___x_215_, 4, v___x_233_);
v___x_235_ = v___x_215_;
goto v_reusejp_234_;
}
else
{
lean_object* v_reuseFailAlloc_240_; 
v_reuseFailAlloc_240_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_240_, 0, v_env_205_);
lean_ctor_set(v_reuseFailAlloc_240_, 1, v_nextMacroScope_206_);
lean_ctor_set(v_reuseFailAlloc_240_, 2, v_ngen_207_);
lean_ctor_set(v_reuseFailAlloc_240_, 3, v_auxDeclNGen_208_);
lean_ctor_set(v_reuseFailAlloc_240_, 4, v___x_233_);
lean_ctor_set(v_reuseFailAlloc_240_, 5, v_cache_209_);
lean_ctor_set(v_reuseFailAlloc_240_, 6, v_recordedDeps_210_);
lean_ctor_set(v_reuseFailAlloc_240_, 7, v_messages_211_);
lean_ctor_set(v_reuseFailAlloc_240_, 8, v_infoState_212_);
lean_ctor_set(v_reuseFailAlloc_240_, 9, v_snapshotTasks_213_);
v___x_235_ = v_reuseFailAlloc_240_;
goto v_reusejp_234_;
}
v_reusejp_234_:
{
lean_object* v___x_236_; lean_object* v___x_238_; 
v___x_236_ = lean_st_ref_put(v___y_195_, v___x_235_);
if (v_isShared_202_ == 0)
{
lean_ctor_set(v___x_201_, 0, v___x_222_);
v___x_238_ = v___x_201_;
goto v_reusejp_237_;
}
else
{
lean_object* v_reuseFailAlloc_239_; 
v_reuseFailAlloc_239_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_239_, 0, v___x_222_);
v___x_238_ = v_reuseFailAlloc_239_;
goto v_reusejp_237_;
}
v_reusejp_237_:
{
return v___x_238_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg___boxed(lean_object* v_cls_245_, lean_object* v_msg_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_){
_start:
{
lean_object* v_res_252_; 
v_res_252_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_245_, v_msg_246_, v___y_247_, v___y_248_, v___y_249_, v___y_250_);
lean_dec(v___y_250_);
lean_dec_ref(v___y_249_);
lean_dec(v___y_248_);
lean_dec_ref(v___y_247_);
return v_res_252_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(lean_object* v___x_253_, lean_object* v_xs_254_, lean_object* v_v_255_, lean_object* v_i_256_){
_start:
{
lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_257_ = lean_array_get_size(v_xs_254_);
v___x_258_ = lean_nat_dec_lt(v_i_256_, v___x_257_);
if (v___x_258_ == 0)
{
lean_object* v___x_259_; 
lean_dec(v_i_256_);
lean_dec_ref(v_v_255_);
v___x_259_ = lean_box(0);
return v___x_259_;
}
else
{
lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_260_ = lean_array_fget_borrowed(v_xs_254_, v_i_256_);
lean_inc_ref(v_v_255_);
lean_inc(v___x_260_);
v___x_261_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_253_, v___x_260_, v_v_255_);
if (v___x_261_ == 0)
{
lean_object* v___x_262_; lean_object* v___x_263_; 
v___x_262_ = lean_unsigned_to_nat(1u);
v___x_263_ = lean_nat_add(v_i_256_, v___x_262_);
lean_dec(v_i_256_);
v_i_256_ = v___x_263_;
goto _start;
}
else
{
lean_object* v___x_265_; 
lean_dec_ref(v_v_255_);
v___x_265_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_265_, 0, v_i_256_);
return v___x_265_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5___boxed(lean_object* v___x_266_, lean_object* v_xs_267_, lean_object* v_v_268_, lean_object* v_i_269_){
_start:
{
lean_object* v_res_270_; 
v_res_270_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(v___x_266_, v_xs_267_, v_v_268_, v_i_269_);
lean_dec_ref(v_xs_267_);
lean_dec_ref(v___x_266_);
return v_res_270_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(lean_object* v___x_271_, lean_object* v_xs_272_, lean_object* v_v_273_){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = lean_unsigned_to_nat(0u);
v___x_275_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1_spec__5(v___x_271_, v_xs_272_, v_v_273_, v___x_274_);
return v___x_275_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1___boxed(lean_object* v___x_276_, lean_object* v_xs_277_, lean_object* v_v_278_){
_start:
{
lean_object* v_res_279_; 
v_res_279_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(v___x_276_, v_xs_277_, v_v_278_);
lean_dec_ref(v_xs_277_);
lean_dec_ref(v___x_276_);
return v_res_279_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(lean_object* v___x_280_, lean_object* v_x_281_, size_t v_x_282_, lean_object* v_x_283_){
_start:
{
if (lean_obj_tag(v_x_281_) == 0)
{
lean_object* v_es_284_; lean_object* v___x_285_; size_t v___x_286_; size_t v___x_287_; lean_object* v_j_288_; lean_object* v_entry_289_; 
v_es_284_ = lean_ctor_get(v_x_281_, 0);
v___x_285_ = lean_box(2);
v___x_286_ = ((size_t)31ULL);
v___x_287_ = lean_usize_land(v_x_282_, v___x_286_);
v_j_288_ = lean_usize_to_nat(v___x_287_);
v_entry_289_ = lean_array_get(v___x_285_, v_es_284_, v_j_288_);
switch(lean_obj_tag(v_entry_289_))
{
case 0:
{
lean_object* v_key_290_; uint8_t v___x_291_; 
v_key_290_ = lean_ctor_get(v_entry_289_, 0);
lean_inc(v_key_290_);
lean_dec_ref_known(v_entry_289_, 2);
v___x_291_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_280_, v_x_283_, v_key_290_);
if (v___x_291_ == 0)
{
lean_dec(v_j_288_);
return v_x_281_;
}
else
{
lean_object* v___x_293_; uint8_t v_isShared_294_; uint8_t v_isSharedCheck_299_; 
lean_inc_ref(v_es_284_);
v_isSharedCheck_299_ = !lean_is_exclusive(v_x_281_);
if (v_isSharedCheck_299_ == 0)
{
lean_object* v_unused_300_; 
v_unused_300_ = lean_ctor_get(v_x_281_, 0);
lean_dec(v_unused_300_);
v___x_293_ = v_x_281_;
v_isShared_294_ = v_isSharedCheck_299_;
goto v_resetjp_292_;
}
else
{
lean_dec(v_x_281_);
v___x_293_ = lean_box(0);
v_isShared_294_ = v_isSharedCheck_299_;
goto v_resetjp_292_;
}
v_resetjp_292_:
{
lean_object* v___x_295_; lean_object* v___x_297_; 
v___x_295_ = lean_array_set(v_es_284_, v_j_288_, v___x_285_);
lean_dec(v_j_288_);
if (v_isShared_294_ == 0)
{
lean_ctor_set(v___x_293_, 0, v___x_295_);
v___x_297_ = v___x_293_;
goto v_reusejp_296_;
}
else
{
lean_object* v_reuseFailAlloc_298_; 
v_reuseFailAlloc_298_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_298_, 0, v___x_295_);
v___x_297_ = v_reuseFailAlloc_298_;
goto v_reusejp_296_;
}
v_reusejp_296_:
{
return v___x_297_;
}
}
}
}
case 1:
{
lean_object* v___x_302_; uint8_t v_isShared_303_; uint8_t v_isSharedCheck_335_; 
lean_inc_ref(v_es_284_);
v_isSharedCheck_335_ = !lean_is_exclusive(v_x_281_);
if (v_isSharedCheck_335_ == 0)
{
lean_object* v_unused_336_; 
v_unused_336_ = lean_ctor_get(v_x_281_, 0);
lean_dec(v_unused_336_);
v___x_302_ = v_x_281_;
v_isShared_303_ = v_isSharedCheck_335_;
goto v_resetjp_301_;
}
else
{
lean_dec(v_x_281_);
v___x_302_ = lean_box(0);
v_isShared_303_ = v_isSharedCheck_335_;
goto v_resetjp_301_;
}
v_resetjp_301_:
{
lean_object* v_node_304_; lean_object* v___x_306_; uint8_t v_isShared_307_; uint8_t v_isSharedCheck_334_; 
v_node_304_ = lean_ctor_get(v_entry_289_, 0);
v_isSharedCheck_334_ = !lean_is_exclusive(v_entry_289_);
if (v_isSharedCheck_334_ == 0)
{
v___x_306_ = v_entry_289_;
v_isShared_307_ = v_isSharedCheck_334_;
goto v_resetjp_305_;
}
else
{
lean_inc(v_node_304_);
lean_dec(v_entry_289_);
v___x_306_ = lean_box(0);
v_isShared_307_ = v_isSharedCheck_334_;
goto v_resetjp_305_;
}
v_resetjp_305_:
{
size_t v___x_308_; lean_object* v_entries_309_; size_t v___x_310_; lean_object* v_newNode_311_; lean_object* v___x_312_; 
v___x_308_ = ((size_t)5ULL);
v_entries_309_ = lean_array_set(v_es_284_, v_j_288_, v___x_285_);
v___x_310_ = lean_usize_shift_right(v_x_282_, v___x_308_);
v_newNode_311_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_280_, v_node_304_, v___x_310_, v_x_283_);
lean_inc_ref(v_newNode_311_);
v___x_312_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_311_);
if (lean_obj_tag(v___x_312_) == 0)
{
lean_object* v___x_314_; 
if (v_isShared_307_ == 0)
{
lean_ctor_set(v___x_306_, 0, v_newNode_311_);
v___x_314_ = v___x_306_;
goto v_reusejp_313_;
}
else
{
lean_object* v_reuseFailAlloc_319_; 
v_reuseFailAlloc_319_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_319_, 0, v_newNode_311_);
v___x_314_ = v_reuseFailAlloc_319_;
goto v_reusejp_313_;
}
v_reusejp_313_:
{
lean_object* v___x_315_; lean_object* v___x_317_; 
v___x_315_ = lean_array_set(v_entries_309_, v_j_288_, v___x_314_);
lean_dec(v_j_288_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 0, v___x_315_);
v___x_317_ = v___x_302_;
goto v_reusejp_316_;
}
else
{
lean_object* v_reuseFailAlloc_318_; 
v_reuseFailAlloc_318_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_318_, 0, v___x_315_);
v___x_317_ = v_reuseFailAlloc_318_;
goto v_reusejp_316_;
}
v_reusejp_316_:
{
return v___x_317_;
}
}
}
else
{
lean_object* v_val_320_; lean_object* v_fst_321_; lean_object* v_snd_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_333_; 
lean_dec_ref(v_newNode_311_);
lean_del_object(v___x_306_);
v_val_320_ = lean_ctor_get(v___x_312_, 0);
lean_inc(v_val_320_);
lean_dec_ref_known(v___x_312_, 1);
v_fst_321_ = lean_ctor_get(v_val_320_, 0);
v_snd_322_ = lean_ctor_get(v_val_320_, 1);
v_isSharedCheck_333_ = !lean_is_exclusive(v_val_320_);
if (v_isSharedCheck_333_ == 0)
{
v___x_324_ = v_val_320_;
v_isShared_325_ = v_isSharedCheck_333_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_snd_322_);
lean_inc(v_fst_321_);
lean_dec(v_val_320_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_333_;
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
lean_object* v_reuseFailAlloc_332_; 
v_reuseFailAlloc_332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_332_, 0, v_fst_321_);
lean_ctor_set(v_reuseFailAlloc_332_, 1, v_snd_322_);
v___x_327_ = v_reuseFailAlloc_332_;
goto v_reusejp_326_;
}
v_reusejp_326_:
{
lean_object* v___x_328_; lean_object* v___x_330_; 
v___x_328_ = lean_array_set(v_entries_309_, v_j_288_, v___x_327_);
lean_dec(v_j_288_);
if (v_isShared_303_ == 0)
{
lean_ctor_set(v___x_302_, 0, v___x_328_);
v___x_330_ = v___x_302_;
goto v_reusejp_329_;
}
else
{
lean_object* v_reuseFailAlloc_331_; 
v_reuseFailAlloc_331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_331_, 0, v___x_328_);
v___x_330_ = v_reuseFailAlloc_331_;
goto v_reusejp_329_;
}
v_reusejp_329_:
{
return v___x_330_;
}
}
}
}
}
}
}
default: 
{
lean_dec(v_j_288_);
lean_dec_ref(v_x_283_);
return v_x_281_;
}
}
}
else
{
lean_object* v_ks_337_; lean_object* v_vs_338_; lean_object* v___x_340_; uint8_t v_isShared_341_; uint8_t v_isSharedCheck_352_; 
v_ks_337_ = lean_ctor_get(v_x_281_, 0);
v_vs_338_ = lean_ctor_get(v_x_281_, 1);
v_isSharedCheck_352_ = !lean_is_exclusive(v_x_281_);
if (v_isSharedCheck_352_ == 0)
{
v___x_340_ = v_x_281_;
v_isShared_341_ = v_isSharedCheck_352_;
goto v_resetjp_339_;
}
else
{
lean_inc(v_vs_338_);
lean_inc(v_ks_337_);
lean_dec(v_x_281_);
v___x_340_ = lean_box(0);
v_isShared_341_ = v_isSharedCheck_352_;
goto v_resetjp_339_;
}
v_resetjp_339_:
{
lean_object* v___x_342_; 
v___x_342_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0_spec__1(v___x_280_, v_ks_337_, v_x_283_);
if (lean_obj_tag(v___x_342_) == 0)
{
lean_object* v___x_344_; 
if (v_isShared_341_ == 0)
{
v___x_344_ = v___x_340_;
goto v_reusejp_343_;
}
else
{
lean_object* v_reuseFailAlloc_345_; 
v_reuseFailAlloc_345_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_345_, 0, v_ks_337_);
lean_ctor_set(v_reuseFailAlloc_345_, 1, v_vs_338_);
v___x_344_ = v_reuseFailAlloc_345_;
goto v_reusejp_343_;
}
v_reusejp_343_:
{
return v___x_344_;
}
}
else
{
lean_object* v_val_346_; lean_object* v_keys_x27_347_; lean_object* v_vals_x27_348_; lean_object* v___x_350_; 
v_val_346_ = lean_ctor_get(v___x_342_, 0);
lean_inc_n(v_val_346_, 2);
lean_dec_ref_known(v___x_342_, 1);
v_keys_x27_347_ = l_Array_eraseIdx___redArg(v_ks_337_, v_val_346_);
v_vals_x27_348_ = l_Array_eraseIdx___redArg(v_vs_338_, v_val_346_);
if (v_isShared_341_ == 0)
{
lean_ctor_set(v___x_340_, 1, v_vals_x27_348_);
lean_ctor_set(v___x_340_, 0, v_keys_x27_347_);
v___x_350_ = v___x_340_;
goto v_reusejp_349_;
}
else
{
lean_object* v_reuseFailAlloc_351_; 
v_reuseFailAlloc_351_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_351_, 0, v_keys_x27_347_);
lean_ctor_set(v_reuseFailAlloc_351_, 1, v_vals_x27_348_);
v___x_350_ = v_reuseFailAlloc_351_;
goto v_reusejp_349_;
}
v_reusejp_349_:
{
return v___x_350_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg___boxed(lean_object* v___x_353_, lean_object* v_x_354_, lean_object* v_x_355_, lean_object* v_x_356_){
_start:
{
size_t v_x_23273__boxed_357_; lean_object* v_res_358_; 
v_x_23273__boxed_357_ = lean_unbox_usize(v_x_355_);
lean_dec(v_x_355_);
v_res_358_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_353_, v_x_354_, v_x_23273__boxed_357_, v_x_356_);
lean_dec_ref(v___x_353_);
return v_res_358_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(lean_object* v___x_359_, lean_object* v_x_360_, lean_object* v_x_361_){
_start:
{
uint64_t v___x_362_; size_t v_h_363_; lean_object* v___x_364_; 
v___x_362_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_359_, v_x_361_);
v_h_363_ = lean_uint64_to_usize(v___x_362_);
v___x_364_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_359_, v_x_360_, v_h_363_, v_x_361_);
return v___x_364_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg___boxed(lean_object* v___x_365_, lean_object* v_x_366_, lean_object* v_x_367_){
_start:
{
lean_object* v_res_368_; 
v_res_368_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v___x_365_, v_x_366_, v_x_367_);
lean_dec_ref(v___x_365_);
return v_res_368_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6(void){
_start:
{
lean_object* v___x_379_; lean_object* v___x_380_; lean_object* v___x_381_; 
v___x_379_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_380_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_381_ = l_Lean_Name_append(v___x_380_, v___x_379_);
return v___x_381_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8(void){
_start:
{
lean_object* v___x_383_; lean_object* v___x_384_; 
v___x_383_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__7));
v___x_384_ = l_Lean_stringToMessageData(v___x_383_);
return v___x_384_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(lean_object* v_as_x27_385_, lean_object* v_b_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_, lean_object* v___y_392_, lean_object* v___y_393_, lean_object* v___y_394_, lean_object* v___y_395_, lean_object* v___y_396_){
_start:
{
if (lean_obj_tag(v_as_x27_385_) == 0)
{
lean_object* v___x_398_; 
v___x_398_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_398_, 0, v_b_386_);
return v___x_398_;
}
else
{
lean_object* v_head_399_; lean_object* v_tail_400_; lean_object* v___x_401_; lean_object* v___y_403_; uint8_t v___x_448_; 
v_head_399_ = lean_ctor_get(v_as_x27_385_, 0);
v_tail_400_ = lean_ctor_get(v_as_x27_385_, 1);
v___x_401_ = lean_box(0);
v___x_448_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(v_head_399_);
if (v___x_448_ == 0)
{
v_as_x27_385_ = v_tail_400_;
v_b_386_ = v___x_401_;
goto _start;
}
else
{
lean_object* v___x_450_; 
lean_inc(v_head_399_);
v___x_450_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_head_399_, v___y_387_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
if (lean_obj_tag(v___x_450_) == 0)
{
lean_object* v_a_451_; uint8_t v___x_452_; 
v_a_451_ = lean_ctor_get(v___x_450_, 0);
lean_inc(v_a_451_);
lean_dec_ref_known(v___x_450_, 1);
v___x_452_ = lean_unbox(v_a_451_);
lean_dec(v_a_451_);
if (v___x_452_ == 0)
{
v_as_x27_385_ = v_tail_400_;
v_b_386_ = v___x_401_;
goto _start;
}
else
{
lean_object* v_toCold_454_; lean_object* v_options_455_; uint8_t v_hasTrace_456_; 
v_toCold_454_ = lean_ctor_get(v___y_395_, 0);
v_options_455_ = lean_ctor_get(v_toCold_454_, 2);
v_hasTrace_456_ = lean_ctor_get_uint8(v_options_455_, sizeof(void*)*1);
if (v_hasTrace_456_ == 0)
{
v___y_403_ = v___y_387_;
goto v___jp_402_;
}
else
{
lean_object* v_inheritedTraceOptions_457_; lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___x_460_; 
v_inheritedTraceOptions_457_ = lean_ctor_get(v_toCold_454_, 11);
v___x_458_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_459_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6);
v___x_460_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_457_, v_options_455_, v___x_459_);
if (v___x_460_ == 0)
{
v___y_403_ = v___y_387_;
goto v___jp_402_;
}
else
{
lean_object* v___x_461_; 
v___x_461_ = l_Lean_Meta_Grind_updateLastTag(v___y_387_, v___y_388_, v___y_389_, v___y_390_, v___y_391_, v___y_392_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
if (lean_obj_tag(v___x_461_) == 0)
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; 
lean_dec_ref_known(v___x_461_, 1);
v___x_462_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__8);
lean_inc(v_head_399_);
v___x_463_ = l_Lean_MessageData_ofExpr(v_head_399_);
v___x_464_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_464_, 0, v___x_462_);
lean_ctor_set(v___x_464_, 1, v___x_463_);
v___x_465_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_458_, v___x_464_, v___y_393_, v___y_394_, v___y_395_, v___y_396_);
if (lean_obj_tag(v___x_465_) == 0)
{
lean_dec_ref_known(v___x_465_, 1);
v___y_403_ = v___y_387_;
goto v___jp_402_;
}
else
{
return v___x_465_;
}
}
else
{
return v___x_461_;
}
}
}
}
}
else
{
lean_object* v_a_466_; lean_object* v___x_468_; uint8_t v_isShared_469_; uint8_t v_isSharedCheck_473_; 
v_a_466_ = lean_ctor_get(v___x_450_, 0);
v_isSharedCheck_473_ = !lean_is_exclusive(v___x_450_);
if (v_isSharedCheck_473_ == 0)
{
v___x_468_ = v___x_450_;
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
else
{
lean_inc(v_a_466_);
lean_dec(v___x_450_);
v___x_468_ = lean_box(0);
v_isShared_469_ = v_isSharedCheck_473_;
goto v_resetjp_467_;
}
v_resetjp_467_:
{
lean_object* v___x_471_; 
if (v_isShared_469_ == 0)
{
v___x_471_ = v___x_468_;
goto v_reusejp_470_;
}
else
{
lean_object* v_reuseFailAlloc_472_; 
v_reuseFailAlloc_472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_472_, 0, v_a_466_);
v___x_471_ = v_reuseFailAlloc_472_;
goto v_reusejp_470_;
}
v_reusejp_470_:
{
return v___x_471_;
}
}
}
}
v___jp_402_:
{
lean_object* v___x_404_; lean_object* v_toGoalState_405_; lean_object* v_mvarId_406_; lean_object* v___x_408_; uint8_t v_isShared_409_; uint8_t v_isSharedCheck_447_; 
v___x_404_ = lean_st_ref_take(v___y_403_);
v_toGoalState_405_ = lean_ctor_get(v___x_404_, 0);
v_mvarId_406_ = lean_ctor_get(v___x_404_, 1);
v_isSharedCheck_447_ = !lean_is_exclusive(v___x_404_);
if (v_isSharedCheck_447_ == 0)
{
v___x_408_ = v___x_404_;
v_isShared_409_ = v_isSharedCheck_447_;
goto v_resetjp_407_;
}
else
{
lean_inc(v_mvarId_406_);
lean_inc(v_toGoalState_405_);
lean_dec(v___x_404_);
v___x_408_ = lean_box(0);
v_isShared_409_ = v_isSharedCheck_447_;
goto v_resetjp_407_;
}
v_resetjp_407_:
{
lean_object* v_nextDeclIdx_410_; lean_object* v_enodeMap_411_; lean_object* v_exprs_412_; lean_object* v_parents_413_; lean_object* v_congrTable_414_; lean_object* v_appMap_415_; lean_object* v_indicesFound_416_; lean_object* v_toProcess_417_; lean_object* v_internalizing_418_; uint8_t v_inconsistent_419_; lean_object* v_nextIdx_420_; lean_object* v_newRawFacts_421_; lean_object* v_facts_422_; lean_object* v_extThms_423_; lean_object* v_numExtInstances_424_; lean_object* v_ematch_425_; lean_object* v_inj_426_; lean_object* v_split_427_; lean_object* v_clean_428_; lean_object* v_sstates_429_; lean_object* v_goalStack_430_; uint64_t v_introBase_431_; lean_object* v_numIntros_432_; lean_object* v_relevance_433_; lean_object* v___x_435_; uint8_t v_isShared_436_; uint8_t v_isSharedCheck_446_; 
v_nextDeclIdx_410_ = lean_ctor_get(v_toGoalState_405_, 0);
v_enodeMap_411_ = lean_ctor_get(v_toGoalState_405_, 1);
v_exprs_412_ = lean_ctor_get(v_toGoalState_405_, 2);
v_parents_413_ = lean_ctor_get(v_toGoalState_405_, 3);
v_congrTable_414_ = lean_ctor_get(v_toGoalState_405_, 4);
v_appMap_415_ = lean_ctor_get(v_toGoalState_405_, 5);
v_indicesFound_416_ = lean_ctor_get(v_toGoalState_405_, 6);
v_toProcess_417_ = lean_ctor_get(v_toGoalState_405_, 7);
v_internalizing_418_ = lean_ctor_get(v_toGoalState_405_, 8);
v_inconsistent_419_ = lean_ctor_get_uint8(v_toGoalState_405_, sizeof(void*)*22 + 8);
v_nextIdx_420_ = lean_ctor_get(v_toGoalState_405_, 9);
v_newRawFacts_421_ = lean_ctor_get(v_toGoalState_405_, 10);
v_facts_422_ = lean_ctor_get(v_toGoalState_405_, 11);
v_extThms_423_ = lean_ctor_get(v_toGoalState_405_, 12);
v_numExtInstances_424_ = lean_ctor_get(v_toGoalState_405_, 13);
v_ematch_425_ = lean_ctor_get(v_toGoalState_405_, 14);
v_inj_426_ = lean_ctor_get(v_toGoalState_405_, 15);
v_split_427_ = lean_ctor_get(v_toGoalState_405_, 16);
v_clean_428_ = lean_ctor_get(v_toGoalState_405_, 17);
v_sstates_429_ = lean_ctor_get(v_toGoalState_405_, 18);
v_goalStack_430_ = lean_ctor_get(v_toGoalState_405_, 19);
v_introBase_431_ = lean_ctor_get_uint64(v_toGoalState_405_, sizeof(void*)*22);
v_numIntros_432_ = lean_ctor_get(v_toGoalState_405_, 20);
v_relevance_433_ = lean_ctor_get(v_toGoalState_405_, 21);
v_isSharedCheck_446_ = !lean_is_exclusive(v_toGoalState_405_);
if (v_isSharedCheck_446_ == 0)
{
v___x_435_ = v_toGoalState_405_;
v_isShared_436_ = v_isSharedCheck_446_;
goto v_resetjp_434_;
}
else
{
lean_inc(v_relevance_433_);
lean_inc(v_numIntros_432_);
lean_inc(v_goalStack_430_);
lean_inc(v_sstates_429_);
lean_inc(v_clean_428_);
lean_inc(v_split_427_);
lean_inc(v_inj_426_);
lean_inc(v_ematch_425_);
lean_inc(v_numExtInstances_424_);
lean_inc(v_extThms_423_);
lean_inc(v_facts_422_);
lean_inc(v_newRawFacts_421_);
lean_inc(v_nextIdx_420_);
lean_inc(v_internalizing_418_);
lean_inc(v_toProcess_417_);
lean_inc(v_indicesFound_416_);
lean_inc(v_appMap_415_);
lean_inc(v_congrTable_414_);
lean_inc(v_parents_413_);
lean_inc(v_exprs_412_);
lean_inc(v_enodeMap_411_);
lean_inc(v_nextDeclIdx_410_);
lean_dec(v_toGoalState_405_);
v___x_435_ = lean_box(0);
v_isShared_436_ = v_isSharedCheck_446_;
goto v_resetjp_434_;
}
v_resetjp_434_:
{
lean_object* v___x_437_; lean_object* v___x_439_; 
lean_inc(v_head_399_);
v___x_437_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v_enodeMap_411_, v_congrTable_414_, v_head_399_);
if (v_isShared_436_ == 0)
{
lean_ctor_set(v___x_435_, 4, v___x_437_);
v___x_439_ = v___x_435_;
goto v_reusejp_438_;
}
else
{
lean_object* v_reuseFailAlloc_445_; 
v_reuseFailAlloc_445_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_445_, 0, v_nextDeclIdx_410_);
lean_ctor_set(v_reuseFailAlloc_445_, 1, v_enodeMap_411_);
lean_ctor_set(v_reuseFailAlloc_445_, 2, v_exprs_412_);
lean_ctor_set(v_reuseFailAlloc_445_, 3, v_parents_413_);
lean_ctor_set(v_reuseFailAlloc_445_, 4, v___x_437_);
lean_ctor_set(v_reuseFailAlloc_445_, 5, v_appMap_415_);
lean_ctor_set(v_reuseFailAlloc_445_, 6, v_indicesFound_416_);
lean_ctor_set(v_reuseFailAlloc_445_, 7, v_toProcess_417_);
lean_ctor_set(v_reuseFailAlloc_445_, 8, v_internalizing_418_);
lean_ctor_set(v_reuseFailAlloc_445_, 9, v_nextIdx_420_);
lean_ctor_set(v_reuseFailAlloc_445_, 10, v_newRawFacts_421_);
lean_ctor_set(v_reuseFailAlloc_445_, 11, v_facts_422_);
lean_ctor_set(v_reuseFailAlloc_445_, 12, v_extThms_423_);
lean_ctor_set(v_reuseFailAlloc_445_, 13, v_numExtInstances_424_);
lean_ctor_set(v_reuseFailAlloc_445_, 14, v_ematch_425_);
lean_ctor_set(v_reuseFailAlloc_445_, 15, v_inj_426_);
lean_ctor_set(v_reuseFailAlloc_445_, 16, v_split_427_);
lean_ctor_set(v_reuseFailAlloc_445_, 17, v_clean_428_);
lean_ctor_set(v_reuseFailAlloc_445_, 18, v_sstates_429_);
lean_ctor_set(v_reuseFailAlloc_445_, 19, v_goalStack_430_);
lean_ctor_set(v_reuseFailAlloc_445_, 20, v_numIntros_432_);
lean_ctor_set(v_reuseFailAlloc_445_, 21, v_relevance_433_);
lean_ctor_set_uint8(v_reuseFailAlloc_445_, sizeof(void*)*22 + 8, v_inconsistent_419_);
lean_ctor_set_uint64(v_reuseFailAlloc_445_, sizeof(void*)*22, v_introBase_431_);
v___x_439_ = v_reuseFailAlloc_445_;
goto v_reusejp_438_;
}
v_reusejp_438_:
{
lean_object* v___x_441_; 
if (v_isShared_409_ == 0)
{
lean_ctor_set(v___x_408_, 0, v___x_439_);
v___x_441_ = v___x_408_;
goto v_reusejp_440_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v___x_439_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v_mvarId_406_);
v___x_441_ = v_reuseFailAlloc_444_;
goto v_reusejp_440_;
}
v_reusejp_440_:
{
lean_object* v___x_442_; 
v___x_442_ = lean_st_ref_put(v___y_403_, v___x_441_);
v_as_x27_385_ = v_tail_400_;
v_b_386_ = v___x_401_;
goto _start;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___boxed(lean_object* v_as_x27_474_, lean_object* v_b_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_, lean_object* v___y_482_, lean_object* v___y_483_, lean_object* v___y_484_, lean_object* v___y_485_, lean_object* v___y_486_){
_start:
{
lean_object* v_res_487_; 
v_res_487_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v_as_x27_474_, v_b_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_, v___y_481_, v___y_482_, v___y_483_, v___y_484_, v___y_485_);
lean_dec(v___y_485_);
lean_dec_ref(v___y_484_);
lean_dec(v___y_483_);
lean_dec_ref(v___y_482_);
lean_dec(v___y_481_);
lean_dec_ref(v___y_480_);
lean_dec(v___y_479_);
lean_dec_ref(v___y_478_);
lean_dec(v___y_477_);
lean_dec(v___y_476_);
lean_dec(v_as_x27_474_);
return v_res_487_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(lean_object* v_root_488_, lean_object* v_a_489_, lean_object* v_a_490_, lean_object* v_a_491_, lean_object* v_a_492_, lean_object* v_a_493_, lean_object* v_a_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_Lean_Meta_Grind_getParents___redArg(v_root_488_, v_a_489_);
if (lean_obj_tag(v___x_500_) == 0)
{
lean_object* v_a_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; 
v_a_501_ = lean_ctor_get(v___x_500_, 0);
lean_inc(v_a_501_);
lean_dec_ref_known(v___x_500_, 1);
v___x_502_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_501_);
v___x_503_ = lean_box(0);
v___x_504_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v___x_502_, v___x_503_, v_a_489_, v_a_490_, v_a_491_, v_a_492_, v_a_493_, v_a_494_, v_a_495_, v_a_496_, v_a_497_, v_a_498_);
lean_dec(v___x_502_);
if (lean_obj_tag(v___x_504_) == 0)
{
lean_object* v___x_506_; uint8_t v_isShared_507_; uint8_t v_isSharedCheck_511_; 
v_isSharedCheck_511_ = !lean_is_exclusive(v___x_504_);
if (v_isSharedCheck_511_ == 0)
{
lean_object* v_unused_512_; 
v_unused_512_ = lean_ctor_get(v___x_504_, 0);
lean_dec(v_unused_512_);
v___x_506_ = v___x_504_;
v_isShared_507_ = v_isSharedCheck_511_;
goto v_resetjp_505_;
}
else
{
lean_dec(v___x_504_);
v___x_506_ = lean_box(0);
v_isShared_507_ = v_isSharedCheck_511_;
goto v_resetjp_505_;
}
v_resetjp_505_:
{
lean_object* v___x_509_; 
if (v_isShared_507_ == 0)
{
lean_ctor_set(v___x_506_, 0, v_a_501_);
v___x_509_ = v___x_506_;
goto v_reusejp_508_;
}
else
{
lean_object* v_reuseFailAlloc_510_; 
v_reuseFailAlloc_510_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_510_, 0, v_a_501_);
v___x_509_ = v_reuseFailAlloc_510_;
goto v_reusejp_508_;
}
v_reusejp_508_:
{
return v___x_509_;
}
}
}
else
{
lean_object* v_a_513_; lean_object* v___x_515_; uint8_t v_isShared_516_; uint8_t v_isSharedCheck_520_; 
lean_dec(v_a_501_);
v_a_513_ = lean_ctor_get(v___x_504_, 0);
v_isSharedCheck_520_ = !lean_is_exclusive(v___x_504_);
if (v_isSharedCheck_520_ == 0)
{
v___x_515_ = v___x_504_;
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
else
{
lean_inc(v_a_513_);
lean_dec(v___x_504_);
v___x_515_ = lean_box(0);
v_isShared_516_ = v_isSharedCheck_520_;
goto v_resetjp_514_;
}
v_resetjp_514_:
{
lean_object* v___x_518_; 
if (v_isShared_516_ == 0)
{
v___x_518_ = v___x_515_;
goto v_reusejp_517_;
}
else
{
lean_object* v_reuseFailAlloc_519_; 
v_reuseFailAlloc_519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_519_, 0, v_a_513_);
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
else
{
return v___x_500_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents___boxed(lean_object* v_root_521_, lean_object* v_a_522_, lean_object* v_a_523_, lean_object* v_a_524_, lean_object* v_a_525_, lean_object* v_a_526_, lean_object* v_a_527_, lean_object* v_a_528_, lean_object* v_a_529_, lean_object* v_a_530_, lean_object* v_a_531_, lean_object* v_a_532_){
_start:
{
lean_object* v_res_533_; 
v_res_533_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(v_root_521_, v_a_522_, v_a_523_, v_a_524_, v_a_525_, v_a_526_, v_a_527_, v_a_528_, v_a_529_, v_a_530_, v_a_531_);
lean_dec(v_a_531_);
lean_dec_ref(v_a_530_);
lean_dec(v_a_529_);
lean_dec_ref(v_a_528_);
lean_dec(v_a_527_);
lean_dec_ref(v_a_526_);
lean_dec(v_a_525_);
lean_dec_ref(v_a_524_);
lean_dec(v_a_523_);
lean_dec(v_a_522_);
lean_dec_ref(v_root_521_);
return v_res_533_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0(lean_object* v___x_534_, lean_object* v_00_u03b2_535_, lean_object* v_x_536_, lean_object* v_x_537_){
_start:
{
lean_object* v___x_538_; 
v___x_538_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___redArg(v___x_534_, v_x_536_, v_x_537_);
return v___x_538_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0___boxed(lean_object* v___x_539_, lean_object* v_00_u03b2_540_, lean_object* v_x_541_, lean_object* v_x_542_){
_start:
{
lean_object* v_res_543_; 
v_res_543_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0(v___x_539_, v_00_u03b2_540_, v_x_541_, v_x_542_);
lean_dec_ref(v___x_539_);
return v_res_543_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1(lean_object* v_cls_544_, lean_object* v_msg_545_, lean_object* v___y_546_, lean_object* v___y_547_, lean_object* v___y_548_, lean_object* v___y_549_, lean_object* v___y_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_){
_start:
{
lean_object* v___x_557_; 
v___x_557_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_544_, v_msg_545_, v___y_552_, v___y_553_, v___y_554_, v___y_555_);
return v___x_557_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___boxed(lean_object* v_cls_558_, lean_object* v_msg_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_, lean_object* v___y_566_, lean_object* v___y_567_, lean_object* v___y_568_, lean_object* v___y_569_, lean_object* v___y_570_){
_start:
{
lean_object* v_res_571_; 
v_res_571_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1(v_cls_558_, v_msg_559_, v___y_560_, v___y_561_, v___y_562_, v___y_563_, v___y_564_, v___y_565_, v___y_566_, v___y_567_, v___y_568_, v___y_569_);
lean_dec(v___y_569_);
lean_dec_ref(v___y_568_);
lean_dec(v___y_567_);
lean_dec_ref(v___y_566_);
lean_dec(v___y_565_);
lean_dec_ref(v___y_564_);
lean_dec(v___y_563_);
lean_dec_ref(v___y_562_);
lean_dec(v___y_561_);
lean_dec(v___y_560_);
return v_res_571_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2(lean_object* v_as_572_, lean_object* v_as_x27_573_, lean_object* v_b_574_, lean_object* v_a_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_, lean_object* v___y_585_){
_start:
{
lean_object* v___x_587_; 
v___x_587_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg(v_as_x27_573_, v_b_574_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_);
return v___x_587_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___boxed(lean_object* v_as_588_, lean_object* v_as_x27_589_, lean_object* v_b_590_, lean_object* v_a_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_, lean_object* v___y_598_, lean_object* v___y_599_, lean_object* v___y_600_, lean_object* v___y_601_, lean_object* v___y_602_){
_start:
{
lean_object* v_res_603_; 
v_res_603_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2(v_as_588_, v_as_x27_589_, v_b_590_, v_a_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_, v___y_598_, v___y_599_, v___y_600_, v___y_601_);
lean_dec(v___y_601_);
lean_dec_ref(v___y_600_);
lean_dec(v___y_599_);
lean_dec_ref(v___y_598_);
lean_dec(v___y_597_);
lean_dec_ref(v___y_596_);
lean_dec(v___y_595_);
lean_dec_ref(v___y_594_);
lean_dec(v___y_593_);
lean_dec(v___y_592_);
lean_dec(v_as_x27_589_);
lean_dec(v_as_588_);
return v_res_603_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0(lean_object* v___x_604_, lean_object* v_00_u03b2_605_, lean_object* v_x_606_, size_t v_x_607_, lean_object* v_x_608_){
_start:
{
lean_object* v___x_609_; 
v___x_609_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___redArg(v___x_604_, v_x_606_, v_x_607_, v_x_608_);
return v___x_609_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0___boxed(lean_object* v___x_610_, lean_object* v_00_u03b2_611_, lean_object* v_x_612_, lean_object* v_x_613_, lean_object* v_x_614_){
_start:
{
size_t v_x_23733__boxed_615_; lean_object* v_res_616_; 
v_x_23733__boxed_615_ = lean_unbox_usize(v_x_613_);
lean_dec(v_x_613_);
v_res_616_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__0_spec__0(v___x_610_, v_00_u03b2_611_, v_x_612_, v_x_23733__boxed_615_, v_x_614_);
lean_dec_ref(v___x_610_);
return v_res_616_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v___x_618_; lean_object* v___x_619_; 
v___x_618_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__0));
v___x_619_ = l_Lean_stringToMessageData(v___x_618_);
return v___x_619_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(lean_object* v_as_x27_620_, lean_object* v_b_621_, lean_object* v___y_622_, lean_object* v___y_623_, lean_object* v___y_624_, lean_object* v___y_625_, lean_object* v___y_626_, lean_object* v___y_627_, lean_object* v___y_628_, lean_object* v___y_629_, lean_object* v___y_630_, lean_object* v___y_631_){
_start:
{
if (lean_obj_tag(v_as_x27_620_) == 0)
{
lean_object* v___x_633_; 
v___x_633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_633_, 0, v_b_621_);
return v___x_633_;
}
else
{
lean_object* v_head_634_; lean_object* v_tail_635_; lean_object* v___x_636_; lean_object* v___y_638_; lean_object* v___y_639_; lean_object* v___y_640_; lean_object* v___y_641_; lean_object* v___y_642_; lean_object* v___y_643_; lean_object* v___y_644_; lean_object* v___y_645_; lean_object* v___y_646_; lean_object* v___y_647_; uint8_t v___x_650_; 
v_head_634_ = lean_ctor_get(v_as_x27_620_, 0);
v_tail_635_ = lean_ctor_get(v_as_x27_620_, 1);
v___x_636_ = lean_box(0);
v___x_650_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_isCongrRelevant(v_head_634_);
if (v___x_650_ == 0)
{
v_as_x27_620_ = v_tail_635_;
v_b_621_ = v___x_636_;
goto _start;
}
else
{
lean_object* v___x_652_; 
lean_inc(v_head_634_);
v___x_652_ = l_Lean_Meta_Grind_isCongrRoot___redArg(v_head_634_, v___y_622_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
if (lean_obj_tag(v___x_652_) == 0)
{
lean_object* v_a_653_; uint8_t v___x_654_; 
v_a_653_ = lean_ctor_get(v___x_652_, 0);
lean_inc(v_a_653_);
lean_dec_ref_known(v___x_652_, 1);
v___x_654_ = lean_unbox(v_a_653_);
lean_dec(v_a_653_);
if (v___x_654_ == 0)
{
v_as_x27_620_ = v_tail_635_;
v_b_621_ = v___x_636_;
goto _start;
}
else
{
lean_object* v_toCold_656_; lean_object* v_options_657_; uint8_t v_hasTrace_658_; 
v_toCold_656_ = lean_ctor_get(v___y_630_, 0);
v_options_657_ = lean_ctor_get(v_toCold_656_, 2);
v_hasTrace_658_ = lean_ctor_get_uint8(v_options_657_, sizeof(void*)*1);
if (v_hasTrace_658_ == 0)
{
v___y_638_ = v___y_622_;
v___y_639_ = v___y_623_;
v___y_640_ = v___y_624_;
v___y_641_ = v___y_625_;
v___y_642_ = v___y_626_;
v___y_643_ = v___y_627_;
v___y_644_ = v___y_628_;
v___y_645_ = v___y_629_;
v___y_646_ = v___y_630_;
v___y_647_ = v___y_631_;
goto v___jp_637_;
}
else
{
lean_object* v_inheritedTraceOptions_659_; lean_object* v___x_660_; lean_object* v___x_661_; uint8_t v___x_662_; 
v_inheritedTraceOptions_659_ = lean_ctor_get(v_toCold_656_, 11);
v___x_660_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__3));
v___x_661_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__6);
v___x_662_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_659_, v_options_657_, v___x_661_);
if (v___x_662_ == 0)
{
v___y_638_ = v___y_622_;
v___y_639_ = v___y_623_;
v___y_640_ = v___y_624_;
v___y_641_ = v___y_625_;
v___y_642_ = v___y_626_;
v___y_643_ = v___y_627_;
v___y_644_ = v___y_628_;
v___y_645_ = v___y_629_;
v___y_646_ = v___y_630_;
v___y_647_ = v___y_631_;
goto v___jp_637_;
}
else
{
lean_object* v___x_663_; 
v___x_663_ = l_Lean_Meta_Grind_updateLastTag(v___y_622_, v___y_623_, v___y_624_, v___y_625_, v___y_626_, v___y_627_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
if (lean_obj_tag(v___x_663_) == 0)
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; 
lean_dec_ref_known(v___x_663_, 1);
v___x_664_ = lean_obj_once(&l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___closed__1);
lean_inc(v_head_634_);
v___x_665_ = l_Lean_MessageData_ofExpr(v_head_634_);
v___x_666_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_666_, 0, v___x_664_);
lean_ctor_set(v___x_666_, 1, v___x_665_);
v___x_667_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_660_, v___x_666_, v___y_628_, v___y_629_, v___y_630_, v___y_631_);
if (lean_obj_tag(v___x_667_) == 0)
{
lean_dec_ref_known(v___x_667_, 1);
v___y_638_ = v___y_622_;
v___y_639_ = v___y_623_;
v___y_640_ = v___y_624_;
v___y_641_ = v___y_625_;
v___y_642_ = v___y_626_;
v___y_643_ = v___y_627_;
v___y_644_ = v___y_628_;
v___y_645_ = v___y_629_;
v___y_646_ = v___y_630_;
v___y_647_ = v___y_631_;
goto v___jp_637_;
}
else
{
return v___x_667_;
}
}
else
{
return v___x_663_;
}
}
}
}
}
else
{
lean_object* v_a_668_; lean_object* v___x_670_; uint8_t v_isShared_671_; uint8_t v_isSharedCheck_675_; 
v_a_668_ = lean_ctor_get(v___x_652_, 0);
v_isSharedCheck_675_ = !lean_is_exclusive(v___x_652_);
if (v_isSharedCheck_675_ == 0)
{
v___x_670_ = v___x_652_;
v_isShared_671_ = v_isSharedCheck_675_;
goto v_resetjp_669_;
}
else
{
lean_inc(v_a_668_);
lean_dec(v___x_652_);
v___x_670_ = lean_box(0);
v_isShared_671_ = v_isSharedCheck_675_;
goto v_resetjp_669_;
}
v_resetjp_669_:
{
lean_object* v___x_673_; 
if (v_isShared_671_ == 0)
{
v___x_673_ = v___x_670_;
goto v_reusejp_672_;
}
else
{
lean_object* v_reuseFailAlloc_674_; 
v_reuseFailAlloc_674_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_674_, 0, v_a_668_);
v___x_673_ = v_reuseFailAlloc_674_;
goto v_reusejp_672_;
}
v_reusejp_672_:
{
return v___x_673_;
}
}
}
}
v___jp_637_:
{
lean_object* v___x_648_; 
lean_inc(v_head_634_);
v___x_648_ = l_Lean_Meta_Grind_addCongrTable(v_head_634_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_, v___y_644_, v___y_645_, v___y_646_, v___y_647_);
if (lean_obj_tag(v___x_648_) == 0)
{
lean_dec_ref_known(v___x_648_, 1);
v_as_x27_620_ = v_tail_635_;
v_b_621_ = v___x_636_;
goto _start;
}
else
{
return v___x_648_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg___boxed(lean_object* v_as_x27_676_, lean_object* v_b_677_, lean_object* v___y_678_, lean_object* v___y_679_, lean_object* v___y_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_, lean_object* v___y_686_, lean_object* v___y_687_, lean_object* v___y_688_){
_start:
{
lean_object* v_res_689_; 
v_res_689_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v_as_x27_676_, v_b_677_, v___y_678_, v___y_679_, v___y_680_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_, v___y_686_, v___y_687_);
lean_dec(v___y_687_);
lean_dec_ref(v___y_686_);
lean_dec(v___y_685_);
lean_dec_ref(v___y_684_);
lean_dec(v___y_683_);
lean_dec_ref(v___y_682_);
lean_dec(v___y_681_);
lean_dec_ref(v___y_680_);
lean_dec(v___y_679_);
lean_dec(v___y_678_);
lean_dec(v_as_x27_676_);
return v_res_689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(lean_object* v_parents_690_, lean_object* v_a_691_, lean_object* v_a_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_, lean_object* v_a_699_, lean_object* v_a_700_){
_start:
{
lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___x_704_; 
v___x_702_ = l_Lean_Meta_Grind_ParentSet_elems(v_parents_690_);
v___x_703_ = lean_box(0);
v___x_704_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v___x_702_, v___x_703_, v_a_691_, v_a_692_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_, v_a_699_, v_a_700_);
lean_dec(v___x_702_);
if (lean_obj_tag(v___x_704_) == 0)
{
lean_object* v___x_706_; uint8_t v_isShared_707_; uint8_t v_isSharedCheck_711_; 
v_isSharedCheck_711_ = !lean_is_exclusive(v___x_704_);
if (v_isSharedCheck_711_ == 0)
{
lean_object* v_unused_712_; 
v_unused_712_ = lean_ctor_get(v___x_704_, 0);
lean_dec(v_unused_712_);
v___x_706_ = v___x_704_;
v_isShared_707_ = v_isSharedCheck_711_;
goto v_resetjp_705_;
}
else
{
lean_dec(v___x_704_);
v___x_706_ = lean_box(0);
v_isShared_707_ = v_isSharedCheck_711_;
goto v_resetjp_705_;
}
v_resetjp_705_:
{
lean_object* v___x_709_; 
if (v_isShared_707_ == 0)
{
lean_ctor_set(v___x_706_, 0, v___x_703_);
v___x_709_ = v___x_706_;
goto v_reusejp_708_;
}
else
{
lean_object* v_reuseFailAlloc_710_; 
v_reuseFailAlloc_710_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_710_, 0, v___x_703_);
v___x_709_ = v_reuseFailAlloc_710_;
goto v_reusejp_708_;
}
v_reusejp_708_:
{
return v___x_709_;
}
}
}
else
{
return v___x_704_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents___boxed(lean_object* v_parents_713_, lean_object* v_a_714_, lean_object* v_a_715_, lean_object* v_a_716_, lean_object* v_a_717_, lean_object* v_a_718_, lean_object* v_a_719_, lean_object* v_a_720_, lean_object* v_a_721_, lean_object* v_a_722_, lean_object* v_a_723_, lean_object* v_a_724_){
_start:
{
lean_object* v_res_725_; 
v_res_725_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(v_parents_713_, v_a_714_, v_a_715_, v_a_716_, v_a_717_, v_a_718_, v_a_719_, v_a_720_, v_a_721_, v_a_722_, v_a_723_);
lean_dec(v_a_723_);
lean_dec_ref(v_a_722_);
lean_dec(v_a_721_);
lean_dec_ref(v_a_720_);
lean_dec(v_a_719_);
lean_dec_ref(v_a_718_);
lean_dec(v_a_717_);
lean_dec_ref(v_a_716_);
lean_dec(v_a_715_);
lean_dec(v_a_714_);
lean_dec_ref(v_parents_713_);
return v_res_725_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0(lean_object* v_as_726_, lean_object* v_as_x27_727_, lean_object* v_b_728_, lean_object* v_a_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_, lean_object* v___y_735_, lean_object* v___y_736_, lean_object* v___y_737_, lean_object* v___y_738_, lean_object* v___y_739_){
_start:
{
lean_object* v___x_741_; 
v___x_741_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___redArg(v_as_x27_727_, v_b_728_, v___y_730_, v___y_731_, v___y_732_, v___y_733_, v___y_734_, v___y_735_, v___y_736_, v___y_737_, v___y_738_, v___y_739_);
return v___x_741_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0___boxed(lean_object* v_as_742_, lean_object* v_as_x27_743_, lean_object* v_b_744_, lean_object* v_a_745_, lean_object* v___y_746_, lean_object* v___y_747_, lean_object* v___y_748_, lean_object* v___y_749_, lean_object* v___y_750_, lean_object* v___y_751_, lean_object* v___y_752_, lean_object* v___y_753_, lean_object* v___y_754_, lean_object* v___y_755_, lean_object* v___y_756_){
_start:
{
lean_object* v_res_757_; 
v_res_757_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents_spec__0(v_as_742_, v_as_x27_743_, v_b_744_, v_a_745_, v___y_746_, v___y_747_, v___y_748_, v___y_749_, v___y_750_, v___y_751_, v___y_752_, v___y_753_, v___y_754_, v___y_755_);
lean_dec(v___y_755_);
lean_dec_ref(v___y_754_);
lean_dec(v___y_753_);
lean_dec_ref(v___y_752_);
lean_dec(v___y_751_);
lean_dec_ref(v___y_750_);
lean_dec(v___y_749_);
lean_dec_ref(v___y_748_);
lean_dec(v___y_747_);
lean_dec(v___y_746_);
lean_dec(v_as_x27_743_);
lean_dec(v_as_742_);
return v_res_757_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_keys_758_, lean_object* v_i_759_, lean_object* v_k_760_){
_start:
{
lean_object* v___x_761_; uint8_t v___x_762_; 
v___x_761_ = lean_array_get_size(v_keys_758_);
v___x_762_ = lean_nat_dec_lt(v_i_759_, v___x_761_);
if (v___x_762_ == 0)
{
lean_dec(v_i_759_);
return v___x_762_;
}
else
{
lean_object* v_k_x27_763_; uint8_t v___x_764_; 
v_k_x27_763_ = lean_array_fget_borrowed(v_keys_758_, v_i_759_);
v___x_764_ = l_Lean_instBEqMVarId_beq(v_k_760_, v_k_x27_763_);
if (v___x_764_ == 0)
{
lean_object* v___x_765_; lean_object* v___x_766_; 
v___x_765_ = lean_unsigned_to_nat(1u);
v___x_766_ = lean_nat_add(v_i_759_, v___x_765_);
lean_dec(v_i_759_);
v_i_759_ = v___x_766_;
goto _start;
}
else
{
lean_dec(v_i_759_);
return v___x_762_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_keys_768_, lean_object* v_i_769_, lean_object* v_k_770_){
_start:
{
uint8_t v_res_771_; lean_object* v_r_772_; 
v_res_771_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_768_, v_i_769_, v_k_770_);
lean_dec(v_k_770_);
lean_dec_ref(v_keys_768_);
v_r_772_ = lean_box(v_res_771_);
return v_r_772_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(lean_object* v_x_773_, size_t v_x_774_, lean_object* v_x_775_){
_start:
{
if (lean_obj_tag(v_x_773_) == 0)
{
lean_object* v_es_776_; lean_object* v___x_777_; size_t v___x_778_; size_t v___x_779_; lean_object* v_j_780_; lean_object* v___x_781_; 
v_es_776_ = lean_ctor_get(v_x_773_, 0);
v___x_777_ = lean_box(2);
v___x_778_ = ((size_t)31ULL);
v___x_779_ = lean_usize_land(v_x_774_, v___x_778_);
v_j_780_ = lean_usize_to_nat(v___x_779_);
v___x_781_ = lean_array_get_borrowed(v___x_777_, v_es_776_, v_j_780_);
lean_dec(v_j_780_);
switch(lean_obj_tag(v___x_781_))
{
case 0:
{
lean_object* v_key_782_; uint8_t v___x_783_; 
v_key_782_ = lean_ctor_get(v___x_781_, 0);
v___x_783_ = l_Lean_instBEqMVarId_beq(v_x_775_, v_key_782_);
return v___x_783_;
}
case 1:
{
lean_object* v_node_784_; size_t v___x_785_; size_t v___x_786_; 
v_node_784_ = lean_ctor_get(v___x_781_, 0);
v___x_785_ = ((size_t)5ULL);
v___x_786_ = lean_usize_shift_right(v_x_774_, v___x_785_);
v_x_773_ = v_node_784_;
v_x_774_ = v___x_786_;
goto _start;
}
default: 
{
uint8_t v___x_788_; 
v___x_788_ = 0;
return v___x_788_;
}
}
}
else
{
lean_object* v_ks_789_; lean_object* v___x_790_; uint8_t v___x_791_; 
v_ks_789_ = lean_ctor_get(v_x_773_, 0);
v___x_790_ = lean_unsigned_to_nat(0u);
v___x_791_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_ks_789_, v___x_790_, v_x_775_);
return v___x_791_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_792_, lean_object* v_x_793_, lean_object* v_x_794_){
_start:
{
size_t v_x_9681__boxed_795_; uint8_t v_res_796_; lean_object* v_r_797_; 
v_x_9681__boxed_795_ = lean_unbox_usize(v_x_793_);
lean_dec(v_x_793_);
v_res_796_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_792_, v_x_9681__boxed_795_, v_x_794_);
lean_dec(v_x_794_);
lean_dec_ref(v_x_792_);
v_r_797_ = lean_box(v_res_796_);
return v_r_797_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(lean_object* v_x_798_, lean_object* v_x_799_){
_start:
{
uint64_t v___x_800_; size_t v___x_801_; uint8_t v___x_802_; 
v___x_800_ = l_Lean_instHashableMVarId_hash(v_x_799_);
v___x_801_ = lean_uint64_to_usize(v___x_800_);
v___x_802_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_798_, v___x_801_, v_x_799_);
return v___x_802_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg___boxed(lean_object* v_x_803_, lean_object* v_x_804_){
_start:
{
uint8_t v_res_805_; lean_object* v_r_806_; 
v_res_805_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_x_803_, v_x_804_);
lean_dec(v_x_804_);
lean_dec_ref(v_x_803_);
v_r_806_ = lean_box(v_res_805_);
return v_r_806_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(lean_object* v_mvarId_807_, lean_object* v___y_808_){
_start:
{
lean_object* v___x_810_; lean_object* v_mctx_811_; lean_object* v_eAssignment_812_; uint8_t v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; 
v___x_810_ = lean_st_ref_get(v___y_808_);
v_mctx_811_ = lean_ctor_get(v___x_810_, 0);
lean_inc_ref(v_mctx_811_);
lean_dec(v___x_810_);
v_eAssignment_812_ = lean_ctor_get(v_mctx_811_, 8);
lean_inc_ref(v_eAssignment_812_);
lean_dec_ref(v_mctx_811_);
v___x_813_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_eAssignment_812_, v_mvarId_807_);
lean_dec_ref(v_eAssignment_812_);
v___x_814_ = lean_box(v___x_813_);
v___x_815_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_815_, 0, v___x_814_);
return v___x_815_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg___boxed(lean_object* v_mvarId_816_, lean_object* v___y_817_, lean_object* v___y_818_){
_start:
{
lean_object* v_res_819_; 
v_res_819_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_816_, v___y_817_);
lean_dec(v___y_817_);
lean_dec(v_mvarId_816_);
return v_res_819_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4(void){
_start:
{
lean_object* v___x_828_; lean_object* v___x_829_; lean_object* v___x_830_; 
v___x_828_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__3));
v___x_829_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__2));
v___x_830_ = l_Lean_mkConst(v___x_829_, v___x_828_);
return v___x_830_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8(void){
_start:
{
lean_object* v___x_836_; lean_object* v___x_837_; lean_object* v___x_838_; 
v___x_836_ = lean_box(0);
v___x_837_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__7));
v___x_838_ = l_Lean_mkConst(v___x_837_, v___x_836_);
return v___x_838_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(lean_object* v_a_839_, lean_object* v_a_840_, lean_object* v_a_841_, lean_object* v_a_842_, lean_object* v_a_843_, lean_object* v_a_844_, lean_object* v_a_845_, lean_object* v_a_846_, lean_object* v_a_847_, lean_object* v_a_848_){
_start:
{
lean_object* v___x_850_; lean_object* v_mvarId_851_; lean_object* v___x_852_; lean_object* v_a_853_; lean_object* v___x_855_; uint8_t v_isShared_856_; uint8_t v_isSharedCheck_906_; 
v___x_850_ = lean_st_ref_get(v_a_839_);
v_mvarId_851_ = lean_ctor_get(v___x_850_, 1);
lean_inc(v_mvarId_851_);
lean_dec(v___x_850_);
v___x_852_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_851_, v_a_846_);
lean_dec(v_mvarId_851_);
v_a_853_ = lean_ctor_get(v___x_852_, 0);
v_isSharedCheck_906_ = !lean_is_exclusive(v___x_852_);
if (v_isSharedCheck_906_ == 0)
{
v___x_855_ = v___x_852_;
v_isShared_856_ = v_isSharedCheck_906_;
goto v_resetjp_854_;
}
else
{
lean_inc(v_a_853_);
lean_dec(v___x_852_);
v___x_855_ = lean_box(0);
v_isShared_856_ = v_isSharedCheck_906_;
goto v_resetjp_854_;
}
v_resetjp_854_:
{
uint8_t v___x_857_; 
v___x_857_ = lean_unbox(v_a_853_);
lean_dec(v_a_853_);
if (v___x_857_ == 0)
{
lean_object* v___x_858_; 
lean_del_object(v___x_855_);
v___x_858_ = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_843_);
if (lean_obj_tag(v___x_858_) == 0)
{
lean_object* v_a_859_; lean_object* v___x_860_; 
v_a_859_ = lean_ctor_get(v___x_858_, 0);
lean_inc(v_a_859_);
lean_dec_ref_known(v___x_858_, 1);
v___x_860_ = l_Lean_Meta_Grind_mkEqFalseProof(v_a_859_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
if (lean_obj_tag(v___x_860_) == 0)
{
lean_object* v_a_861_; lean_object* v___x_862_; 
v_a_861_ = lean_ctor_get(v___x_860_, 0);
lean_inc(v_a_861_);
lean_dec_ref_known(v___x_860_, 1);
v___x_862_ = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_843_);
if (lean_obj_tag(v___x_862_) == 0)
{
lean_object* v_a_863_; lean_object* v___x_864_; 
v_a_863_ = lean_ctor_get(v___x_862_, 0);
lean_inc(v_a_863_);
lean_dec_ref_known(v___x_862_, 1);
v___x_864_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_843_);
if (lean_obj_tag(v___x_864_) == 0)
{
lean_object* v_a_865_; lean_object* v___x_866_; lean_object* v___x_867_; lean_object* v___x_868_; lean_object* v___x_869_; 
v_a_865_ = lean_ctor_get(v___x_864_, 0);
lean_inc(v_a_865_);
lean_dec_ref_known(v___x_864_, 1);
v___x_866_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4);
v___x_867_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__8);
v___x_868_ = l_Lean_mkApp4(v___x_866_, v_a_863_, v_a_865_, v_a_861_, v___x_867_);
v___x_869_ = l_Lean_Meta_Grind_closeGoal(v___x_868_, v_a_839_, v_a_840_, v_a_841_, v_a_842_, v_a_843_, v_a_844_, v_a_845_, v_a_846_, v_a_847_, v_a_848_);
return v___x_869_;
}
else
{
lean_object* v_a_870_; lean_object* v___x_872_; uint8_t v_isShared_873_; uint8_t v_isSharedCheck_877_; 
lean_dec(v_a_863_);
lean_dec(v_a_861_);
v_a_870_ = lean_ctor_get(v___x_864_, 0);
v_isSharedCheck_877_ = !lean_is_exclusive(v___x_864_);
if (v_isSharedCheck_877_ == 0)
{
v___x_872_ = v___x_864_;
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
else
{
lean_inc(v_a_870_);
lean_dec(v___x_864_);
v___x_872_ = lean_box(0);
v_isShared_873_ = v_isSharedCheck_877_;
goto v_resetjp_871_;
}
v_resetjp_871_:
{
lean_object* v___x_875_; 
if (v_isShared_873_ == 0)
{
v___x_875_ = v___x_872_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_876_; 
v_reuseFailAlloc_876_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_876_, 0, v_a_870_);
v___x_875_ = v_reuseFailAlloc_876_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
return v___x_875_;
}
}
}
}
else
{
lean_object* v_a_878_; lean_object* v___x_880_; uint8_t v_isShared_881_; uint8_t v_isSharedCheck_885_; 
lean_dec(v_a_861_);
v_a_878_ = lean_ctor_get(v___x_862_, 0);
v_isSharedCheck_885_ = !lean_is_exclusive(v___x_862_);
if (v_isSharedCheck_885_ == 0)
{
v___x_880_ = v___x_862_;
v_isShared_881_ = v_isSharedCheck_885_;
goto v_resetjp_879_;
}
else
{
lean_inc(v_a_878_);
lean_dec(v___x_862_);
v___x_880_ = lean_box(0);
v_isShared_881_ = v_isSharedCheck_885_;
goto v_resetjp_879_;
}
v_resetjp_879_:
{
lean_object* v___x_883_; 
if (v_isShared_881_ == 0)
{
v___x_883_ = v___x_880_;
goto v_reusejp_882_;
}
else
{
lean_object* v_reuseFailAlloc_884_; 
v_reuseFailAlloc_884_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_884_, 0, v_a_878_);
v___x_883_ = v_reuseFailAlloc_884_;
goto v_reusejp_882_;
}
v_reusejp_882_:
{
return v___x_883_;
}
}
}
}
else
{
lean_object* v_a_886_; lean_object* v___x_888_; uint8_t v_isShared_889_; uint8_t v_isSharedCheck_893_; 
v_a_886_ = lean_ctor_get(v___x_860_, 0);
v_isSharedCheck_893_ = !lean_is_exclusive(v___x_860_);
if (v_isSharedCheck_893_ == 0)
{
v___x_888_ = v___x_860_;
v_isShared_889_ = v_isSharedCheck_893_;
goto v_resetjp_887_;
}
else
{
lean_inc(v_a_886_);
lean_dec(v___x_860_);
v___x_888_ = lean_box(0);
v_isShared_889_ = v_isSharedCheck_893_;
goto v_resetjp_887_;
}
v_resetjp_887_:
{
lean_object* v___x_891_; 
if (v_isShared_889_ == 0)
{
v___x_891_ = v___x_888_;
goto v_reusejp_890_;
}
else
{
lean_object* v_reuseFailAlloc_892_; 
v_reuseFailAlloc_892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_892_, 0, v_a_886_);
v___x_891_ = v_reuseFailAlloc_892_;
goto v_reusejp_890_;
}
v_reusejp_890_:
{
return v___x_891_;
}
}
}
}
else
{
lean_object* v_a_894_; lean_object* v___x_896_; uint8_t v_isShared_897_; uint8_t v_isSharedCheck_901_; 
v_a_894_ = lean_ctor_get(v___x_858_, 0);
v_isSharedCheck_901_ = !lean_is_exclusive(v___x_858_);
if (v_isSharedCheck_901_ == 0)
{
v___x_896_ = v___x_858_;
v_isShared_897_ = v_isSharedCheck_901_;
goto v_resetjp_895_;
}
else
{
lean_inc(v_a_894_);
lean_dec(v___x_858_);
v___x_896_ = lean_box(0);
v_isShared_897_ = v_isSharedCheck_901_;
goto v_resetjp_895_;
}
v_resetjp_895_:
{
lean_object* v___x_899_; 
if (v_isShared_897_ == 0)
{
v___x_899_ = v___x_896_;
goto v_reusejp_898_;
}
else
{
lean_object* v_reuseFailAlloc_900_; 
v_reuseFailAlloc_900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_900_, 0, v_a_894_);
v___x_899_ = v_reuseFailAlloc_900_;
goto v_reusejp_898_;
}
v_reusejp_898_:
{
return v___x_899_;
}
}
}
}
else
{
lean_object* v___x_902_; lean_object* v___x_904_; 
v___x_902_ = lean_box(0);
if (v_isShared_856_ == 0)
{
lean_ctor_set(v___x_855_, 0, v___x_902_);
v___x_904_ = v___x_855_;
goto v_reusejp_903_;
}
else
{
lean_object* v_reuseFailAlloc_905_; 
v_reuseFailAlloc_905_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_905_, 0, v___x_902_);
v___x_904_ = v_reuseFailAlloc_905_;
goto v_reusejp_903_;
}
v_reusejp_903_:
{
return v___x_904_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___boxed(lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_, lean_object* v_a_917_){
_start:
{
lean_object* v_res_918_; 
v_res_918_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_, v_a_916_);
lean_dec(v_a_916_);
lean_dec_ref(v_a_915_);
lean_dec(v_a_914_);
lean_dec_ref(v_a_913_);
lean_dec(v_a_912_);
lean_dec_ref(v_a_911_);
lean_dec(v_a_910_);
lean_dec_ref(v_a_909_);
lean_dec(v_a_908_);
lean_dec(v_a_907_);
return v_res_918_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0(lean_object* v_mvarId_919_, lean_object* v___y_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_){
_start:
{
lean_object* v___x_931_; 
v___x_931_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___redArg(v_mvarId_919_, v___y_927_);
return v___x_931_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0___boxed(lean_object* v_mvarId_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_, lean_object* v___y_938_, lean_object* v___y_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_){
_start:
{
lean_object* v_res_944_; 
v_res_944_ = l_Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0(v_mvarId_932_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_, v___y_938_, v___y_939_, v___y_940_, v___y_941_, v___y_942_);
lean_dec(v___y_942_);
lean_dec_ref(v___y_941_);
lean_dec(v___y_940_);
lean_dec_ref(v___y_939_);
lean_dec(v___y_938_);
lean_dec_ref(v___y_937_);
lean_dec(v___y_936_);
lean_dec_ref(v___y_935_);
lean_dec(v___y_934_);
lean_dec(v___y_933_);
lean_dec(v_mvarId_932_);
return v_res_944_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0(lean_object* v_00_u03b2_945_, lean_object* v_x_946_, lean_object* v_x_947_){
_start:
{
uint8_t v___x_948_; 
v___x_948_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___redArg(v_x_946_, v_x_947_);
return v___x_948_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0___boxed(lean_object* v_00_u03b2_949_, lean_object* v_x_950_, lean_object* v_x_951_){
_start:
{
uint8_t v_res_952_; lean_object* v_r_953_; 
v_res_952_ = l_Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0(v_00_u03b2_949_, v_x_950_, v_x_951_);
lean_dec(v_x_951_);
lean_dec_ref(v_x_950_);
v_r_953_ = lean_box(v_res_952_);
return v_r_953_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_954_, lean_object* v_x_955_, size_t v_x_956_, lean_object* v_x_957_){
_start:
{
uint8_t v___x_958_; 
v___x_958_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___redArg(v_x_955_, v_x_956_, v_x_957_);
return v___x_958_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_959_, lean_object* v_x_960_, lean_object* v_x_961_, lean_object* v_x_962_){
_start:
{
size_t v_x_9964__boxed_963_; uint8_t v_res_964_; lean_object* v_r_965_; 
v_x_9964__boxed_963_ = lean_unbox_usize(v_x_961_);
lean_dec(v_x_961_);
v_res_964_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1(v_00_u03b2_959_, v_x_960_, v_x_9964__boxed_963_, v_x_962_);
lean_dec(v_x_962_);
lean_dec_ref(v_x_960_);
v_r_965_ = lean_box(v_res_964_);
return v_r_965_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_966_, lean_object* v_keys_967_, lean_object* v_vals_968_, lean_object* v_heq_969_, lean_object* v_i_970_, lean_object* v_k_971_){
_start:
{
uint8_t v___x_972_; 
v___x_972_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___redArg(v_keys_967_, v_i_970_, v_k_971_);
return v___x_972_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b2_973_, lean_object* v_keys_974_, lean_object* v_vals_975_, lean_object* v_heq_976_, lean_object* v_i_977_, lean_object* v_k_978_){
_start:
{
uint8_t v_res_979_; lean_object* v_r_980_; 
v_res_979_ = l_Lean_PersistentHashMap_containsAtAux___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00Lean_MVarId_isAssigned___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse_spec__0_spec__0_spec__1_spec__2(v_00_u03b2_973_, v_keys_974_, v_vals_975_, v_heq_976_, v_i_977_, v_k_978_);
lean_dec(v_k_978_);
lean_dec_ref(v_vals_975_);
lean_dec_ref(v_keys_974_);
v_r_980_ = lean_box(v_res_979_);
return v_r_980_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2(void){
_start:
{
lean_object* v___x_984_; lean_object* v___x_985_; lean_object* v___x_986_; 
v___x_984_ = lean_box(0);
v___x_985_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__1));
v___x_986_ = l_Lean_mkConst(v___x_985_, v___x_984_);
return v___x_986_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(lean_object* v_lhs_987_, lean_object* v_rhs_988_, lean_object* v_a_989_, lean_object* v_a_990_, lean_object* v_a_991_, lean_object* v_a_992_, lean_object* v_a_993_, lean_object* v_a_994_, lean_object* v_a_995_, lean_object* v_a_996_, lean_object* v_a_997_, lean_object* v_a_998_){
_start:
{
lean_object* v___x_1000_; 
lean_inc_ref(v_rhs_988_);
lean_inc_ref(v_lhs_987_);
v___x_1000_ = l_Lean_Meta_mkEq(v_lhs_987_, v_rhs_988_, v_a_995_, v_a_996_, v_a_997_, v_a_998_);
if (lean_obj_tag(v___x_1000_) == 0)
{
lean_object* v_a_1001_; lean_object* v___x_1002_; 
v_a_1001_ = lean_ctor_get(v___x_1000_, 0);
lean_inc(v_a_1001_);
lean_dec_ref_known(v___x_1000_, 1);
v___x_1002_ = lean_grind_mk_eq_proof(v_lhs_987_, v_rhs_988_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_, v_a_997_, v_a_998_);
if (lean_obj_tag(v___x_1002_) == 0)
{
lean_object* v_a_1003_; lean_object* v___x_1004_; 
v_a_1003_ = lean_ctor_get(v___x_1002_, 0);
lean_inc(v_a_1003_);
lean_dec_ref_known(v___x_1002_, 1);
lean_inc(v_a_1001_);
v___x_1004_ = l_Lean_Meta_mkDecide(v_a_1001_, v_a_995_, v_a_996_, v_a_997_, v_a_998_);
if (lean_obj_tag(v___x_1004_) == 0)
{
lean_object* v_a_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; 
v_a_1005_ = lean_ctor_get(v___x_1004_, 0);
lean_inc(v_a_1005_);
lean_dec_ref_known(v___x_1004_, 1);
v___x_1006_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___closed__2);
v___x_1007_ = l_Lean_Expr_appArg_x21(v_a_1005_);
lean_dec(v_a_1005_);
v___x_1008_ = l_Lean_eagerReflBoolFalse;
lean_inc(v_a_1001_);
v___x_1009_ = l_Lean_mkApp3(v___x_1006_, v_a_1001_, v___x_1007_, v___x_1008_);
v___x_1010_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_993_);
if (lean_obj_tag(v___x_1010_) == 0)
{
lean_object* v_a_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; 
v_a_1011_ = lean_ctor_get(v___x_1010_, 0);
lean_inc(v_a_1011_);
lean_dec_ref_known(v___x_1010_, 1);
v___x_1012_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse___closed__4);
v___x_1013_ = l_Lean_mkApp4(v___x_1012_, v_a_1001_, v_a_1011_, v___x_1009_, v_a_1003_);
v___x_1014_ = l_Lean_Meta_Grind_closeGoal(v___x_1013_, v_a_989_, v_a_990_, v_a_991_, v_a_992_, v_a_993_, v_a_994_, v_a_995_, v_a_996_, v_a_997_, v_a_998_);
return v___x_1014_;
}
else
{
lean_object* v_a_1015_; lean_object* v___x_1017_; uint8_t v_isShared_1018_; uint8_t v_isSharedCheck_1022_; 
lean_dec_ref(v___x_1009_);
lean_dec(v_a_1003_);
lean_dec(v_a_1001_);
v_a_1015_ = lean_ctor_get(v___x_1010_, 0);
v_isSharedCheck_1022_ = !lean_is_exclusive(v___x_1010_);
if (v_isSharedCheck_1022_ == 0)
{
v___x_1017_ = v___x_1010_;
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
else
{
lean_inc(v_a_1015_);
lean_dec(v___x_1010_);
v___x_1017_ = lean_box(0);
v_isShared_1018_ = v_isSharedCheck_1022_;
goto v_resetjp_1016_;
}
v_resetjp_1016_:
{
lean_object* v___x_1020_; 
if (v_isShared_1018_ == 0)
{
v___x_1020_ = v___x_1017_;
goto v_reusejp_1019_;
}
else
{
lean_object* v_reuseFailAlloc_1021_; 
v_reuseFailAlloc_1021_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1021_, 0, v_a_1015_);
v___x_1020_ = v_reuseFailAlloc_1021_;
goto v_reusejp_1019_;
}
v_reusejp_1019_:
{
return v___x_1020_;
}
}
}
}
else
{
lean_object* v_a_1023_; lean_object* v___x_1025_; uint8_t v_isShared_1026_; uint8_t v_isSharedCheck_1030_; 
lean_dec(v_a_1003_);
lean_dec(v_a_1001_);
v_a_1023_ = lean_ctor_get(v___x_1004_, 0);
v_isSharedCheck_1030_ = !lean_is_exclusive(v___x_1004_);
if (v_isSharedCheck_1030_ == 0)
{
v___x_1025_ = v___x_1004_;
v_isShared_1026_ = v_isSharedCheck_1030_;
goto v_resetjp_1024_;
}
else
{
lean_inc(v_a_1023_);
lean_dec(v___x_1004_);
v___x_1025_ = lean_box(0);
v_isShared_1026_ = v_isSharedCheck_1030_;
goto v_resetjp_1024_;
}
v_resetjp_1024_:
{
lean_object* v___x_1028_; 
if (v_isShared_1026_ == 0)
{
v___x_1028_ = v___x_1025_;
goto v_reusejp_1027_;
}
else
{
lean_object* v_reuseFailAlloc_1029_; 
v_reuseFailAlloc_1029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1029_, 0, v_a_1023_);
v___x_1028_ = v_reuseFailAlloc_1029_;
goto v_reusejp_1027_;
}
v_reusejp_1027_:
{
return v___x_1028_;
}
}
}
}
else
{
lean_object* v_a_1031_; lean_object* v___x_1033_; uint8_t v_isShared_1034_; uint8_t v_isSharedCheck_1038_; 
lean_dec(v_a_1001_);
v_a_1031_ = lean_ctor_get(v___x_1002_, 0);
v_isSharedCheck_1038_ = !lean_is_exclusive(v___x_1002_);
if (v_isSharedCheck_1038_ == 0)
{
v___x_1033_ = v___x_1002_;
v_isShared_1034_ = v_isSharedCheck_1038_;
goto v_resetjp_1032_;
}
else
{
lean_inc(v_a_1031_);
lean_dec(v___x_1002_);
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
lean_object* v_a_1039_; lean_object* v___x_1041_; uint8_t v_isShared_1042_; uint8_t v_isSharedCheck_1046_; 
lean_dec_ref(v_rhs_988_);
lean_dec_ref(v_lhs_987_);
v_a_1039_ = lean_ctor_get(v___x_1000_, 0);
v_isSharedCheck_1046_ = !lean_is_exclusive(v___x_1000_);
if (v_isSharedCheck_1046_ == 0)
{
v___x_1041_ = v___x_1000_;
v_isShared_1042_ = v_isSharedCheck_1046_;
goto v_resetjp_1040_;
}
else
{
lean_inc(v_a_1039_);
lean_dec(v___x_1000_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq___boxed(lean_object* v_lhs_1047_, lean_object* v_rhs_1048_, lean_object* v_a_1049_, lean_object* v_a_1050_, lean_object* v_a_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_, lean_object* v_a_1058_, lean_object* v_a_1059_){
_start:
{
lean_object* v_res_1060_; 
v_res_1060_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(v_lhs_1047_, v_rhs_1048_, v_a_1049_, v_a_1050_, v_a_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_, v_a_1057_, v_a_1058_);
lean_dec(v_a_1058_);
lean_dec_ref(v_a_1057_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
lean_dec(v_a_1052_);
lean_dec_ref(v_a_1051_);
lean_dec(v_a_1050_);
lean_dec(v_a_1049_);
return v_res_1060_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(lean_object* v___x_1061_, lean_object* v_as_x27_1062_, lean_object* v_b_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_){
_start:
{
if (lean_obj_tag(v_as_x27_1062_) == 0)
{
lean_object* v___x_1075_; 
lean_dec(v___x_1061_);
v___x_1075_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1075_, 0, v_b_1063_);
return v___x_1075_;
}
else
{
lean_object* v_head_1076_; lean_object* v_tail_1077_; lean_object* v___x_1078_; lean_object* v___x_1079_; lean_object* v___x_1080_; 
v_head_1076_ = lean_ctor_get(v_as_x27_1062_, 0);
v_tail_1077_ = lean_ctor_get(v_as_x27_1062_, 1);
v___x_1078_ = lean_box(0);
v___x_1079_ = lean_st_ref_get(v___y_1064_);
lean_inc(v_head_1076_);
v___x_1080_ = l_Lean_Meta_Grind_Goal_getENode(v___x_1079_, v_head_1076_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
lean_dec(v___x_1079_);
if (lean_obj_tag(v___x_1080_) == 0)
{
lean_object* v_a_1081_; lean_object* v_self_1082_; lean_object* v_next_1083_; lean_object* v_root_1084_; lean_object* v_congr_1085_; lean_object* v_target_x3f_1086_; lean_object* v_proof_x3f_1087_; uint8_t v_flipped_1088_; lean_object* v_size_1089_; uint8_t v_interpreted_1090_; uint8_t v_ctor_1091_; uint8_t v_hasLambdas_1092_; uint8_t v_heqProofs_1093_; lean_object* v_idx_1094_; lean_object* v_generation_1095_; lean_object* v_mt_1096_; lean_object* v_sTerms_1097_; uint8_t v_funCC_1098_; lean_object* v_ematchDiagSource_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1111_; 
v_a_1081_ = lean_ctor_get(v___x_1080_, 0);
lean_inc(v_a_1081_);
lean_dec_ref_known(v___x_1080_, 1);
v_self_1082_ = lean_ctor_get(v_a_1081_, 0);
v_next_1083_ = lean_ctor_get(v_a_1081_, 1);
v_root_1084_ = lean_ctor_get(v_a_1081_, 2);
v_congr_1085_ = lean_ctor_get(v_a_1081_, 3);
v_target_x3f_1086_ = lean_ctor_get(v_a_1081_, 4);
v_proof_x3f_1087_ = lean_ctor_get(v_a_1081_, 5);
v_flipped_1088_ = lean_ctor_get_uint8(v_a_1081_, sizeof(void*)*12);
v_size_1089_ = lean_ctor_get(v_a_1081_, 6);
v_interpreted_1090_ = lean_ctor_get_uint8(v_a_1081_, sizeof(void*)*12 + 1);
v_ctor_1091_ = lean_ctor_get_uint8(v_a_1081_, sizeof(void*)*12 + 2);
v_hasLambdas_1092_ = lean_ctor_get_uint8(v_a_1081_, sizeof(void*)*12 + 3);
v_heqProofs_1093_ = lean_ctor_get_uint8(v_a_1081_, sizeof(void*)*12 + 4);
v_idx_1094_ = lean_ctor_get(v_a_1081_, 7);
v_generation_1095_ = lean_ctor_get(v_a_1081_, 8);
v_mt_1096_ = lean_ctor_get(v_a_1081_, 9);
v_sTerms_1097_ = lean_ctor_get(v_a_1081_, 10);
v_funCC_1098_ = lean_ctor_get_uint8(v_a_1081_, sizeof(void*)*12 + 5);
v_ematchDiagSource_1099_ = lean_ctor_get(v_a_1081_, 11);
v_isSharedCheck_1111_ = !lean_is_exclusive(v_a_1081_);
if (v_isSharedCheck_1111_ == 0)
{
v___x_1101_ = v_a_1081_;
v_isShared_1102_ = v_isSharedCheck_1111_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_ematchDiagSource_1099_);
lean_inc(v_sTerms_1097_);
lean_inc(v_mt_1096_);
lean_inc(v_generation_1095_);
lean_inc(v_idx_1094_);
lean_inc(v_size_1089_);
lean_inc(v_proof_x3f_1087_);
lean_inc(v_target_x3f_1086_);
lean_inc(v_congr_1085_);
lean_inc(v_root_1084_);
lean_inc(v_next_1083_);
lean_inc(v_self_1082_);
lean_dec(v_a_1081_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1111_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
uint8_t v___x_1103_; 
v___x_1103_ = lean_nat_dec_lt(v_mt_1096_, v___x_1061_);
lean_dec(v_mt_1096_);
if (v___x_1103_ == 0)
{
lean_del_object(v___x_1101_);
lean_dec(v_ematchDiagSource_1099_);
lean_dec(v_sTerms_1097_);
lean_dec(v_generation_1095_);
lean_dec(v_idx_1094_);
lean_dec(v_size_1089_);
lean_dec(v_proof_x3f_1087_);
lean_dec(v_target_x3f_1086_);
lean_dec_ref(v_congr_1085_);
lean_dec_ref(v_root_1084_);
lean_dec_ref(v_next_1083_);
lean_dec_ref(v_self_1082_);
v_as_x27_1062_ = v_tail_1077_;
v_b_1063_ = v___x_1078_;
goto _start;
}
else
{
lean_object* v___x_1106_; 
lean_inc(v___x_1061_);
if (v_isShared_1102_ == 0)
{
lean_ctor_set(v___x_1101_, 9, v___x_1061_);
v___x_1106_ = v___x_1101_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1110_; 
v_reuseFailAlloc_1110_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_1110_, 0, v_self_1082_);
lean_ctor_set(v_reuseFailAlloc_1110_, 1, v_next_1083_);
lean_ctor_set(v_reuseFailAlloc_1110_, 2, v_root_1084_);
lean_ctor_set(v_reuseFailAlloc_1110_, 3, v_congr_1085_);
lean_ctor_set(v_reuseFailAlloc_1110_, 4, v_target_x3f_1086_);
lean_ctor_set(v_reuseFailAlloc_1110_, 5, v_proof_x3f_1087_);
lean_ctor_set(v_reuseFailAlloc_1110_, 6, v_size_1089_);
lean_ctor_set(v_reuseFailAlloc_1110_, 7, v_idx_1094_);
lean_ctor_set(v_reuseFailAlloc_1110_, 8, v_generation_1095_);
lean_ctor_set(v_reuseFailAlloc_1110_, 9, v___x_1061_);
lean_ctor_set(v_reuseFailAlloc_1110_, 10, v_sTerms_1097_);
lean_ctor_set(v_reuseFailAlloc_1110_, 11, v_ematchDiagSource_1099_);
lean_ctor_set_uint8(v_reuseFailAlloc_1110_, sizeof(void*)*12, v_flipped_1088_);
lean_ctor_set_uint8(v_reuseFailAlloc_1110_, sizeof(void*)*12 + 1, v_interpreted_1090_);
lean_ctor_set_uint8(v_reuseFailAlloc_1110_, sizeof(void*)*12 + 2, v_ctor_1091_);
lean_ctor_set_uint8(v_reuseFailAlloc_1110_, sizeof(void*)*12 + 3, v_hasLambdas_1092_);
lean_ctor_set_uint8(v_reuseFailAlloc_1110_, sizeof(void*)*12 + 4, v_heqProofs_1093_);
lean_ctor_set_uint8(v_reuseFailAlloc_1110_, sizeof(void*)*12 + 5, v_funCC_1098_);
v___x_1106_ = v_reuseFailAlloc_1110_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
lean_object* v___x_1107_; 
lean_inc(v_head_1076_);
v___x_1107_ = l_Lean_Meta_Grind_setENode___redArg(v_head_1076_, v___x_1106_, v___y_1064_);
if (lean_obj_tag(v___x_1107_) == 0)
{
lean_object* v___x_1108_; 
lean_dec_ref_known(v___x_1107_, 1);
v___x_1108_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v_head_1076_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_);
if (lean_obj_tag(v___x_1108_) == 0)
{
lean_dec_ref_known(v___x_1108_, 1);
v_as_x27_1062_ = v_tail_1077_;
v_b_1063_ = v___x_1078_;
goto _start;
}
else
{
lean_dec(v___x_1061_);
return v___x_1108_;
}
}
else
{
lean_dec(v___x_1061_);
return v___x_1107_;
}
}
}
}
}
else
{
lean_object* v_a_1112_; lean_object* v___x_1114_; uint8_t v_isShared_1115_; uint8_t v_isSharedCheck_1119_; 
lean_dec(v___x_1061_);
v_a_1112_ = lean_ctor_get(v___x_1080_, 0);
v_isSharedCheck_1119_ = !lean_is_exclusive(v___x_1080_);
if (v_isSharedCheck_1119_ == 0)
{
v___x_1114_ = v___x_1080_;
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
else
{
lean_inc(v_a_1112_);
lean_dec(v___x_1080_);
v___x_1114_ = lean_box(0);
v_isShared_1115_ = v_isSharedCheck_1119_;
goto v_resetjp_1113_;
}
v_resetjp_1113_:
{
lean_object* v___x_1117_; 
if (v_isShared_1115_ == 0)
{
v___x_1117_ = v___x_1114_;
goto v_reusejp_1116_;
}
else
{
lean_object* v_reuseFailAlloc_1118_; 
v_reuseFailAlloc_1118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1118_, 0, v_a_1112_);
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
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(lean_object* v_root_1120_, lean_object* v_a_1121_, lean_object* v_a_1122_, lean_object* v_a_1123_, lean_object* v_a_1124_, lean_object* v_a_1125_, lean_object* v_a_1126_, lean_object* v_a_1127_, lean_object* v_a_1128_, lean_object* v_a_1129_, lean_object* v_a_1130_){
_start:
{
lean_object* v___x_1132_; lean_object* v_toGoalState_1133_; lean_object* v_ematch_1134_; lean_object* v_gmt_1135_; lean_object* v___x_1136_; 
v___x_1132_ = lean_st_ref_get(v_a_1121_);
v_toGoalState_1133_ = lean_ctor_get(v___x_1132_, 0);
lean_inc_ref(v_toGoalState_1133_);
lean_dec(v___x_1132_);
v_ematch_1134_ = lean_ctor_get(v_toGoalState_1133_, 14);
lean_inc_ref(v_ematch_1134_);
lean_dec_ref(v_toGoalState_1133_);
v_gmt_1135_ = lean_ctor_get(v_ematch_1134_, 1);
lean_inc(v_gmt_1135_);
lean_dec_ref(v_ematch_1134_);
v___x_1136_ = l_Lean_Meta_Grind_getParents___redArg(v_root_1120_, v_a_1121_);
if (lean_obj_tag(v___x_1136_) == 0)
{
lean_object* v_a_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; 
v_a_1137_ = lean_ctor_get(v___x_1136_, 0);
lean_inc(v_a_1137_);
lean_dec_ref_known(v___x_1136_, 1);
v___x_1138_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1137_);
lean_dec(v_a_1137_);
v___x_1139_ = lean_box(0);
v___x_1140_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v_gmt_1135_, v___x_1138_, v___x_1139_, v_a_1121_, v_a_1122_, v_a_1123_, v_a_1124_, v_a_1125_, v_a_1126_, v_a_1127_, v_a_1128_, v_a_1129_, v_a_1130_);
lean_dec(v___x_1138_);
if (lean_obj_tag(v___x_1140_) == 0)
{
lean_object* v___x_1142_; uint8_t v_isShared_1143_; uint8_t v_isSharedCheck_1147_; 
v_isSharedCheck_1147_ = !lean_is_exclusive(v___x_1140_);
if (v_isSharedCheck_1147_ == 0)
{
lean_object* v_unused_1148_; 
v_unused_1148_ = lean_ctor_get(v___x_1140_, 0);
lean_dec(v_unused_1148_);
v___x_1142_ = v___x_1140_;
v_isShared_1143_ = v_isSharedCheck_1147_;
goto v_resetjp_1141_;
}
else
{
lean_dec(v___x_1140_);
v___x_1142_ = lean_box(0);
v_isShared_1143_ = v_isSharedCheck_1147_;
goto v_resetjp_1141_;
}
v_resetjp_1141_:
{
lean_object* v___x_1145_; 
if (v_isShared_1143_ == 0)
{
lean_ctor_set(v___x_1142_, 0, v___x_1139_);
v___x_1145_ = v___x_1142_;
goto v_reusejp_1144_;
}
else
{
lean_object* v_reuseFailAlloc_1146_; 
v_reuseFailAlloc_1146_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1146_, 0, v___x_1139_);
v___x_1145_ = v_reuseFailAlloc_1146_;
goto v_reusejp_1144_;
}
v_reusejp_1144_:
{
return v___x_1145_;
}
}
}
else
{
return v___x_1140_;
}
}
else
{
lean_object* v_a_1149_; lean_object* v___x_1151_; uint8_t v_isShared_1152_; uint8_t v_isSharedCheck_1156_; 
lean_dec(v_gmt_1135_);
v_a_1149_ = lean_ctor_get(v___x_1136_, 0);
v_isSharedCheck_1156_ = !lean_is_exclusive(v___x_1136_);
if (v_isSharedCheck_1156_ == 0)
{
v___x_1151_ = v___x_1136_;
v_isShared_1152_ = v_isSharedCheck_1156_;
goto v_resetjp_1150_;
}
else
{
lean_inc(v_a_1149_);
lean_dec(v___x_1136_);
v___x_1151_ = lean_box(0);
v_isShared_1152_ = v_isSharedCheck_1156_;
goto v_resetjp_1150_;
}
v_resetjp_1150_:
{
lean_object* v___x_1154_; 
if (v_isShared_1152_ == 0)
{
v___x_1154_ = v___x_1151_;
goto v_reusejp_1153_;
}
else
{
lean_object* v_reuseFailAlloc_1155_; 
v_reuseFailAlloc_1155_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1155_, 0, v_a_1149_);
v___x_1154_ = v_reuseFailAlloc_1155_;
goto v_reusejp_1153_;
}
v_reusejp_1153_:
{
return v___x_1154_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT___boxed(lean_object* v_root_1157_, lean_object* v_a_1158_, lean_object* v_a_1159_, lean_object* v_a_1160_, lean_object* v_a_1161_, lean_object* v_a_1162_, lean_object* v_a_1163_, lean_object* v_a_1164_, lean_object* v_a_1165_, lean_object* v_a_1166_, lean_object* v_a_1167_, lean_object* v_a_1168_){
_start:
{
lean_object* v_res_1169_; 
v_res_1169_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v_root_1157_, v_a_1158_, v_a_1159_, v_a_1160_, v_a_1161_, v_a_1162_, v_a_1163_, v_a_1164_, v_a_1165_, v_a_1166_, v_a_1167_);
lean_dec(v_a_1167_);
lean_dec_ref(v_a_1166_);
lean_dec(v_a_1165_);
lean_dec_ref(v_a_1164_);
lean_dec(v_a_1163_);
lean_dec_ref(v_a_1162_);
lean_dec(v_a_1161_);
lean_dec_ref(v_a_1160_);
lean_dec(v_a_1159_);
lean_dec(v_a_1158_);
lean_dec_ref(v_root_1157_);
return v_res_1169_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg___boxed(lean_object* v___x_1170_, lean_object* v_as_x27_1171_, lean_object* v_b_1172_, lean_object* v___y_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_){
_start:
{
lean_object* v_res_1184_; 
v_res_1184_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v___x_1170_, v_as_x27_1171_, v_b_1172_, v___y_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_);
lean_dec(v___y_1182_);
lean_dec_ref(v___y_1181_);
lean_dec(v___y_1180_);
lean_dec_ref(v___y_1179_);
lean_dec(v___y_1178_);
lean_dec_ref(v___y_1177_);
lean_dec(v___y_1176_);
lean_dec_ref(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec(v___y_1173_);
lean_dec(v_as_x27_1171_);
return v_res_1184_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0(lean_object* v___x_1185_, lean_object* v_as_1186_, lean_object* v_as_x27_1187_, lean_object* v_b_1188_, lean_object* v_a_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_, lean_object* v___y_1192_, lean_object* v___y_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___redArg(v___x_1185_, v_as_x27_1187_, v_b_1188_, v___y_1190_, v___y_1191_, v___y_1192_, v___y_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
return v___x_1201_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0___boxed(lean_object* v___x_1202_, lean_object* v_as_1203_, lean_object* v_as_x27_1204_, lean_object* v_b_1205_, lean_object* v_a_1206_, lean_object* v___y_1207_, lean_object* v___y_1208_, lean_object* v___y_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_){
_start:
{
lean_object* v_res_1218_; 
v_res_1218_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT_spec__0(v___x_1202_, v_as_1203_, v_as_x27_1204_, v_b_1205_, v_a_1206_, v___y_1207_, v___y_1208_, v___y_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_);
lean_dec(v___y_1216_);
lean_dec_ref(v___y_1215_);
lean_dec(v___y_1214_);
lean_dec_ref(v___y_1213_);
lean_dec(v___y_1212_);
lean_dec_ref(v___y_1211_);
lean_dec(v___y_1210_);
lean_dec_ref(v___y_1209_);
lean_dec(v___y_1208_);
lean_dec(v___y_1207_);
lean_dec(v_as_x27_1204_);
lean_dec(v_as_1203_);
return v_res_1218_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(lean_object* v_a_1219_, lean_object* v_a_1220_){
_start:
{
if (lean_obj_tag(v_a_1219_) == 0)
{
lean_object* v___x_1221_; 
v___x_1221_ = l_List_reverse___redArg(v_a_1220_);
return v___x_1221_;
}
else
{
lean_object* v_head_1222_; lean_object* v_tail_1223_; lean_object* v___x_1225_; uint8_t v_isShared_1226_; uint8_t v_isSharedCheck_1232_; 
v_head_1222_ = lean_ctor_get(v_a_1219_, 0);
v_tail_1223_ = lean_ctor_get(v_a_1219_, 1);
v_isSharedCheck_1232_ = !lean_is_exclusive(v_a_1219_);
if (v_isSharedCheck_1232_ == 0)
{
v___x_1225_ = v_a_1219_;
v_isShared_1226_ = v_isSharedCheck_1232_;
goto v_resetjp_1224_;
}
else
{
lean_inc(v_tail_1223_);
lean_inc(v_head_1222_);
lean_dec(v_a_1219_);
v___x_1225_ = lean_box(0);
v_isShared_1226_ = v_isSharedCheck_1232_;
goto v_resetjp_1224_;
}
v_resetjp_1224_:
{
lean_object* v___x_1227_; lean_object* v___x_1229_; 
v___x_1227_ = l_Lean_MessageData_ofExpr(v_head_1222_);
if (v_isShared_1226_ == 0)
{
lean_ctor_set(v___x_1225_, 1, v_a_1220_);
lean_ctor_set(v___x_1225_, 0, v___x_1227_);
v___x_1229_ = v___x_1225_;
goto v_reusejp_1228_;
}
else
{
lean_object* v_reuseFailAlloc_1231_; 
v_reuseFailAlloc_1231_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1231_, 0, v___x_1227_);
lean_ctor_set(v_reuseFailAlloc_1231_, 1, v_a_1220_);
v___x_1229_ = v_reuseFailAlloc_1231_;
goto v_reusejp_1228_;
}
v_reusejp_1228_:
{
v_a_1219_ = v_tail_1223_;
v_a_1220_ = v___x_1229_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(lean_object* v_snd_1233_, lean_object* v_a_1234_, lean_object* v_fst_1235_, lean_object* v_a_1236_, lean_object* v_lams_1237_, lean_object* v_____r_1238_, lean_object* v___y_1239_, lean_object* v___y_1240_, lean_object* v___y_1241_, lean_object* v___y_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
lean_object* v___x_1287_; 
v___x_1287_ = l_Lean_Meta_Grind_isEqv___redArg(v_snd_1233_, v_a_1236_, v___y_1239_);
if (lean_obj_tag(v___x_1287_) == 0)
{
lean_object* v_a_1288_; uint8_t v___x_1289_; 
v_a_1288_ = lean_ctor_get(v___x_1287_, 0);
lean_inc(v_a_1288_);
lean_dec_ref_known(v___x_1287_, 1);
v___x_1289_ = lean_unbox(v_a_1288_);
lean_dec(v_a_1288_);
if (v___x_1289_ == 0)
{
goto v___jp_1250_;
}
else
{
lean_object* v___x_1290_; lean_object* v___x_1291_; 
lean_inc(v_fst_1235_);
v___x_1290_ = l_Array_reverse___redArg(v_fst_1235_);
lean_inc(v_snd_1233_);
v___x_1291_ = l_Lean_Meta_Grind_propagateBetaEqs(v_lams_1237_, v_snd_1233_, v___x_1290_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_);
if (lean_obj_tag(v___x_1291_) == 0)
{
lean_dec_ref_known(v___x_1291_, 1);
goto v___jp_1250_;
}
else
{
lean_object* v_a_1292_; lean_object* v___x_1294_; uint8_t v_isShared_1295_; uint8_t v_isSharedCheck_1299_; 
lean_dec(v_fst_1235_);
lean_dec(v_snd_1233_);
v_a_1292_ = lean_ctor_get(v___x_1291_, 0);
v_isSharedCheck_1299_ = !lean_is_exclusive(v___x_1291_);
if (v_isSharedCheck_1299_ == 0)
{
v___x_1294_ = v___x_1291_;
v_isShared_1295_ = v_isSharedCheck_1299_;
goto v_resetjp_1293_;
}
else
{
lean_inc(v_a_1292_);
lean_dec(v___x_1291_);
v___x_1294_ = lean_box(0);
v_isShared_1295_ = v_isSharedCheck_1299_;
goto v_resetjp_1293_;
}
v_resetjp_1293_:
{
lean_object* v___x_1297_; 
if (v_isShared_1295_ == 0)
{
v___x_1297_ = v___x_1294_;
goto v_reusejp_1296_;
}
else
{
lean_object* v_reuseFailAlloc_1298_; 
v_reuseFailAlloc_1298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1298_, 0, v_a_1292_);
v___x_1297_ = v_reuseFailAlloc_1298_;
goto v_reusejp_1296_;
}
v_reusejp_1296_:
{
return v___x_1297_;
}
}
}
}
}
else
{
lean_object* v_a_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1307_; 
lean_dec(v_fst_1235_);
lean_dec(v_snd_1233_);
v_a_1300_ = lean_ctor_get(v___x_1287_, 0);
v_isSharedCheck_1307_ = !lean_is_exclusive(v___x_1287_);
if (v_isSharedCheck_1307_ == 0)
{
v___x_1302_ = v___x_1287_;
v_isShared_1303_ = v_isSharedCheck_1307_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_a_1300_);
lean_dec(v___x_1287_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1307_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1305_; 
if (v_isShared_1303_ == 0)
{
v___x_1305_ = v___x_1302_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v_a_1300_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
v___jp_1250_:
{
if (lean_obj_tag(v_snd_1233_) == 5)
{
lean_object* v_fn_1251_; lean_object* v_arg_1252_; lean_object* v___x_1253_; 
v_fn_1251_ = lean_ctor_get(v_snd_1233_, 0);
lean_inc_ref(v_fn_1251_);
v_arg_1252_ = lean_ctor_get(v_snd_1233_, 1);
lean_inc_ref(v_arg_1252_);
v___x_1253_ = l_Lean_Meta_Grind_getGeneration___redArg(v_a_1234_, v___y_1239_);
if (lean_obj_tag(v___x_1253_) == 0)
{
lean_object* v_a_1254_; lean_object* v___x_1255_; lean_object* v___x_1256_; 
v_a_1254_ = lean_ctor_get(v___x_1253_, 0);
lean_inc(v_a_1254_);
lean_dec_ref_known(v___x_1253_, 1);
v___x_1255_ = lean_box(0);
v___x_1256_ = lean_grind_internalize(v_snd_1233_, v_a_1254_, v___x_1255_, v___y_1239_, v___y_1240_, v___y_1241_, v___y_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_);
if (lean_obj_tag(v___x_1256_) == 0)
{
lean_object* v___x_1258_; uint8_t v_isShared_1259_; uint8_t v_isSharedCheck_1266_; 
v_isSharedCheck_1266_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1266_ == 0)
{
lean_object* v_unused_1267_; 
v_unused_1267_ = lean_ctor_get(v___x_1256_, 0);
lean_dec(v_unused_1267_);
v___x_1258_ = v___x_1256_;
v_isShared_1259_ = v_isSharedCheck_1266_;
goto v_resetjp_1257_;
}
else
{
lean_dec(v___x_1256_);
v___x_1258_ = lean_box(0);
v_isShared_1259_ = v_isSharedCheck_1266_;
goto v_resetjp_1257_;
}
v_resetjp_1257_:
{
lean_object* v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; lean_object* v___x_1264_; 
v___x_1260_ = lean_array_push(v_fst_1235_, v_arg_1252_);
v___x_1261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1261_, 0, v___x_1260_);
lean_ctor_set(v___x_1261_, 1, v_fn_1251_);
v___x_1262_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1262_, 0, v___x_1261_);
if (v_isShared_1259_ == 0)
{
lean_ctor_set(v___x_1258_, 0, v___x_1262_);
v___x_1264_ = v___x_1258_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1265_; 
v_reuseFailAlloc_1265_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1265_, 0, v___x_1262_);
v___x_1264_ = v_reuseFailAlloc_1265_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
return v___x_1264_;
}
}
}
else
{
lean_object* v_a_1268_; lean_object* v___x_1270_; uint8_t v_isShared_1271_; uint8_t v_isSharedCheck_1275_; 
lean_dec_ref(v_arg_1252_);
lean_dec_ref(v_fn_1251_);
lean_dec(v_fst_1235_);
v_a_1268_ = lean_ctor_get(v___x_1256_, 0);
v_isSharedCheck_1275_ = !lean_is_exclusive(v___x_1256_);
if (v_isSharedCheck_1275_ == 0)
{
v___x_1270_ = v___x_1256_;
v_isShared_1271_ = v_isSharedCheck_1275_;
goto v_resetjp_1269_;
}
else
{
lean_inc(v_a_1268_);
lean_dec(v___x_1256_);
v___x_1270_ = lean_box(0);
v_isShared_1271_ = v_isSharedCheck_1275_;
goto v_resetjp_1269_;
}
v_resetjp_1269_:
{
lean_object* v___x_1273_; 
if (v_isShared_1271_ == 0)
{
v___x_1273_ = v___x_1270_;
goto v_reusejp_1272_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v_a_1268_);
v___x_1273_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1272_;
}
v_reusejp_1272_:
{
return v___x_1273_;
}
}
}
}
else
{
lean_object* v_a_1276_; lean_object* v___x_1278_; uint8_t v_isShared_1279_; uint8_t v_isSharedCheck_1283_; 
lean_dec_ref(v_arg_1252_);
lean_dec_ref(v_fn_1251_);
lean_dec_ref_known(v_snd_1233_, 2);
lean_dec(v_fst_1235_);
v_a_1276_ = lean_ctor_get(v___x_1253_, 0);
v_isSharedCheck_1283_ = !lean_is_exclusive(v___x_1253_);
if (v_isSharedCheck_1283_ == 0)
{
v___x_1278_ = v___x_1253_;
v_isShared_1279_ = v_isSharedCheck_1283_;
goto v_resetjp_1277_;
}
else
{
lean_inc(v_a_1276_);
lean_dec(v___x_1253_);
v___x_1278_ = lean_box(0);
v_isShared_1279_ = v_isSharedCheck_1283_;
goto v_resetjp_1277_;
}
v_resetjp_1277_:
{
lean_object* v___x_1281_; 
if (v_isShared_1279_ == 0)
{
v___x_1281_ = v___x_1278_;
goto v_reusejp_1280_;
}
else
{
lean_object* v_reuseFailAlloc_1282_; 
v_reuseFailAlloc_1282_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1282_, 0, v_a_1276_);
v___x_1281_ = v_reuseFailAlloc_1282_;
goto v_reusejp_1280_;
}
v_reusejp_1280_:
{
return v___x_1281_;
}
}
}
}
else
{
lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; 
v___x_1284_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1284_, 0, v_fst_1235_);
lean_ctor_set(v___x_1284_, 1, v_snd_1233_);
v___x_1285_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1285_, 0, v___x_1284_);
v___x_1286_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1286_, 0, v___x_1285_);
return v___x_1286_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0___boxed(lean_object** _args){
lean_object* v_snd_1308_ = _args[0];
lean_object* v_a_1309_ = _args[1];
lean_object* v_fst_1310_ = _args[2];
lean_object* v_a_1311_ = _args[3];
lean_object* v_lams_1312_ = _args[4];
lean_object* v_____r_1313_ = _args[5];
lean_object* v___y_1314_ = _args[6];
lean_object* v___y_1315_ = _args[7];
lean_object* v___y_1316_ = _args[8];
lean_object* v___y_1317_ = _args[9];
lean_object* v___y_1318_ = _args[10];
lean_object* v___y_1319_ = _args[11];
lean_object* v___y_1320_ = _args[12];
lean_object* v___y_1321_ = _args[13];
lean_object* v___y_1322_ = _args[14];
lean_object* v___y_1323_ = _args[15];
lean_object* v___y_1324_ = _args[16];
_start:
{
lean_object* v_res_1325_; 
v_res_1325_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1308_, v_a_1309_, v_fst_1310_, v_a_1311_, v_lams_1312_, v_____r_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v___y_1317_);
lean_dec_ref(v___y_1316_);
lean_dec(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec_ref(v_lams_1312_);
lean_dec_ref(v_a_1311_);
lean_dec_ref(v_a_1309_);
return v_res_1325_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1331_; lean_object* v___x_1332_; lean_object* v___x_1333_; 
v___x_1331_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1332_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_1333_ = l_Lean_Name_append(v___x_1332_, v___x_1331_);
return v___x_1333_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1335_; lean_object* v___x_1336_; 
v___x_1335_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__3));
v___x_1336_ = l_Lean_stringToMessageData(v___x_1335_);
return v___x_1336_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(lean_object* v_a_1337_, lean_object* v_a_1338_, lean_object* v_lams_1339_, lean_object* v_a_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_){
_start:
{
lean_object* v___y_1353_; lean_object* v_toCold_1373_; lean_object* v_options_1374_; lean_object* v_fst_1375_; lean_object* v_snd_1376_; lean_object* v___x_1378_; uint8_t v_isShared_1379_; uint8_t v_isSharedCheck_1413_; 
v_toCold_1373_ = lean_ctor_get(v___y_1349_, 0);
v_options_1374_ = lean_ctor_get(v_toCold_1373_, 2);
v_fst_1375_ = lean_ctor_get(v_a_1340_, 0);
v_snd_1376_ = lean_ctor_get(v_a_1340_, 1);
v_isSharedCheck_1413_ = !lean_is_exclusive(v_a_1340_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1378_ = v_a_1340_;
v_isShared_1379_ = v_isSharedCheck_1413_;
goto v_resetjp_1377_;
}
else
{
lean_inc(v_snd_1376_);
lean_inc(v_fst_1375_);
lean_dec(v_a_1340_);
v___x_1378_ = lean_box(0);
v_isShared_1379_ = v_isSharedCheck_1413_;
goto v_resetjp_1377_;
}
v___jp_1352_:
{
if (lean_obj_tag(v___y_1353_) == 0)
{
lean_object* v_a_1354_; lean_object* v___x_1356_; uint8_t v_isShared_1357_; uint8_t v_isSharedCheck_1364_; 
v_a_1354_ = lean_ctor_get(v___y_1353_, 0);
v_isSharedCheck_1364_ = !lean_is_exclusive(v___y_1353_);
if (v_isSharedCheck_1364_ == 0)
{
v___x_1356_ = v___y_1353_;
v_isShared_1357_ = v_isSharedCheck_1364_;
goto v_resetjp_1355_;
}
else
{
lean_inc(v_a_1354_);
lean_dec(v___y_1353_);
v___x_1356_ = lean_box(0);
v_isShared_1357_ = v_isSharedCheck_1364_;
goto v_resetjp_1355_;
}
v_resetjp_1355_:
{
if (lean_obj_tag(v_a_1354_) == 0)
{
lean_object* v_a_1358_; lean_object* v___x_1360_; 
v_a_1358_ = lean_ctor_get(v_a_1354_, 0);
lean_inc(v_a_1358_);
lean_dec_ref_known(v_a_1354_, 1);
if (v_isShared_1357_ == 0)
{
lean_ctor_set(v___x_1356_, 0, v_a_1358_);
v___x_1360_ = v___x_1356_;
goto v_reusejp_1359_;
}
else
{
lean_object* v_reuseFailAlloc_1361_; 
v_reuseFailAlloc_1361_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1361_, 0, v_a_1358_);
v___x_1360_ = v_reuseFailAlloc_1361_;
goto v_reusejp_1359_;
}
v_reusejp_1359_:
{
return v___x_1360_;
}
}
else
{
lean_object* v_a_1362_; 
lean_del_object(v___x_1356_);
v_a_1362_ = lean_ctor_get(v_a_1354_, 0);
lean_inc(v_a_1362_);
lean_dec_ref_known(v_a_1354_, 1);
v_a_1340_ = v_a_1362_;
goto _start;
}
}
}
else
{
lean_object* v_a_1365_; lean_object* v___x_1367_; uint8_t v_isShared_1368_; uint8_t v_isSharedCheck_1372_; 
v_a_1365_ = lean_ctor_get(v___y_1353_, 0);
v_isSharedCheck_1372_ = !lean_is_exclusive(v___y_1353_);
if (v_isSharedCheck_1372_ == 0)
{
v___x_1367_ = v___y_1353_;
v_isShared_1368_ = v_isSharedCheck_1372_;
goto v_resetjp_1366_;
}
else
{
lean_inc(v_a_1365_);
lean_dec(v___y_1353_);
v___x_1367_ = lean_box(0);
v_isShared_1368_ = v_isSharedCheck_1372_;
goto v_resetjp_1366_;
}
v_resetjp_1366_:
{
lean_object* v___x_1370_; 
if (v_isShared_1368_ == 0)
{
v___x_1370_ = v___x_1367_;
goto v_reusejp_1369_;
}
else
{
lean_object* v_reuseFailAlloc_1371_; 
v_reuseFailAlloc_1371_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1371_, 0, v_a_1365_);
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
v_resetjp_1377_:
{
lean_object* v_inheritedTraceOptions_1380_; uint8_t v_hasTrace_1381_; 
v_inheritedTraceOptions_1380_ = lean_ctor_get(v_toCold_1373_, 11);
v_hasTrace_1381_ = lean_ctor_get_uint8(v_options_1374_, sizeof(void*)*1);
if (v_hasTrace_1381_ == 0)
{
lean_del_object(v___x_1378_);
goto v___jp_1382_;
}
else
{
lean_object* v___x_1385_; lean_object* v___x_1386_; uint8_t v___x_1387_; 
v___x_1385_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1386_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1387_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1380_, v_options_1374_, v___x_1386_);
if (v___x_1387_ == 0)
{
lean_del_object(v___x_1378_);
goto v___jp_1382_;
}
else
{
lean_object* v___x_1388_; 
v___x_1388_ = l_Lean_Meta_Grind_updateLastTag(v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_);
if (lean_obj_tag(v___x_1388_) == 0)
{
lean_object* v___x_1389_; lean_object* v___x_1390_; lean_object* v___x_1392_; 
lean_dec_ref_known(v___x_1388_, 1);
v___x_1389_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__4);
lean_inc(v_snd_1376_);
v___x_1390_ = l_Lean_MessageData_ofExpr(v_snd_1376_);
if (v_isShared_1379_ == 0)
{
lean_ctor_set_tag(v___x_1378_, 7);
lean_ctor_set(v___x_1378_, 1, v___x_1390_);
lean_ctor_set(v___x_1378_, 0, v___x_1389_);
v___x_1392_ = v___x_1378_;
goto v_reusejp_1391_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v___x_1389_);
lean_ctor_set(v_reuseFailAlloc_1404_, 1, v___x_1390_);
v___x_1392_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1391_;
}
v_reusejp_1391_:
{
lean_object* v___x_1393_; 
v___x_1393_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1385_, v___x_1392_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_);
if (lean_obj_tag(v___x_1393_) == 0)
{
lean_object* v_a_1394_; lean_object* v___x_1395_; 
v_a_1394_ = lean_ctor_get(v___x_1393_, 0);
lean_inc(v_a_1394_);
lean_dec_ref_known(v___x_1393_, 1);
v___x_1395_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1376_, v_a_1337_, v_fst_1375_, v_a_1338_, v_lams_1339_, v_a_1394_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_);
v___y_1353_ = v___x_1395_;
goto v___jp_1352_;
}
else
{
lean_object* v_a_1396_; lean_object* v___x_1398_; uint8_t v_isShared_1399_; uint8_t v_isSharedCheck_1403_; 
lean_dec(v_snd_1376_);
lean_dec(v_fst_1375_);
v_a_1396_ = lean_ctor_get(v___x_1393_, 0);
v_isSharedCheck_1403_ = !lean_is_exclusive(v___x_1393_);
if (v_isSharedCheck_1403_ == 0)
{
v___x_1398_ = v___x_1393_;
v_isShared_1399_ = v_isSharedCheck_1403_;
goto v_resetjp_1397_;
}
else
{
lean_inc(v_a_1396_);
lean_dec(v___x_1393_);
v___x_1398_ = lean_box(0);
v_isShared_1399_ = v_isSharedCheck_1403_;
goto v_resetjp_1397_;
}
v_resetjp_1397_:
{
lean_object* v___x_1401_; 
if (v_isShared_1399_ == 0)
{
v___x_1401_ = v___x_1398_;
goto v_reusejp_1400_;
}
else
{
lean_object* v_reuseFailAlloc_1402_; 
v_reuseFailAlloc_1402_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1402_, 0, v_a_1396_);
v___x_1401_ = v_reuseFailAlloc_1402_;
goto v_reusejp_1400_;
}
v_reusejp_1400_:
{
return v___x_1401_;
}
}
}
}
}
else
{
lean_object* v_a_1405_; lean_object* v___x_1407_; uint8_t v_isShared_1408_; uint8_t v_isSharedCheck_1412_; 
lean_del_object(v___x_1378_);
lean_dec(v_snd_1376_);
lean_dec(v_fst_1375_);
v_a_1405_ = lean_ctor_get(v___x_1388_, 0);
v_isSharedCheck_1412_ = !lean_is_exclusive(v___x_1388_);
if (v_isSharedCheck_1412_ == 0)
{
v___x_1407_ = v___x_1388_;
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
else
{
lean_inc(v_a_1405_);
lean_dec(v___x_1388_);
v___x_1407_ = lean_box(0);
v_isShared_1408_ = v_isSharedCheck_1412_;
goto v_resetjp_1406_;
}
v_resetjp_1406_:
{
lean_object* v___x_1410_; 
if (v_isShared_1408_ == 0)
{
v___x_1410_ = v___x_1407_;
goto v_reusejp_1409_;
}
else
{
lean_object* v_reuseFailAlloc_1411_; 
v_reuseFailAlloc_1411_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1411_, 0, v_a_1405_);
v___x_1410_ = v_reuseFailAlloc_1411_;
goto v_reusejp_1409_;
}
v_reusejp_1409_:
{
return v___x_1410_;
}
}
}
}
}
v___jp_1382_:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1383_ = lean_box(0);
v___x_1384_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___lam__0(v_snd_1376_, v_a_1337_, v_fst_1375_, v_a_1338_, v_lams_1339_, v___x_1383_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_);
v___y_1353_ = v___x_1384_;
goto v___jp_1352_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___boxed(lean_object* v_a_1414_, lean_object* v_a_1415_, lean_object* v_lams_1416_, lean_object* v_a_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_, lean_object* v___y_1426_, lean_object* v___y_1427_, lean_object* v___y_1428_){
_start:
{
lean_object* v_res_1429_; 
v_res_1429_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_a_1414_, v_a_1415_, v_lams_1416_, v_a_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_);
lean_dec(v___y_1427_);
lean_dec_ref(v___y_1426_);
lean_dec(v___y_1425_);
lean_dec_ref(v___y_1424_);
lean_dec(v___y_1423_);
lean_dec_ref(v___y_1422_);
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v_lams_1416_);
lean_dec_ref(v_a_1415_);
lean_dec_ref(v_a_1414_);
return v_res_1429_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2(void){
_start:
{
lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1433_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__1));
v___x_1434_ = l_Lean_stringToMessageData(v___x_1433_);
return v___x_1434_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(lean_object* v_a_1435_, lean_object* v_lams_1436_, lean_object* v_as_x27_1437_, lean_object* v_b_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_, lean_object* v___y_1443_, lean_object* v___y_1444_, lean_object* v___y_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_){
_start:
{
if (lean_obj_tag(v_as_x27_1437_) == 0)
{
lean_object* v___x_1450_; 
v___x_1450_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1450_, 0, v_b_1438_);
return v___x_1450_;
}
else
{
lean_object* v_toCold_1451_; lean_object* v_options_1452_; lean_object* v_head_1453_; lean_object* v_tail_1454_; lean_object* v_inheritedTraceOptions_1455_; uint8_t v_hasTrace_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; lean_object* v___y_1460_; lean_object* v___y_1461_; lean_object* v___y_1462_; lean_object* v___y_1463_; lean_object* v___y_1464_; lean_object* v___y_1465_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; lean_object* v___y_1469_; 
v_toCold_1451_ = lean_ctor_get(v___y_1447_, 0);
v_options_1452_ = lean_ctor_get(v_toCold_1451_, 2);
v_head_1453_ = lean_ctor_get(v_as_x27_1437_, 0);
v_tail_1454_ = lean_ctor_get(v_as_x27_1437_, 1);
v_inheritedTraceOptions_1455_ = lean_ctor_get(v_toCold_1451_, 11);
v_hasTrace_1456_ = lean_ctor_get_uint8(v_options_1452_, sizeof(void*)*1);
v___x_1457_ = lean_box(0);
v___x_1458_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
if (v_hasTrace_1456_ == 0)
{
v___y_1460_ = v___y_1439_;
v___y_1461_ = v___y_1440_;
v___y_1462_ = v___y_1441_;
v___y_1463_ = v___y_1442_;
v___y_1464_ = v___y_1443_;
v___y_1465_ = v___y_1444_;
v___y_1466_ = v___y_1445_;
v___y_1467_ = v___y_1446_;
v___y_1468_ = v___y_1447_;
v___y_1469_ = v___y_1448_;
goto v___jp_1459_;
}
else
{
lean_object* v___x_1481_; lean_object* v___x_1482_; uint8_t v___x_1483_; 
v___x_1481_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1482_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1483_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1455_, v_options_1452_, v___x_1482_);
if (v___x_1483_ == 0)
{
v___y_1460_ = v___y_1439_;
v___y_1461_ = v___y_1440_;
v___y_1462_ = v___y_1441_;
v___y_1463_ = v___y_1442_;
v___y_1464_ = v___y_1443_;
v___y_1465_ = v___y_1444_;
v___y_1466_ = v___y_1445_;
v___y_1467_ = v___y_1446_;
v___y_1468_ = v___y_1447_;
v___y_1469_ = v___y_1448_;
goto v___jp_1459_;
}
else
{
lean_object* v___x_1484_; 
v___x_1484_ = l_Lean_Meta_Grind_updateLastTag(v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_, v___y_1443_, v___y_1444_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
if (lean_obj_tag(v___x_1484_) == 0)
{
lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; lean_object* v___x_1488_; 
lean_dec_ref_known(v___x_1484_, 1);
v___x_1485_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2);
lean_inc(v_head_1453_);
v___x_1486_ = l_Lean_MessageData_ofExpr(v_head_1453_);
v___x_1487_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1487_, 0, v___x_1485_);
lean_ctor_set(v___x_1487_, 1, v___x_1486_);
v___x_1488_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1481_, v___x_1487_, v___y_1445_, v___y_1446_, v___y_1447_, v___y_1448_);
if (lean_obj_tag(v___x_1488_) == 0)
{
lean_dec_ref_known(v___x_1488_, 1);
v___y_1460_ = v___y_1439_;
v___y_1461_ = v___y_1440_;
v___y_1462_ = v___y_1441_;
v___y_1463_ = v___y_1442_;
v___y_1464_ = v___y_1443_;
v___y_1465_ = v___y_1444_;
v___y_1466_ = v___y_1445_;
v___y_1467_ = v___y_1446_;
v___y_1468_ = v___y_1447_;
v___y_1469_ = v___y_1448_;
goto v___jp_1459_;
}
else
{
return v___x_1488_;
}
}
else
{
return v___x_1484_;
}
}
}
v___jp_1459_:
{
lean_object* v___x_1470_; lean_object* v___x_1471_; 
lean_inc(v_head_1453_);
v___x_1470_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1470_, 0, v___x_1458_);
lean_ctor_set(v___x_1470_, 1, v_head_1453_);
v___x_1471_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_head_1453_, v_a_1435_, v_lams_1436_, v___x_1470_, v___y_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_);
if (lean_obj_tag(v___x_1471_) == 0)
{
lean_dec_ref_known(v___x_1471_, 1);
v_as_x27_1437_ = v_tail_1454_;
v_b_1438_ = v___x_1457_;
goto _start;
}
else
{
lean_object* v_a_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1480_; 
v_a_1473_ = lean_ctor_get(v___x_1471_, 0);
v_isSharedCheck_1480_ = !lean_is_exclusive(v___x_1471_);
if (v_isSharedCheck_1480_ == 0)
{
v___x_1475_ = v___x_1471_;
v_isShared_1476_ = v_isSharedCheck_1480_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_a_1473_);
lean_dec(v___x_1471_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1480_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
lean_object* v___x_1478_; 
if (v_isShared_1476_ == 0)
{
v___x_1478_ = v___x_1475_;
goto v_reusejp_1477_;
}
else
{
lean_object* v_reuseFailAlloc_1479_; 
v_reuseFailAlloc_1479_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1479_, 0, v_a_1473_);
v___x_1478_ = v_reuseFailAlloc_1479_;
goto v_reusejp_1477_;
}
v_reusejp_1477_:
{
return v___x_1478_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___boxed(lean_object* v_a_1489_, lean_object* v_lams_1490_, lean_object* v_as_x27_1491_, lean_object* v_b_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_, lean_object* v___y_1499_, lean_object* v___y_1500_, lean_object* v___y_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_){
_start:
{
lean_object* v_res_1504_; 
v_res_1504_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1489_, v_lams_1490_, v_as_x27_1491_, v_b_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, v___y_1499_, v___y_1500_, v___y_1501_, v___y_1502_);
lean_dec(v___y_1502_);
lean_dec_ref(v___y_1501_);
lean_dec(v___y_1500_);
lean_dec_ref(v___y_1499_);
lean_dec(v___y_1498_);
lean_dec_ref(v___y_1497_);
lean_dec(v___y_1496_);
lean_dec_ref(v___y_1495_);
lean_dec(v___y_1494_);
lean_dec(v___y_1493_);
lean_dec(v_as_x27_1491_);
lean_dec_ref(v_lams_1490_);
lean_dec_ref(v_a_1489_);
return v_res_1504_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(lean_object* v_a_1505_, lean_object* v_lams_1506_, lean_object* v_as_1507_, lean_object* v_as_x27_1508_, lean_object* v_b_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_, lean_object* v___y_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_){
_start:
{
if (lean_obj_tag(v_as_x27_1508_) == 0)
{
lean_object* v___x_1521_; 
v___x_1521_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1521_, 0, v_b_1509_);
return v___x_1521_;
}
else
{
lean_object* v_toCold_1522_; lean_object* v_options_1523_; lean_object* v_head_1524_; lean_object* v_tail_1525_; lean_object* v_inheritedTraceOptions_1526_; uint8_t v_hasTrace_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___y_1531_; lean_object* v___y_1532_; lean_object* v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1538_; lean_object* v___y_1539_; lean_object* v___y_1540_; 
v_toCold_1522_ = lean_ctor_get(v___y_1518_, 0);
v_options_1523_ = lean_ctor_get(v_toCold_1522_, 2);
v_head_1524_ = lean_ctor_get(v_as_x27_1508_, 0);
v_tail_1525_ = lean_ctor_get(v_as_x27_1508_, 1);
v_inheritedTraceOptions_1526_ = lean_ctor_get(v_toCold_1522_, 11);
v_hasTrace_1527_ = lean_ctor_get_uint8(v_options_1523_, sizeof(void*)*1);
v___x_1528_ = lean_box(0);
v___x_1529_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
if (v_hasTrace_1527_ == 0)
{
v___y_1531_ = v___y_1510_;
v___y_1532_ = v___y_1511_;
v___y_1533_ = v___y_1512_;
v___y_1534_ = v___y_1513_;
v___y_1535_ = v___y_1514_;
v___y_1536_ = v___y_1515_;
v___y_1537_ = v___y_1516_;
v___y_1538_ = v___y_1517_;
v___y_1539_ = v___y_1518_;
v___y_1540_ = v___y_1519_;
goto v___jp_1530_;
}
else
{
lean_object* v___x_1552_; lean_object* v___x_1553_; uint8_t v___x_1554_; 
v___x_1552_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1553_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1554_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1526_, v_options_1523_, v___x_1553_);
if (v___x_1554_ == 0)
{
v___y_1531_ = v___y_1510_;
v___y_1532_ = v___y_1511_;
v___y_1533_ = v___y_1512_;
v___y_1534_ = v___y_1513_;
v___y_1535_ = v___y_1514_;
v___y_1536_ = v___y_1515_;
v___y_1537_ = v___y_1516_;
v___y_1538_ = v___y_1517_;
v___y_1539_ = v___y_1518_;
v___y_1540_ = v___y_1519_;
goto v___jp_1530_;
}
else
{
lean_object* v___x_1555_; 
v___x_1555_ = l_Lean_Meta_Grind_updateLastTag(v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
if (lean_obj_tag(v___x_1555_) == 0)
{
lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
lean_dec_ref_known(v___x_1555_, 1);
v___x_1556_ = lean_obj_once(&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2, &l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2_once, _init_l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__2);
lean_inc(v_head_1524_);
v___x_1557_ = l_Lean_MessageData_ofExpr(v_head_1524_);
v___x_1558_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1558_, 0, v___x_1556_);
lean_ctor_set(v___x_1558_, 1, v___x_1557_);
v___x_1559_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1552_, v___x_1558_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
if (lean_obj_tag(v___x_1559_) == 0)
{
lean_dec_ref_known(v___x_1559_, 1);
v___y_1531_ = v___y_1510_;
v___y_1532_ = v___y_1511_;
v___y_1533_ = v___y_1512_;
v___y_1534_ = v___y_1513_;
v___y_1535_ = v___y_1514_;
v___y_1536_ = v___y_1515_;
v___y_1537_ = v___y_1516_;
v___y_1538_ = v___y_1517_;
v___y_1539_ = v___y_1518_;
v___y_1540_ = v___y_1519_;
goto v___jp_1530_;
}
else
{
return v___x_1559_;
}
}
else
{
return v___x_1555_;
}
}
}
v___jp_1530_:
{
lean_object* v___x_1541_; lean_object* v___x_1542_; 
lean_inc(v_head_1524_);
v___x_1541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1541_, 0, v___x_1529_);
lean_ctor_set(v___x_1541_, 1, v_head_1524_);
v___x_1542_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_head_1524_, v_a_1505_, v_lams_1506_, v___x_1541_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_, v___y_1540_);
if (lean_obj_tag(v___x_1542_) == 0)
{
lean_object* v___x_1543_; 
lean_dec_ref_known(v___x_1542_, 1);
v___x_1543_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1505_, v_lams_1506_, v_tail_1525_, v___x_1528_, v___y_1510_, v___y_1511_, v___y_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_, v___y_1517_, v___y_1518_, v___y_1519_);
return v___x_1543_;
}
else
{
lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1551_; 
v_a_1544_ = lean_ctor_get(v___x_1542_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1542_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1546_ = v___x_1542_;
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1542_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1549_; 
if (v_isShared_1547_ == 0)
{
v___x_1549_ = v___x_1546_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_a_1544_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg___boxed(lean_object* v_a_1560_, lean_object* v_lams_1561_, lean_object* v_as_1562_, lean_object* v_as_x27_1563_, lean_object* v_b_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_){
_start:
{
lean_object* v_res_1576_; 
v_res_1576_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1560_, v_lams_1561_, v_as_1562_, v_as_x27_1563_, v_b_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_);
lean_dec(v___y_1574_);
lean_dec_ref(v___y_1573_);
lean_dec(v___y_1572_);
lean_dec_ref(v___y_1571_);
lean_dec(v___y_1570_);
lean_dec_ref(v___y_1569_);
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec(v___y_1566_);
lean_dec(v___y_1565_);
lean_dec(v_as_x27_1563_);
lean_dec(v_as_1562_);
lean_dec_ref(v_lams_1561_);
lean_dec_ref(v_a_1560_);
return v_res_1576_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1(void){
_start:
{
lean_object* v___x_1578_; lean_object* v___x_1579_; 
v___x_1578_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__0));
v___x_1579_ = l_Lean_stringToMessageData(v___x_1578_);
return v___x_1579_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3(void){
_start:
{
lean_object* v___x_1581_; lean_object* v___x_1582_; 
v___x_1581_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__2));
v___x_1582_ = l_Lean_stringToMessageData(v___x_1581_);
return v___x_1582_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(lean_object* v_a_1583_, lean_object* v_lams_1584_, lean_object* v_as_1585_, size_t v_sz_1586_, size_t v_i_1587_, lean_object* v_b_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_){
_start:
{
uint8_t v___x_1600_; 
v___x_1600_ = lean_usize_dec_lt(v_i_1587_, v_sz_1586_);
if (v___x_1600_ == 0)
{
lean_object* v___x_1601_; 
v___x_1601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1601_, 0, v_b_1588_);
return v___x_1601_;
}
else
{
lean_object* v_toCold_1602_; lean_object* v_options_1603_; lean_object* v_inheritedTraceOptions_1604_; uint8_t v_hasTrace_1605_; lean_object* v___x_1606_; lean_object* v_a_1607_; lean_object* v___y_1609_; lean_object* v___y_1610_; lean_object* v___y_1611_; lean_object* v___y_1612_; lean_object* v___y_1613_; lean_object* v___y_1614_; lean_object* v___y_1615_; lean_object* v___y_1616_; lean_object* v___y_1617_; lean_object* v___y_1618_; 
v_toCold_1602_ = lean_ctor_get(v___y_1597_, 0);
v_options_1603_ = lean_ctor_get(v_toCold_1602_, 2);
v_inheritedTraceOptions_1604_ = lean_ctor_get(v_toCold_1602_, 11);
v_hasTrace_1605_ = lean_ctor_get_uint8(v_options_1603_, sizeof(void*)*1);
v___x_1606_ = lean_box(0);
v_a_1607_ = lean_array_uget_borrowed(v_as_1585_, v_i_1587_);
if (v_hasTrace_1605_ == 0)
{
v___y_1609_ = v___y_1589_;
v___y_1610_ = v___y_1590_;
v___y_1611_ = v___y_1591_;
v___y_1612_ = v___y_1592_;
v___y_1613_ = v___y_1593_;
v___y_1614_ = v___y_1594_;
v___y_1615_ = v___y_1595_;
v___y_1616_ = v___y_1596_;
v___y_1617_ = v___y_1597_;
v___y_1618_ = v___y_1598_;
goto v___jp_1608_;
}
else
{
lean_object* v___x_1634_; lean_object* v___x_1635_; uint8_t v___x_1636_; 
v___x_1634_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1635_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1636_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1604_, v_options_1603_, v___x_1635_);
if (v___x_1636_ == 0)
{
v___y_1609_ = v___y_1589_;
v___y_1610_ = v___y_1590_;
v___y_1611_ = v___y_1591_;
v___y_1612_ = v___y_1592_;
v___y_1613_ = v___y_1593_;
v___y_1614_ = v___y_1594_;
v___y_1615_ = v___y_1595_;
v___y_1616_ = v___y_1596_;
v___y_1617_ = v___y_1597_;
v___y_1618_ = v___y_1598_;
goto v___jp_1608_;
}
else
{
lean_object* v___x_1637_; 
v___x_1637_ = l_Lean_Meta_Grind_updateLastTag(v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
if (lean_obj_tag(v___x_1637_) == 0)
{
lean_object* v___x_1638_; 
lean_dec_ref_known(v___x_1637_, 1);
v___x_1638_ = l_Lean_Meta_Grind_getParents___redArg(v_a_1607_, v___y_1589_);
if (lean_obj_tag(v___x_1638_) == 0)
{
lean_object* v_a_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v___x_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
v_a_1639_ = lean_ctor_get(v___x_1638_, 0);
lean_inc(v_a_1639_);
lean_dec_ref_known(v___x_1638_, 1);
v___x_1640_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1);
lean_inc(v_a_1607_);
v___x_1641_ = l_Lean_MessageData_ofExpr(v_a_1607_);
v___x_1642_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1642_, 0, v___x_1640_);
lean_ctor_set(v___x_1642_, 1, v___x_1641_);
v___x_1643_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3);
v___x_1644_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1644_, 0, v___x_1642_);
lean_ctor_set(v___x_1644_, 1, v___x_1643_);
v___x_1645_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1639_);
lean_dec(v_a_1639_);
v___x_1646_ = lean_box(0);
v___x_1647_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1645_, v___x_1646_);
v___x_1648_ = l_Lean_MessageData_ofList(v___x_1647_);
v___x_1649_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1649_, 0, v___x_1644_);
lean_ctor_set(v___x_1649_, 1, v___x_1648_);
v___x_1650_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1634_, v___x_1649_, v___y_1595_, v___y_1596_, v___y_1597_, v___y_1598_);
if (lean_obj_tag(v___x_1650_) == 0)
{
lean_dec_ref_known(v___x_1650_, 1);
v___y_1609_ = v___y_1589_;
v___y_1610_ = v___y_1590_;
v___y_1611_ = v___y_1591_;
v___y_1612_ = v___y_1592_;
v___y_1613_ = v___y_1593_;
v___y_1614_ = v___y_1594_;
v___y_1615_ = v___y_1595_;
v___y_1616_ = v___y_1596_;
v___y_1617_ = v___y_1597_;
v___y_1618_ = v___y_1598_;
goto v___jp_1608_;
}
else
{
return v___x_1650_;
}
}
else
{
lean_object* v_a_1651_; lean_object* v___x_1653_; uint8_t v_isShared_1654_; uint8_t v_isSharedCheck_1658_; 
v_a_1651_ = lean_ctor_get(v___x_1638_, 0);
v_isSharedCheck_1658_ = !lean_is_exclusive(v___x_1638_);
if (v_isSharedCheck_1658_ == 0)
{
v___x_1653_ = v___x_1638_;
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
else
{
lean_inc(v_a_1651_);
lean_dec(v___x_1638_);
v___x_1653_ = lean_box(0);
v_isShared_1654_ = v_isSharedCheck_1658_;
goto v_resetjp_1652_;
}
v_resetjp_1652_:
{
lean_object* v___x_1656_; 
if (v_isShared_1654_ == 0)
{
v___x_1656_ = v___x_1653_;
goto v_reusejp_1655_;
}
else
{
lean_object* v_reuseFailAlloc_1657_; 
v_reuseFailAlloc_1657_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1657_, 0, v_a_1651_);
v___x_1656_ = v_reuseFailAlloc_1657_;
goto v_reusejp_1655_;
}
v_reusejp_1655_:
{
return v___x_1656_;
}
}
}
}
else
{
return v___x_1637_;
}
}
}
v___jp_1608_:
{
lean_object* v___x_1619_; 
v___x_1619_ = l_Lean_Meta_Grind_getParents___redArg(v_a_1607_, v___y_1609_);
if (lean_obj_tag(v___x_1619_) == 0)
{
lean_object* v_a_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; 
v_a_1620_ = lean_ctor_get(v___x_1619_, 0);
lean_inc(v_a_1620_);
lean_dec_ref_known(v___x_1619_, 1);
v___x_1621_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1620_);
lean_dec(v_a_1620_);
v___x_1622_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1583_, v_lams_1584_, v___x_1621_, v___x_1621_, v___x_1606_, v___y_1609_, v___y_1610_, v___y_1611_, v___y_1612_, v___y_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_);
lean_dec(v___x_1621_);
if (lean_obj_tag(v___x_1622_) == 0)
{
size_t v___x_1623_; size_t v___x_1624_; 
lean_dec_ref_known(v___x_1622_, 1);
v___x_1623_ = ((size_t)1ULL);
v___x_1624_ = lean_usize_add(v_i_1587_, v___x_1623_);
v_i_1587_ = v___x_1624_;
v_b_1588_ = v___x_1606_;
goto _start;
}
else
{
return v___x_1622_;
}
}
else
{
lean_object* v_a_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1633_; 
v_a_1626_ = lean_ctor_get(v___x_1619_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1619_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1628_ = v___x_1619_;
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_a_1626_);
lean_dec(v___x_1619_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1631_; 
if (v_isShared_1629_ == 0)
{
v___x_1631_ = v___x_1628_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_a_1626_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___boxed(lean_object** _args){
lean_object* v_a_1659_ = _args[0];
lean_object* v_lams_1660_ = _args[1];
lean_object* v_as_1661_ = _args[2];
lean_object* v_sz_1662_ = _args[3];
lean_object* v_i_1663_ = _args[4];
lean_object* v_b_1664_ = _args[5];
lean_object* v___y_1665_ = _args[6];
lean_object* v___y_1666_ = _args[7];
lean_object* v___y_1667_ = _args[8];
lean_object* v___y_1668_ = _args[9];
lean_object* v___y_1669_ = _args[10];
lean_object* v___y_1670_ = _args[11];
lean_object* v___y_1671_ = _args[12];
lean_object* v___y_1672_ = _args[13];
lean_object* v___y_1673_ = _args[14];
lean_object* v___y_1674_ = _args[15];
lean_object* v___y_1675_ = _args[16];
_start:
{
size_t v_sz_boxed_1676_; size_t v_i_boxed_1677_; lean_object* v_res_1678_; 
v_sz_boxed_1676_ = lean_unbox_usize(v_sz_1662_);
lean_dec(v_sz_1662_);
v_i_boxed_1677_ = lean_unbox_usize(v_i_1663_);
lean_dec(v_i_1663_);
v_res_1678_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(v_a_1659_, v_lams_1660_, v_as_1661_, v_sz_boxed_1676_, v_i_boxed_1677_, v_b_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_, v___y_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_);
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
lean_dec(v___y_1672_);
lean_dec_ref(v___y_1671_);
lean_dec(v___y_1670_);
lean_dec_ref(v___y_1669_);
lean_dec(v___y_1668_);
lean_dec_ref(v___y_1667_);
lean_dec(v___y_1666_);
lean_dec(v___y_1665_);
lean_dec_ref(v_as_1661_);
lean_dec_ref(v_lams_1660_);
lean_dec_ref(v_a_1659_);
return v_res_1678_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(lean_object* v_a_1679_, lean_object* v_lams_1680_, lean_object* v_as_1681_, size_t v_sz_1682_, size_t v_i_1683_, lean_object* v_b_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_){
_start:
{
uint8_t v___x_1696_; 
v___x_1696_ = lean_usize_dec_lt(v_i_1683_, v_sz_1682_);
if (v___x_1696_ == 0)
{
lean_object* v___x_1697_; 
v___x_1697_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1697_, 0, v_b_1684_);
return v___x_1697_;
}
else
{
lean_object* v_toCold_1698_; lean_object* v_options_1699_; lean_object* v_inheritedTraceOptions_1700_; uint8_t v_hasTrace_1701_; lean_object* v___x_1702_; lean_object* v_a_1703_; lean_object* v___y_1705_; lean_object* v___y_1706_; lean_object* v___y_1707_; lean_object* v___y_1708_; lean_object* v___y_1709_; lean_object* v___y_1710_; lean_object* v___y_1711_; lean_object* v___y_1712_; lean_object* v___y_1713_; lean_object* v___y_1714_; 
v_toCold_1698_ = lean_ctor_get(v___y_1693_, 0);
v_options_1699_ = lean_ctor_get(v_toCold_1698_, 2);
v_inheritedTraceOptions_1700_ = lean_ctor_get(v_toCold_1698_, 11);
v_hasTrace_1701_ = lean_ctor_get_uint8(v_options_1699_, sizeof(void*)*1);
v___x_1702_ = lean_box(0);
v_a_1703_ = lean_array_uget_borrowed(v_as_1681_, v_i_1683_);
if (v_hasTrace_1701_ == 0)
{
v___y_1705_ = v___y_1685_;
v___y_1706_ = v___y_1686_;
v___y_1707_ = v___y_1687_;
v___y_1708_ = v___y_1688_;
v___y_1709_ = v___y_1689_;
v___y_1710_ = v___y_1690_;
v___y_1711_ = v___y_1691_;
v___y_1712_ = v___y_1692_;
v___y_1713_ = v___y_1693_;
v___y_1714_ = v___y_1694_;
goto v___jp_1704_;
}
else
{
lean_object* v___x_1730_; lean_object* v___x_1731_; uint8_t v___x_1732_; 
v___x_1730_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1731_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1732_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1700_, v_options_1699_, v___x_1731_);
if (v___x_1732_ == 0)
{
v___y_1705_ = v___y_1685_;
v___y_1706_ = v___y_1686_;
v___y_1707_ = v___y_1687_;
v___y_1708_ = v___y_1688_;
v___y_1709_ = v___y_1689_;
v___y_1710_ = v___y_1690_;
v___y_1711_ = v___y_1691_;
v___y_1712_ = v___y_1692_;
v___y_1713_ = v___y_1693_;
v___y_1714_ = v___y_1694_;
goto v___jp_1704_;
}
else
{
lean_object* v___x_1733_; 
v___x_1733_ = l_Lean_Meta_Grind_updateLastTag(v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
if (lean_obj_tag(v___x_1733_) == 0)
{
lean_object* v___x_1734_; 
lean_dec_ref_known(v___x_1733_, 1);
v___x_1734_ = l_Lean_Meta_Grind_getParents___redArg(v_a_1703_, v___y_1685_);
if (lean_obj_tag(v___x_1734_) == 0)
{
lean_object* v_a_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; lean_object* v___x_1741_; lean_object* v___x_1742_; lean_object* v___x_1743_; lean_object* v___x_1744_; lean_object* v___x_1745_; lean_object* v___x_1746_; 
v_a_1735_ = lean_ctor_get(v___x_1734_, 0);
lean_inc(v_a_1735_);
lean_dec_ref_known(v___x_1734_, 1);
v___x_1736_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__1);
lean_inc(v_a_1703_);
v___x_1737_ = l_Lean_MessageData_ofExpr(v_a_1703_);
v___x_1738_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1738_, 0, v___x_1736_);
lean_ctor_set(v___x_1738_, 1, v___x_1737_);
v___x_1739_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4___closed__3);
v___x_1740_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1740_, 0, v___x_1738_);
lean_ctor_set(v___x_1740_, 1, v___x_1739_);
v___x_1741_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1735_);
lean_dec(v_a_1735_);
v___x_1742_ = lean_box(0);
v___x_1743_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1741_, v___x_1742_);
v___x_1744_ = l_Lean_MessageData_ofList(v___x_1743_);
v___x_1745_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1745_, 0, v___x_1740_);
lean_ctor_set(v___x_1745_, 1, v___x_1744_);
v___x_1746_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1730_, v___x_1745_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
if (lean_obj_tag(v___x_1746_) == 0)
{
lean_dec_ref_known(v___x_1746_, 1);
v___y_1705_ = v___y_1685_;
v___y_1706_ = v___y_1686_;
v___y_1707_ = v___y_1687_;
v___y_1708_ = v___y_1688_;
v___y_1709_ = v___y_1689_;
v___y_1710_ = v___y_1690_;
v___y_1711_ = v___y_1691_;
v___y_1712_ = v___y_1692_;
v___y_1713_ = v___y_1693_;
v___y_1714_ = v___y_1694_;
goto v___jp_1704_;
}
else
{
return v___x_1746_;
}
}
else
{
lean_object* v_a_1747_; lean_object* v___x_1749_; uint8_t v_isShared_1750_; uint8_t v_isSharedCheck_1754_; 
v_a_1747_ = lean_ctor_get(v___x_1734_, 0);
v_isSharedCheck_1754_ = !lean_is_exclusive(v___x_1734_);
if (v_isSharedCheck_1754_ == 0)
{
v___x_1749_ = v___x_1734_;
v_isShared_1750_ = v_isSharedCheck_1754_;
goto v_resetjp_1748_;
}
else
{
lean_inc(v_a_1747_);
lean_dec(v___x_1734_);
v___x_1749_ = lean_box(0);
v_isShared_1750_ = v_isSharedCheck_1754_;
goto v_resetjp_1748_;
}
v_resetjp_1748_:
{
lean_object* v___x_1752_; 
if (v_isShared_1750_ == 0)
{
v___x_1752_ = v___x_1749_;
goto v_reusejp_1751_;
}
else
{
lean_object* v_reuseFailAlloc_1753_; 
v_reuseFailAlloc_1753_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1753_, 0, v_a_1747_);
v___x_1752_ = v_reuseFailAlloc_1753_;
goto v_reusejp_1751_;
}
v_reusejp_1751_:
{
return v___x_1752_;
}
}
}
}
else
{
return v___x_1733_;
}
}
}
v___jp_1704_:
{
lean_object* v___x_1715_; 
v___x_1715_ = l_Lean_Meta_Grind_getParents___redArg(v_a_1703_, v___y_1705_);
if (lean_obj_tag(v___x_1715_) == 0)
{
lean_object* v_a_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; 
v_a_1716_ = lean_ctor_get(v___x_1715_, 0);
lean_inc(v_a_1716_);
lean_dec_ref_known(v___x_1715_, 1);
v___x_1717_ = l_Lean_Meta_Grind_ParentSet_elems(v_a_1716_);
lean_dec(v_a_1716_);
v___x_1718_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1679_, v_lams_1680_, v___x_1717_, v___x_1717_, v___x_1702_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_, v___y_1714_);
lean_dec(v___x_1717_);
if (lean_obj_tag(v___x_1718_) == 0)
{
size_t v___x_1719_; size_t v___x_1720_; lean_object* v___x_1721_; 
lean_dec_ref_known(v___x_1718_, 1);
v___x_1719_ = ((size_t)1ULL);
v___x_1720_ = lean_usize_add(v_i_1683_, v___x_1719_);
v___x_1721_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3_spec__4(v_a_1679_, v_lams_1680_, v_as_1681_, v_sz_1682_, v___x_1720_, v___x_1702_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_, v___y_1694_);
return v___x_1721_;
}
else
{
return v___x_1718_;
}
}
else
{
lean_object* v_a_1722_; lean_object* v___x_1724_; uint8_t v_isShared_1725_; uint8_t v_isSharedCheck_1729_; 
v_a_1722_ = lean_ctor_get(v___x_1715_, 0);
v_isSharedCheck_1729_ = !lean_is_exclusive(v___x_1715_);
if (v_isSharedCheck_1729_ == 0)
{
v___x_1724_ = v___x_1715_;
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
else
{
lean_inc(v_a_1722_);
lean_dec(v___x_1715_);
v___x_1724_ = lean_box(0);
v_isShared_1725_ = v_isSharedCheck_1729_;
goto v_resetjp_1723_;
}
v_resetjp_1723_:
{
lean_object* v___x_1727_; 
if (v_isShared_1725_ == 0)
{
v___x_1727_ = v___x_1724_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1728_; 
v_reuseFailAlloc_1728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1728_, 0, v_a_1722_);
v___x_1727_ = v_reuseFailAlloc_1728_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
return v___x_1727_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3___boxed(lean_object** _args){
lean_object* v_a_1755_ = _args[0];
lean_object* v_lams_1756_ = _args[1];
lean_object* v_as_1757_ = _args[2];
lean_object* v_sz_1758_ = _args[3];
lean_object* v_i_1759_ = _args[4];
lean_object* v_b_1760_ = _args[5];
lean_object* v___y_1761_ = _args[6];
lean_object* v___y_1762_ = _args[7];
lean_object* v___y_1763_ = _args[8];
lean_object* v___y_1764_ = _args[9];
lean_object* v___y_1765_ = _args[10];
lean_object* v___y_1766_ = _args[11];
lean_object* v___y_1767_ = _args[12];
lean_object* v___y_1768_ = _args[13];
lean_object* v___y_1769_ = _args[14];
lean_object* v___y_1770_ = _args[15];
lean_object* v___y_1771_ = _args[16];
_start:
{
size_t v_sz_boxed_1772_; size_t v_i_boxed_1773_; lean_object* v_res_1774_; 
v_sz_boxed_1772_ = lean_unbox_usize(v_sz_1758_);
lean_dec(v_sz_1758_);
v_i_boxed_1773_ = lean_unbox_usize(v_i_1759_);
lean_dec(v_i_1759_);
v_res_1774_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(v_a_1755_, v_lams_1756_, v_as_1757_, v_sz_boxed_1772_, v_i_boxed_1773_, v_b_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
lean_dec(v___y_1770_);
lean_dec_ref(v___y_1769_);
lean_dec(v___y_1768_);
lean_dec_ref(v___y_1767_);
lean_dec(v___y_1766_);
lean_dec_ref(v___y_1765_);
lean_dec(v___y_1764_);
lean_dec_ref(v___y_1763_);
lean_dec(v___y_1762_);
lean_dec(v___y_1761_);
lean_dec_ref(v_as_1757_);
lean_dec_ref(v_lams_1756_);
lean_dec_ref(v_a_1755_);
return v_res_1774_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBeta___closed__1(void){
_start:
{
lean_object* v___x_1776_; lean_object* v___x_1777_; 
v___x_1776_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBeta___closed__0));
v___x_1777_ = l_Lean_stringToMessageData(v___x_1776_);
return v___x_1777_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateBeta___closed__3(void){
_start:
{
lean_object* v___x_1779_; lean_object* v___x_1780_; 
v___x_1779_ = ((lean_object*)(l_Lean_Meta_Grind_propagateBeta___closed__2));
v___x_1780_ = l_Lean_stringToMessageData(v___x_1779_);
return v___x_1780_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBeta(lean_object* v_lams_1781_, lean_object* v_fns_1782_, lean_object* v_a_1783_, lean_object* v_a_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_){
_start:
{
lean_object* v___x_1794_; lean_object* v___x_1795_; uint8_t v___x_1796_; 
v___x_1794_ = lean_array_get_size(v_lams_1781_);
v___x_1795_ = lean_unsigned_to_nat(0u);
v___x_1796_ = lean_nat_dec_eq(v___x_1794_, v___x_1795_);
if (v___x_1796_ == 0)
{
lean_object* v___x_1797_; lean_object* v___x_1798_; lean_object* v___x_1799_; lean_object* v___x_1800_; lean_object* v___x_1801_; lean_object* v___x_1802_; 
v___x_1797_ = l_Lean_instInhabitedExpr;
v___x_1798_ = lean_unsigned_to_nat(1u);
v___x_1799_ = lean_nat_sub(v___x_1794_, v___x_1798_);
v___x_1800_ = lean_array_get_borrowed(v___x_1797_, v_lams_1781_, v___x_1799_);
lean_dec(v___x_1799_);
v___x_1801_ = lean_st_ref_get(v_a_1783_);
lean_inc(v___x_1800_);
v___x_1802_ = l_Lean_Meta_Grind_Goal_getRoot(v___x_1801_, v___x_1800_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
lean_dec(v___x_1801_);
if (lean_obj_tag(v___x_1802_) == 0)
{
lean_object* v_a_1803_; lean_object* v___y_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v___y_1813_; lean_object* v___y_1814_; lean_object* v_toCold_1827_; lean_object* v_options_1828_; uint8_t v_hasTrace_1829_; 
v_a_1803_ = lean_ctor_get(v___x_1802_, 0);
lean_inc(v_a_1803_);
lean_dec_ref_known(v___x_1802_, 1);
v_toCold_1827_ = lean_ctor_get(v_a_1791_, 0);
v_options_1828_ = lean_ctor_get(v_toCold_1827_, 2);
v_hasTrace_1829_ = lean_ctor_get_uint8(v_options_1828_, sizeof(void*)*1);
if (v_hasTrace_1829_ == 0)
{
v___y_1805_ = v_a_1783_;
v___y_1806_ = v_a_1784_;
v___y_1807_ = v_a_1785_;
v___y_1808_ = v_a_1786_;
v___y_1809_ = v_a_1787_;
v___y_1810_ = v_a_1788_;
v___y_1811_ = v_a_1789_;
v___y_1812_ = v_a_1790_;
v___y_1813_ = v_a_1791_;
v___y_1814_ = v_a_1792_;
goto v___jp_1804_;
}
else
{
lean_object* v_inheritedTraceOptions_1830_; lean_object* v___x_1831_; lean_object* v___x_1832_; uint8_t v___x_1833_; 
v_inheritedTraceOptions_1830_ = lean_ctor_get(v_toCold_1827_, 11);
v___x_1831_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__1));
v___x_1832_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg___closed__2);
v___x_1833_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1830_, v_options_1828_, v___x_1832_);
if (v___x_1833_ == 0)
{
v___y_1805_ = v_a_1783_;
v___y_1806_ = v_a_1784_;
v___y_1807_ = v_a_1785_;
v___y_1808_ = v_a_1786_;
v___y_1809_ = v_a_1787_;
v___y_1810_ = v_a_1788_;
v___y_1811_ = v_a_1789_;
v___y_1812_ = v_a_1790_;
v___y_1813_ = v_a_1791_;
v___y_1814_ = v_a_1792_;
goto v___jp_1804_;
}
else
{
lean_object* v___x_1834_; 
v___x_1834_ = l_Lean_Meta_Grind_updateLastTag(v_a_1783_, v_a_1784_, v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
if (lean_obj_tag(v___x_1834_) == 0)
{
lean_object* v___x_1835_; lean_object* v___x_1836_; lean_object* v___x_1837_; lean_object* v___x_1838_; lean_object* v___x_1839_; lean_object* v___x_1840_; lean_object* v___x_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; lean_object* v___x_1844_; lean_object* v___x_1845_; lean_object* v___x_1846_; lean_object* v___x_1847_; 
lean_dec_ref_known(v___x_1834_, 1);
v___x_1835_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBeta___closed__1, &l_Lean_Meta_Grind_propagateBeta___closed__1_once, _init_l_Lean_Meta_Grind_propagateBeta___closed__1);
lean_inc_ref(v_fns_1782_);
v___x_1836_ = lean_array_to_list(v_fns_1782_);
v___x_1837_ = lean_box(0);
v___x_1838_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1836_, v___x_1837_);
v___x_1839_ = l_Lean_MessageData_ofList(v___x_1838_);
v___x_1840_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1840_, 0, v___x_1835_);
lean_ctor_set(v___x_1840_, 1, v___x_1839_);
v___x_1841_ = lean_obj_once(&l_Lean_Meta_Grind_propagateBeta___closed__3, &l_Lean_Meta_Grind_propagateBeta___closed__3_once, _init_l_Lean_Meta_Grind_propagateBeta___closed__3);
v___x_1842_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1842_, 0, v___x_1840_);
lean_ctor_set(v___x_1842_, 1, v___x_1841_);
lean_inc_ref(v_lams_1781_);
v___x_1843_ = lean_array_to_list(v_lams_1781_);
v___x_1844_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_propagateBeta_spec__2(v___x_1843_, v___x_1837_);
v___x_1845_ = l_Lean_MessageData_ofList(v___x_1844_);
v___x_1846_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_1846_, 0, v___x_1842_);
lean_ctor_set(v___x_1846_, 1, v___x_1845_);
v___x_1847_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_1831_, v___x_1846_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_);
if (lean_obj_tag(v___x_1847_) == 0)
{
lean_dec_ref_known(v___x_1847_, 1);
v___y_1805_ = v_a_1783_;
v___y_1806_ = v_a_1784_;
v___y_1807_ = v_a_1785_;
v___y_1808_ = v_a_1786_;
v___y_1809_ = v_a_1787_;
v___y_1810_ = v_a_1788_;
v___y_1811_ = v_a_1789_;
v___y_1812_ = v_a_1790_;
v___y_1813_ = v_a_1791_;
v___y_1814_ = v_a_1792_;
goto v___jp_1804_;
}
else
{
lean_dec(v_a_1803_);
lean_dec_ref(v_fns_1782_);
lean_dec_ref(v_lams_1781_);
return v___x_1847_;
}
}
else
{
lean_dec(v_a_1803_);
lean_dec_ref(v_fns_1782_);
lean_dec_ref(v_lams_1781_);
return v___x_1834_;
}
}
}
v___jp_1804_:
{
lean_object* v___x_1815_; size_t v_sz_1816_; size_t v___x_1817_; lean_object* v___x_1818_; 
v___x_1815_ = lean_box(0);
v_sz_1816_ = lean_array_size(v_fns_1782_);
v___x_1817_ = ((size_t)0ULL);
v___x_1818_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_propagateBeta_spec__3(v_a_1803_, v_lams_1781_, v_fns_1782_, v_sz_1816_, v___x_1817_, v___x_1815_, v___y_1805_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_);
lean_dec_ref(v_fns_1782_);
lean_dec_ref(v_lams_1781_);
lean_dec(v_a_1803_);
if (lean_obj_tag(v___x_1818_) == 0)
{
lean_object* v___x_1820_; uint8_t v_isShared_1821_; uint8_t v_isSharedCheck_1825_; 
v_isSharedCheck_1825_ = !lean_is_exclusive(v___x_1818_);
if (v_isSharedCheck_1825_ == 0)
{
lean_object* v_unused_1826_; 
v_unused_1826_ = lean_ctor_get(v___x_1818_, 0);
lean_dec(v_unused_1826_);
v___x_1820_ = v___x_1818_;
v_isShared_1821_ = v_isSharedCheck_1825_;
goto v_resetjp_1819_;
}
else
{
lean_dec(v___x_1818_);
v___x_1820_ = lean_box(0);
v_isShared_1821_ = v_isSharedCheck_1825_;
goto v_resetjp_1819_;
}
v_resetjp_1819_:
{
lean_object* v___x_1823_; 
if (v_isShared_1821_ == 0)
{
lean_ctor_set(v___x_1820_, 0, v___x_1815_);
v___x_1823_ = v___x_1820_;
goto v_reusejp_1822_;
}
else
{
lean_object* v_reuseFailAlloc_1824_; 
v_reuseFailAlloc_1824_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1824_, 0, v___x_1815_);
v___x_1823_ = v_reuseFailAlloc_1824_;
goto v_reusejp_1822_;
}
v_reusejp_1822_:
{
return v___x_1823_;
}
}
}
else
{
return v___x_1818_;
}
}
}
else
{
lean_object* v_a_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1855_; 
lean_dec_ref(v_fns_1782_);
lean_dec_ref(v_lams_1781_);
v_a_1848_ = lean_ctor_get(v___x_1802_, 0);
v_isSharedCheck_1855_ = !lean_is_exclusive(v___x_1802_);
if (v_isSharedCheck_1855_ == 0)
{
v___x_1850_ = v___x_1802_;
v_isShared_1851_ = v_isSharedCheck_1855_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_a_1848_);
lean_dec(v___x_1802_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1855_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v___x_1853_; 
if (v_isShared_1851_ == 0)
{
v___x_1853_ = v___x_1850_;
goto v_reusejp_1852_;
}
else
{
lean_object* v_reuseFailAlloc_1854_; 
v_reuseFailAlloc_1854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1854_, 0, v_a_1848_);
v___x_1853_ = v_reuseFailAlloc_1854_;
goto v_reusejp_1852_;
}
v_reusejp_1852_:
{
return v___x_1853_;
}
}
}
}
else
{
lean_object* v___x_1856_; lean_object* v___x_1857_; 
lean_dec_ref(v_fns_1782_);
lean_dec_ref(v_lams_1781_);
v___x_1856_ = lean_box(0);
v___x_1857_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1857_, 0, v___x_1856_);
return v___x_1857_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateBeta___boxed(lean_object* v_lams_1858_, lean_object* v_fns_1859_, lean_object* v_a_1860_, lean_object* v_a_1861_, lean_object* v_a_1862_, lean_object* v_a_1863_, lean_object* v_a_1864_, lean_object* v_a_1865_, lean_object* v_a_1866_, lean_object* v_a_1867_, lean_object* v_a_1868_, lean_object* v_a_1869_, lean_object* v_a_1870_){
_start:
{
lean_object* v_res_1871_; 
v_res_1871_ = l_Lean_Meta_Grind_propagateBeta(v_lams_1858_, v_fns_1859_, v_a_1860_, v_a_1861_, v_a_1862_, v_a_1863_, v_a_1864_, v_a_1865_, v_a_1866_, v_a_1867_, v_a_1868_, v_a_1869_);
lean_dec(v_a_1869_);
lean_dec_ref(v_a_1868_);
lean_dec(v_a_1867_);
lean_dec_ref(v_a_1866_);
lean_dec(v_a_1865_);
lean_dec_ref(v_a_1864_);
lean_dec(v_a_1863_);
lean_dec_ref(v_a_1862_);
lean_dec(v_a_1861_);
lean_dec(v_a_1860_);
return v_res_1871_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0(lean_object* v_a_1872_, lean_object* v_a_1873_, lean_object* v_lams_1874_, lean_object* v_inst_1875_, lean_object* v_a_1876_, lean_object* v___y_1877_, lean_object* v___y_1878_, lean_object* v___y_1879_, lean_object* v___y_1880_, lean_object* v___y_1881_, lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_){
_start:
{
lean_object* v___x_1888_; 
v___x_1888_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___redArg(v_a_1872_, v_a_1873_, v_lams_1874_, v_a_1876_, v___y_1877_, v___y_1878_, v___y_1879_, v___y_1880_, v___y_1881_, v___y_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_);
return v___x_1888_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0___boxed(lean_object* v_a_1889_, lean_object* v_a_1890_, lean_object* v_lams_1891_, lean_object* v_inst_1892_, lean_object* v_a_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_){
_start:
{
lean_object* v_res_1905_; 
v_res_1905_ = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_propagateBeta_spec__0(v_a_1889_, v_a_1890_, v_lams_1891_, v_inst_1892_, v_a_1893_, v___y_1894_, v___y_1895_, v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_);
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec(v___y_1899_);
lean_dec_ref(v___y_1898_);
lean_dec(v___y_1897_);
lean_dec_ref(v___y_1896_);
lean_dec(v___y_1895_);
lean_dec(v___y_1894_);
lean_dec_ref(v_lams_1891_);
lean_dec_ref(v_a_1890_);
lean_dec_ref(v_a_1889_);
return v_res_1905_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1(lean_object* v_a_1906_, lean_object* v_lams_1907_, lean_object* v_as_1908_, lean_object* v_as_x27_1909_, lean_object* v_b_1910_, lean_object* v_a_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_, lean_object* v___y_1921_){
_start:
{
lean_object* v___x_1923_; 
v___x_1923_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___redArg(v_a_1906_, v_lams_1907_, v_as_1908_, v_as_x27_1909_, v_b_1910_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_, v___y_1920_, v___y_1921_);
return v___x_1923_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1___boxed(lean_object** _args){
lean_object* v_a_1924_ = _args[0];
lean_object* v_lams_1925_ = _args[1];
lean_object* v_as_1926_ = _args[2];
lean_object* v_as_x27_1927_ = _args[3];
lean_object* v_b_1928_ = _args[4];
lean_object* v_a_1929_ = _args[5];
lean_object* v___y_1930_ = _args[6];
lean_object* v___y_1931_ = _args[7];
lean_object* v___y_1932_ = _args[8];
lean_object* v___y_1933_ = _args[9];
lean_object* v___y_1934_ = _args[10];
lean_object* v___y_1935_ = _args[11];
lean_object* v___y_1936_ = _args[12];
lean_object* v___y_1937_ = _args[13];
lean_object* v___y_1938_ = _args[14];
lean_object* v___y_1939_ = _args[15];
lean_object* v___y_1940_ = _args[16];
_start:
{
lean_object* v_res_1941_; 
v_res_1941_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1(v_a_1924_, v_lams_1925_, v_as_1926_, v_as_x27_1927_, v_b_1928_, v_a_1929_, v___y_1930_, v___y_1931_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_, v___y_1936_, v___y_1937_, v___y_1938_, v___y_1939_);
lean_dec(v___y_1939_);
lean_dec_ref(v___y_1938_);
lean_dec(v___y_1937_);
lean_dec_ref(v___y_1936_);
lean_dec(v___y_1935_);
lean_dec_ref(v___y_1934_);
lean_dec(v___y_1933_);
lean_dec_ref(v___y_1932_);
lean_dec(v___y_1931_);
lean_dec(v___y_1930_);
lean_dec(v_as_x27_1927_);
lean_dec(v_as_1926_);
lean_dec_ref(v_lams_1925_);
lean_dec_ref(v_a_1924_);
return v_res_1941_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1(lean_object* v_a_1942_, lean_object* v_lams_1943_, lean_object* v_as_1944_, lean_object* v_as_x27_1945_, lean_object* v_b_1946_, lean_object* v_a_1947_, lean_object* v___y_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_){
_start:
{
lean_object* v___x_1959_; 
v___x_1959_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg(v_a_1942_, v_lams_1943_, v_as_x27_1945_, v_b_1946_, v___y_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_, v___y_1953_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_);
return v___x_1959_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___boxed(lean_object** _args){
lean_object* v_a_1960_ = _args[0];
lean_object* v_lams_1961_ = _args[1];
lean_object* v_as_1962_ = _args[2];
lean_object* v_as_x27_1963_ = _args[3];
lean_object* v_b_1964_ = _args[4];
lean_object* v_a_1965_ = _args[5];
lean_object* v___y_1966_ = _args[6];
lean_object* v___y_1967_ = _args[7];
lean_object* v___y_1968_ = _args[8];
lean_object* v___y_1969_ = _args[9];
lean_object* v___y_1970_ = _args[10];
lean_object* v___y_1971_ = _args[11];
lean_object* v___y_1972_ = _args[12];
lean_object* v___y_1973_ = _args[13];
lean_object* v___y_1974_ = _args[14];
lean_object* v___y_1975_ = _args[15];
lean_object* v___y_1976_ = _args[16];
_start:
{
lean_object* v_res_1977_; 
v_res_1977_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1(v_a_1960_, v_lams_1961_, v_as_1962_, v_as_x27_1963_, v_b_1964_, v_a_1965_, v___y_1966_, v___y_1967_, v___y_1968_, v___y_1969_, v___y_1970_, v___y_1971_, v___y_1972_, v___y_1973_, v___y_1974_, v___y_1975_);
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
lean_dec(v___y_1973_);
lean_dec_ref(v___y_1972_);
lean_dec(v___y_1971_);
lean_dec_ref(v___y_1970_);
lean_dec(v___y_1969_);
lean_dec_ref(v___y_1968_);
lean_dec(v___y_1967_);
lean_dec(v___y_1966_);
lean_dec(v_as_x27_1963_);
lean_dec(v_as_1962_);
lean_dec_ref(v_lams_1961_);
lean_dec_ref(v_a_1960_);
return v_res_1977_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(lean_object* v_d_1981_, lean_object* v_as_1982_, size_t v_sz_1983_, size_t v_i_1984_, lean_object* v_b_1985_){
_start:
{
lean_object* v_a_1987_; uint8_t v___x_1991_; 
v___x_1991_ = lean_usize_dec_lt(v_i_1984_, v_sz_1983_);
if (v___x_1991_ == 0)
{
lean_inc_ref(v_b_1985_);
return v_b_1985_;
}
else
{
lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v_a_1994_; 
v___x_1992_ = lean_box(0);
v___x_1993_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0));
v_a_1994_ = lean_array_uget_borrowed(v_as_1982_, v_i_1984_);
if (lean_obj_tag(v_a_1994_) == 6)
{
lean_object* v_binderType_1995_; size_t v___x_1996_; size_t v___x_1997_; uint8_t v___x_1998_; 
v_binderType_1995_ = lean_ctor_get(v_a_1994_, 1);
v___x_1996_ = lean_ptr_addr(v_d_1981_);
v___x_1997_ = lean_ptr_addr(v_binderType_1995_);
v___x_1998_ = lean_usize_dec_eq(v___x_1996_, v___x_1997_);
if (v___x_1998_ == 0)
{
v_a_1987_ = v___x_1993_;
goto v___jp_1986_;
}
else
{
lean_object* v___x_1999_; lean_object* v___x_2000_; lean_object* v___x_2001_; 
lean_inc_ref(v_a_1994_);
v___x_1999_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1999_, 0, v_a_1994_);
v___x_2000_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2000_, 0, v___x_1999_);
v___x_2001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2001_, 0, v___x_2000_);
lean_ctor_set(v___x_2001_, 1, v___x_1992_);
return v___x_2001_;
}
}
else
{
v_a_1987_ = v___x_1993_;
goto v___jp_1986_;
}
}
v___jp_1986_:
{
size_t v___x_1988_; size_t v___x_1989_; 
v___x_1988_ = ((size_t)1ULL);
v___x_1989_ = lean_usize_add(v_i_1984_, v___x_1988_);
v_i_1984_ = v___x_1989_;
v_b_1985_ = v_a_1987_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___boxed(lean_object* v_d_2002_, lean_object* v_as_2003_, lean_object* v_sz_2004_, lean_object* v_i_2005_, lean_object* v_b_2006_){
_start:
{
size_t v_sz_boxed_2007_; size_t v_i_boxed_2008_; lean_object* v_res_2009_; 
v_sz_boxed_2007_ = lean_unbox_usize(v_sz_2004_);
lean_dec(v_sz_2004_);
v_i_boxed_2008_ = lean_unbox_usize(v_i_2005_);
lean_dec(v_i_2005_);
v_res_2009_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(v_d_2002_, v_as_2003_, v_sz_boxed_2007_, v_i_boxed_2008_, v_b_2006_);
lean_dec_ref(v_b_2006_);
lean_dec_ref(v_as_2003_);
lean_dec_ref(v_d_2002_);
return v_res_2009_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(lean_object* v_lams_2010_, lean_object* v_d_2011_){
_start:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; size_t v_sz_2014_; size_t v___x_2015_; lean_object* v___x_2016_; lean_object* v_fst_2017_; 
v___x_2012_ = lean_box(0);
v___x_2013_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0___closed__0));
v_sz_2014_ = lean_array_size(v_lams_2010_);
v___x_2015_ = ((size_t)0ULL);
v___x_2016_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f_spec__0(v_d_2011_, v_lams_2010_, v_sz_2014_, v___x_2015_, v___x_2013_);
v_fst_2017_ = lean_ctor_get(v___x_2016_, 0);
lean_inc(v_fst_2017_);
lean_dec_ref(v___x_2016_);
if (lean_obj_tag(v_fst_2017_) == 0)
{
return v___x_2012_;
}
else
{
lean_object* v_val_2018_; 
v_val_2018_ = lean_ctor_get(v_fst_2017_, 0);
lean_inc(v_val_2018_);
lean_dec_ref_known(v_fst_2017_, 1);
return v_val_2018_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f___boxed(lean_object* v_lams_2019_, lean_object* v_d_2020_){
_start:
{
lean_object* v_res_2021_; 
v_res_2021_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(v_lams_2019_, v_d_2020_);
lean_dec_ref(v_d_2020_);
lean_dec_ref(v_lams_2019_);
return v_res_2021_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(lean_object* v_lams_u2082_2032_, lean_object* v_as_2033_, size_t v_sz_2034_, size_t v_i_2035_, lean_object* v_b_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_, lean_object* v___y_2039_, lean_object* v___y_2040_, lean_object* v___y_2041_, lean_object* v___y_2042_, lean_object* v___y_2043_, lean_object* v___y_2044_, lean_object* v___y_2045_, lean_object* v___y_2046_){
_start:
{
lean_object* v_a_2049_; uint8_t v___x_2053_; 
v___x_2053_ = lean_usize_dec_lt(v_i_2035_, v_sz_2034_);
if (v___x_2053_ == 0)
{
lean_object* v___x_2054_; 
v___x_2054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2054_, 0, v_b_2036_);
return v___x_2054_;
}
else
{
lean_object* v___x_2055_; lean_object* v_a_2056_; 
v___x_2055_ = lean_box(0);
v_a_2056_ = lean_array_uget_borrowed(v_as_2033_, v_i_2035_);
if (lean_obj_tag(v_a_2056_) == 6)
{
lean_object* v_binderType_2057_; lean_object* v_body_2058_; lean_object* v___x_2059_; 
v_binderType_2057_ = lean_ctor_get(v_a_2056_, 1);
v_body_2058_ = lean_ctor_get(v_a_2056_, 2);
lean_inc_ref(v_binderType_2057_);
v___x_2059_ = l_Lean_Meta_getLevel(v_binderType_2057_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
if (lean_obj_tag(v___x_2059_) == 0)
{
lean_object* v_a_2060_; lean_object* v___x_2061_; lean_object* v___x_2062_; lean_object* v___x_2063_; lean_object* v___x_2064_; lean_object* v___x_2065_; lean_object* v___x_2066_; lean_object* v___x_2067_; 
v_a_2060_ = lean_ctor_get(v___x_2059_, 0);
lean_inc(v_a_2060_);
lean_dec_ref_known(v___x_2059_, 1);
v___x_2061_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__1));
v___x_2062_ = lean_box(0);
v___x_2063_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2063_, 0, v_a_2060_);
lean_ctor_set(v___x_2063_, 1, v___x_2062_);
lean_inc_ref(v___x_2063_);
v___x_2064_ = l_Lean_mkConst(v___x_2061_, v___x_2063_);
lean_inc_ref(v_binderType_2057_);
v___x_2065_ = l_Lean_Expr_app___override(v___x_2064_, v_binderType_2057_);
v___x_2066_ = lean_box(0);
v___x_2067_ = l_Lean_Meta_synthInstance_x3f(v___x_2065_, v___x_2066_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
if (lean_obj_tag(v___x_2067_) == 0)
{
lean_object* v_a_2068_; 
v_a_2068_ = lean_ctor_get(v___x_2067_, 0);
lean_inc(v_a_2068_);
lean_dec_ref_known(v___x_2067_, 1);
if (lean_obj_tag(v_a_2068_) == 1)
{
lean_object* v_val_2069_; lean_object* v___y_2071_; lean_object* v___y_2072_; lean_object* v___y_2073_; lean_object* v___y_2074_; lean_object* v___y_2075_; lean_object* v___y_2076_; lean_object* v___y_2077_; lean_object* v___y_2078_; lean_object* v___y_2079_; lean_object* v___y_2080_; uint8_t v___x_2132_; 
v_val_2069_ = lean_ctor_get(v_a_2068_, 0);
lean_inc(v_val_2069_);
lean_dec_ref_known(v_a_2068_, 1);
v___x_2132_ = l_Lean_Expr_hasLooseBVars(v_body_2058_);
if (v___x_2132_ == 0)
{
v___y_2071_ = v___y_2037_;
v___y_2072_ = v___y_2038_;
v___y_2073_ = v___y_2039_;
v___y_2074_ = v___y_2040_;
v___y_2075_ = v___y_2041_;
v___y_2076_ = v___y_2042_;
v___y_2077_ = v___y_2043_;
v___y_2078_ = v___y_2044_;
v___y_2079_ = v___y_2045_;
v___y_2080_ = v___y_2046_;
goto v___jp_2070_;
}
else
{
lean_object* v___x_2133_; lean_object* v___x_2134_; lean_object* v___x_2135_; lean_object* v___x_2136_; 
v___x_2133_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__5));
lean_inc_ref(v___x_2063_);
v___x_2134_ = l_Lean_mkConst(v___x_2133_, v___x_2063_);
lean_inc_ref(v_binderType_2057_);
v___x_2135_ = l_Lean_Expr_app___override(v___x_2134_, v_binderType_2057_);
v___x_2136_ = l_Lean_Meta_synthInstance_x3f(v___x_2135_, v___x_2066_, v___y_2043_, v___y_2044_, v___y_2045_, v___y_2046_);
if (lean_obj_tag(v___x_2136_) == 0)
{
lean_object* v_a_2137_; 
v_a_2137_ = lean_ctor_get(v___x_2136_, 0);
lean_inc(v_a_2137_);
lean_dec_ref_known(v___x_2136_, 1);
if (lean_obj_tag(v_a_2137_) == 0)
{
lean_dec(v_val_2069_);
lean_dec_ref_known(v___x_2063_, 2);
v_a_2049_ = v___x_2055_;
goto v___jp_2048_;
}
else
{
lean_dec_ref_known(v_a_2137_, 1);
v___y_2071_ = v___y_2037_;
v___y_2072_ = v___y_2038_;
v___y_2073_ = v___y_2039_;
v___y_2074_ = v___y_2040_;
v___y_2075_ = v___y_2041_;
v___y_2076_ = v___y_2042_;
v___y_2077_ = v___y_2043_;
v___y_2078_ = v___y_2044_;
v___y_2079_ = v___y_2045_;
v___y_2080_ = v___y_2046_;
goto v___jp_2070_;
}
}
else
{
lean_object* v_a_2138_; lean_object* v___x_2140_; uint8_t v_isShared_2141_; uint8_t v_isSharedCheck_2145_; 
lean_dec(v_val_2069_);
lean_dec_ref_known(v___x_2063_, 2);
v_a_2138_ = lean_ctor_get(v___x_2136_, 0);
v_isSharedCheck_2145_ = !lean_is_exclusive(v___x_2136_);
if (v_isSharedCheck_2145_ == 0)
{
v___x_2140_ = v___x_2136_;
v_isShared_2141_ = v_isSharedCheck_2145_;
goto v_resetjp_2139_;
}
else
{
lean_inc(v_a_2138_);
lean_dec(v___x_2136_);
v___x_2140_ = lean_box(0);
v_isShared_2141_ = v_isSharedCheck_2145_;
goto v_resetjp_2139_;
}
v_resetjp_2139_:
{
lean_object* v___x_2143_; 
if (v_isShared_2141_ == 0)
{
v___x_2143_ = v___x_2140_;
goto v_reusejp_2142_;
}
else
{
lean_object* v_reuseFailAlloc_2144_; 
v_reuseFailAlloc_2144_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2144_, 0, v_a_2138_);
v___x_2143_ = v_reuseFailAlloc_2144_;
goto v_reusejp_2142_;
}
v_reusejp_2142_:
{
return v___x_2143_;
}
}
}
}
v___jp_2070_:
{
lean_object* v___x_2081_; 
v___x_2081_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_getFunWithGivenDomain_x3f(v_lams_u2082_2032_, v_binderType_2057_);
if (lean_obj_tag(v___x_2081_) == 1)
{
lean_object* v_val_2082_; 
v_val_2082_ = lean_ctor_get(v___x_2081_, 0);
lean_inc(v_val_2082_);
lean_dec_ref_known(v___x_2081_, 1);
if (lean_obj_tag(v_val_2082_) == 6)
{
lean_object* v_body_2083_; lean_object* v___x_2084_; lean_object* v___x_2085_; lean_object* v___x_2086_; lean_object* v___x_2087_; 
v_body_2083_ = lean_ctor_get(v_val_2082_, 2);
v___x_2084_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___closed__3));
v___x_2085_ = l_Lean_mkConst(v___x_2084_, v___x_2063_);
lean_inc_ref(v_binderType_2057_);
v___x_2086_ = l_Lean_mkAppB(v___x_2085_, v_binderType_2057_, v_val_2069_);
v___x_2087_ = l_Lean_Meta_Grind_preprocessLight___redArg(v___x_2086_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
if (lean_obj_tag(v___x_2087_) == 0)
{
lean_object* v_a_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; 
v_a_2088_ = lean_ctor_get(v___x_2087_, 0);
lean_inc(v_a_2088_);
lean_dec_ref_known(v___x_2087_, 1);
v___x_2089_ = lean_expr_instantiate1(v_body_2058_, v_a_2088_);
v___x_2090_ = lean_expr_instantiate1(v_body_2083_, v_a_2088_);
lean_inc_ref(v_a_2056_);
v___x_2091_ = lean_grind_mk_eq_proof(v_a_2056_, v_val_2082_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
if (lean_obj_tag(v___x_2091_) == 0)
{
lean_object* v_a_2092_; lean_object* v___x_2093_; 
v_a_2092_ = lean_ctor_get(v___x_2091_, 0);
lean_inc(v_a_2092_);
lean_dec_ref_known(v___x_2091_, 1);
v___x_2093_ = l_Lean_Meta_mkCongrFun(v_a_2092_, v_a_2088_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
if (lean_obj_tag(v___x_2093_) == 0)
{
lean_object* v_a_2094_; lean_object* v___x_2095_; 
v_a_2094_ = lean_ctor_get(v___x_2093_, 0);
lean_inc(v_a_2094_);
lean_dec_ref_known(v___x_2093_, 1);
v___x_2095_ = l_Lean_Meta_mkEq(v___x_2089_, v___x_2090_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
if (lean_obj_tag(v___x_2095_) == 0)
{
lean_object* v_a_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; 
v_a_2096_ = lean_ctor_get(v___x_2095_, 0);
lean_inc(v_a_2096_);
lean_dec_ref_known(v___x_2095_, 1);
v___x_2097_ = l_Lean_Meta_mkExpectedPropHint(v_a_2094_, v_a_2096_);
v___x_2098_ = lean_unsigned_to_nat(0u);
v___x_2099_ = l_Lean_Meta_Grind_pushNewFact(v___x_2097_, v___x_2098_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_, v___y_2078_, v___y_2079_, v___y_2080_);
if (lean_obj_tag(v___x_2099_) == 0)
{
lean_dec_ref_known(v___x_2099_, 1);
v_a_2049_ = v___x_2055_;
goto v___jp_2048_;
}
else
{
return v___x_2099_;
}
}
else
{
lean_object* v_a_2100_; lean_object* v___x_2102_; uint8_t v_isShared_2103_; uint8_t v_isSharedCheck_2107_; 
lean_dec(v_a_2094_);
v_a_2100_ = lean_ctor_get(v___x_2095_, 0);
v_isSharedCheck_2107_ = !lean_is_exclusive(v___x_2095_);
if (v_isSharedCheck_2107_ == 0)
{
v___x_2102_ = v___x_2095_;
v_isShared_2103_ = v_isSharedCheck_2107_;
goto v_resetjp_2101_;
}
else
{
lean_inc(v_a_2100_);
lean_dec(v___x_2095_);
v___x_2102_ = lean_box(0);
v_isShared_2103_ = v_isSharedCheck_2107_;
goto v_resetjp_2101_;
}
v_resetjp_2101_:
{
lean_object* v___x_2105_; 
if (v_isShared_2103_ == 0)
{
v___x_2105_ = v___x_2102_;
goto v_reusejp_2104_;
}
else
{
lean_object* v_reuseFailAlloc_2106_; 
v_reuseFailAlloc_2106_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2106_, 0, v_a_2100_);
v___x_2105_ = v_reuseFailAlloc_2106_;
goto v_reusejp_2104_;
}
v_reusejp_2104_:
{
return v___x_2105_;
}
}
}
}
else
{
lean_object* v_a_2108_; lean_object* v___x_2110_; uint8_t v_isShared_2111_; uint8_t v_isSharedCheck_2115_; 
lean_dec_ref(v___x_2090_);
lean_dec_ref(v___x_2089_);
v_a_2108_ = lean_ctor_get(v___x_2093_, 0);
v_isSharedCheck_2115_ = !lean_is_exclusive(v___x_2093_);
if (v_isSharedCheck_2115_ == 0)
{
v___x_2110_ = v___x_2093_;
v_isShared_2111_ = v_isSharedCheck_2115_;
goto v_resetjp_2109_;
}
else
{
lean_inc(v_a_2108_);
lean_dec(v___x_2093_);
v___x_2110_ = lean_box(0);
v_isShared_2111_ = v_isSharedCheck_2115_;
goto v_resetjp_2109_;
}
v_resetjp_2109_:
{
lean_object* v___x_2113_; 
if (v_isShared_2111_ == 0)
{
v___x_2113_ = v___x_2110_;
goto v_reusejp_2112_;
}
else
{
lean_object* v_reuseFailAlloc_2114_; 
v_reuseFailAlloc_2114_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2114_, 0, v_a_2108_);
v___x_2113_ = v_reuseFailAlloc_2114_;
goto v_reusejp_2112_;
}
v_reusejp_2112_:
{
return v___x_2113_;
}
}
}
}
else
{
lean_object* v_a_2116_; lean_object* v___x_2118_; uint8_t v_isShared_2119_; uint8_t v_isSharedCheck_2123_; 
lean_dec_ref(v___x_2090_);
lean_dec_ref(v___x_2089_);
lean_dec(v_a_2088_);
v_a_2116_ = lean_ctor_get(v___x_2091_, 0);
v_isSharedCheck_2123_ = !lean_is_exclusive(v___x_2091_);
if (v_isSharedCheck_2123_ == 0)
{
v___x_2118_ = v___x_2091_;
v_isShared_2119_ = v_isSharedCheck_2123_;
goto v_resetjp_2117_;
}
else
{
lean_inc(v_a_2116_);
lean_dec(v___x_2091_);
v___x_2118_ = lean_box(0);
v_isShared_2119_ = v_isSharedCheck_2123_;
goto v_resetjp_2117_;
}
v_resetjp_2117_:
{
lean_object* v___x_2121_; 
if (v_isShared_2119_ == 0)
{
v___x_2121_ = v___x_2118_;
goto v_reusejp_2120_;
}
else
{
lean_object* v_reuseFailAlloc_2122_; 
v_reuseFailAlloc_2122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2122_, 0, v_a_2116_);
v___x_2121_ = v_reuseFailAlloc_2122_;
goto v_reusejp_2120_;
}
v_reusejp_2120_:
{
return v___x_2121_;
}
}
}
}
else
{
lean_object* v_a_2124_; lean_object* v___x_2126_; uint8_t v_isShared_2127_; uint8_t v_isSharedCheck_2131_; 
lean_dec_ref_known(v_val_2082_, 3);
v_a_2124_ = lean_ctor_get(v___x_2087_, 0);
v_isSharedCheck_2131_ = !lean_is_exclusive(v___x_2087_);
if (v_isSharedCheck_2131_ == 0)
{
v___x_2126_ = v___x_2087_;
v_isShared_2127_ = v_isSharedCheck_2131_;
goto v_resetjp_2125_;
}
else
{
lean_inc(v_a_2124_);
lean_dec(v___x_2087_);
v___x_2126_ = lean_box(0);
v_isShared_2127_ = v_isSharedCheck_2131_;
goto v_resetjp_2125_;
}
v_resetjp_2125_:
{
lean_object* v___x_2129_; 
if (v_isShared_2127_ == 0)
{
v___x_2129_ = v___x_2126_;
goto v_reusejp_2128_;
}
else
{
lean_object* v_reuseFailAlloc_2130_; 
v_reuseFailAlloc_2130_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2130_, 0, v_a_2124_);
v___x_2129_ = v_reuseFailAlloc_2130_;
goto v_reusejp_2128_;
}
v_reusejp_2128_:
{
return v___x_2129_;
}
}
}
}
else
{
lean_dec(v_val_2082_);
lean_dec(v_val_2069_);
lean_dec_ref_known(v___x_2063_, 2);
v_a_2049_ = v___x_2055_;
goto v___jp_2048_;
}
}
else
{
lean_dec(v___x_2081_);
lean_dec(v_val_2069_);
lean_dec_ref_known(v___x_2063_, 2);
v_a_2049_ = v___x_2055_;
goto v___jp_2048_;
}
}
}
else
{
lean_dec(v_a_2068_);
lean_dec_ref_known(v___x_2063_, 2);
v_a_2049_ = v___x_2055_;
goto v___jp_2048_;
}
}
else
{
lean_object* v_a_2146_; lean_object* v___x_2148_; uint8_t v_isShared_2149_; uint8_t v_isSharedCheck_2153_; 
lean_dec_ref_known(v___x_2063_, 2);
v_a_2146_ = lean_ctor_get(v___x_2067_, 0);
v_isSharedCheck_2153_ = !lean_is_exclusive(v___x_2067_);
if (v_isSharedCheck_2153_ == 0)
{
v___x_2148_ = v___x_2067_;
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
else
{
lean_inc(v_a_2146_);
lean_dec(v___x_2067_);
v___x_2148_ = lean_box(0);
v_isShared_2149_ = v_isSharedCheck_2153_;
goto v_resetjp_2147_;
}
v_resetjp_2147_:
{
lean_object* v___x_2151_; 
if (v_isShared_2149_ == 0)
{
v___x_2151_ = v___x_2148_;
goto v_reusejp_2150_;
}
else
{
lean_object* v_reuseFailAlloc_2152_; 
v_reuseFailAlloc_2152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2152_, 0, v_a_2146_);
v___x_2151_ = v_reuseFailAlloc_2152_;
goto v_reusejp_2150_;
}
v_reusejp_2150_:
{
return v___x_2151_;
}
}
}
}
else
{
lean_object* v_a_2154_; lean_object* v___x_2156_; uint8_t v_isShared_2157_; uint8_t v_isSharedCheck_2161_; 
v_a_2154_ = lean_ctor_get(v___x_2059_, 0);
v_isSharedCheck_2161_ = !lean_is_exclusive(v___x_2059_);
if (v_isSharedCheck_2161_ == 0)
{
v___x_2156_ = v___x_2059_;
v_isShared_2157_ = v_isSharedCheck_2161_;
goto v_resetjp_2155_;
}
else
{
lean_inc(v_a_2154_);
lean_dec(v___x_2059_);
v___x_2156_ = lean_box(0);
v_isShared_2157_ = v_isSharedCheck_2161_;
goto v_resetjp_2155_;
}
v_resetjp_2155_:
{
lean_object* v___x_2159_; 
if (v_isShared_2157_ == 0)
{
v___x_2159_ = v___x_2156_;
goto v_reusejp_2158_;
}
else
{
lean_object* v_reuseFailAlloc_2160_; 
v_reuseFailAlloc_2160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2160_, 0, v_a_2154_);
v___x_2159_ = v_reuseFailAlloc_2160_;
goto v_reusejp_2158_;
}
v_reusejp_2158_:
{
return v___x_2159_;
}
}
}
}
else
{
v_a_2049_ = v___x_2055_;
goto v___jp_2048_;
}
}
v___jp_2048_:
{
size_t v___x_2050_; size_t v___x_2051_; 
v___x_2050_ = ((size_t)1ULL);
v___x_2051_ = lean_usize_add(v_i_2035_, v___x_2050_);
v_i_2035_ = v___x_2051_;
v_b_2036_ = v_a_2049_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0___boxed(lean_object* v_lams_u2082_2162_, lean_object* v_as_2163_, lean_object* v_sz_2164_, lean_object* v_i_2165_, lean_object* v_b_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_, lean_object* v___y_2169_, lean_object* v___y_2170_, lean_object* v___y_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_){
_start:
{
size_t v_sz_boxed_2178_; size_t v_i_boxed_2179_; lean_object* v_res_2180_; 
v_sz_boxed_2178_ = lean_unbox_usize(v_sz_2164_);
lean_dec(v_sz_2164_);
v_i_boxed_2179_ = lean_unbox_usize(v_i_2165_);
lean_dec(v_i_2165_);
v_res_2180_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(v_lams_u2082_2162_, v_as_2163_, v_sz_boxed_2178_, v_i_boxed_2179_, v_b_2166_, v___y_2167_, v___y_2168_, v___y_2169_, v___y_2170_, v___y_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
lean_dec(v___y_2176_);
lean_dec_ref(v___y_2175_);
lean_dec(v___y_2174_);
lean_dec_ref(v___y_2173_);
lean_dec(v___y_2172_);
lean_dec_ref(v___y_2171_);
lean_dec(v___y_2170_);
lean_dec_ref(v___y_2169_);
lean_dec(v___y_2168_);
lean_dec(v___y_2167_);
lean_dec_ref(v_as_2163_);
lean_dec_ref(v_lams_u2082_2162_);
return v_res_2180_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(lean_object* v_lams_u2081_2181_, lean_object* v_lams_u2082_2182_, lean_object* v_a_2183_, lean_object* v_a_2184_, lean_object* v_a_2185_, lean_object* v_a_2186_, lean_object* v_a_2187_, lean_object* v_a_2188_, lean_object* v_a_2189_, lean_object* v_a_2190_, lean_object* v_a_2191_, lean_object* v_a_2192_){
_start:
{
lean_object* v___x_2197_; lean_object* v___x_2198_; uint8_t v___x_2199_; 
v___x_2197_ = lean_array_get_size(v_lams_u2081_2181_);
v___x_2198_ = lean_unsigned_to_nat(0u);
v___x_2199_ = lean_nat_dec_eq(v___x_2197_, v___x_2198_);
if (v___x_2199_ == 0)
{
lean_object* v___x_2200_; uint8_t v___x_2201_; 
v___x_2200_ = lean_array_get_size(v_lams_u2082_2182_);
v___x_2201_ = lean_nat_dec_eq(v___x_2200_, v___x_2198_);
if (v___x_2201_ == 0)
{
lean_object* v___x_2202_; size_t v_sz_2203_; size_t v___x_2204_; lean_object* v___x_2205_; 
v___x_2202_ = lean_box(0);
v_sz_2203_ = lean_array_size(v_lams_u2081_2181_);
v___x_2204_ = ((size_t)0ULL);
v___x_2205_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns_spec__0(v_lams_u2082_2182_, v_lams_u2081_2181_, v_sz_2203_, v___x_2204_, v___x_2202_, v_a_2183_, v_a_2184_, v_a_2185_, v_a_2186_, v_a_2187_, v_a_2188_, v_a_2189_, v_a_2190_, v_a_2191_, v_a_2192_);
if (lean_obj_tag(v___x_2205_) == 0)
{
lean_object* v___x_2207_; uint8_t v_isShared_2208_; uint8_t v_isSharedCheck_2212_; 
v_isSharedCheck_2212_ = !lean_is_exclusive(v___x_2205_);
if (v_isSharedCheck_2212_ == 0)
{
lean_object* v_unused_2213_; 
v_unused_2213_ = lean_ctor_get(v___x_2205_, 0);
lean_dec(v_unused_2213_);
v___x_2207_ = v___x_2205_;
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
else
{
lean_dec(v___x_2205_);
v___x_2207_ = lean_box(0);
v_isShared_2208_ = v_isSharedCheck_2212_;
goto v_resetjp_2206_;
}
v_resetjp_2206_:
{
lean_object* v___x_2210_; 
if (v_isShared_2208_ == 0)
{
lean_ctor_set(v___x_2207_, 0, v___x_2202_);
v___x_2210_ = v___x_2207_;
goto v_reusejp_2209_;
}
else
{
lean_object* v_reuseFailAlloc_2211_; 
v_reuseFailAlloc_2211_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2211_, 0, v___x_2202_);
v___x_2210_ = v_reuseFailAlloc_2211_;
goto v_reusejp_2209_;
}
v_reusejp_2209_:
{
return v___x_2210_;
}
}
}
else
{
return v___x_2205_;
}
}
else
{
goto v___jp_2194_;
}
}
else
{
goto v___jp_2194_;
}
v___jp_2194_:
{
lean_object* v___x_2195_; lean_object* v___x_2196_; 
v___x_2195_ = lean_box(0);
v___x_2196_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2196_, 0, v___x_2195_);
return v___x_2196_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns___boxed(lean_object* v_lams_u2081_2214_, lean_object* v_lams_u2082_2215_, lean_object* v_a_2216_, lean_object* v_a_2217_, lean_object* v_a_2218_, lean_object* v_a_2219_, lean_object* v_a_2220_, lean_object* v_a_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_){
_start:
{
lean_object* v_res_2227_; 
v_res_2227_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(v_lams_u2081_2214_, v_lams_u2082_2215_, v_a_2216_, v_a_2217_, v_a_2218_, v_a_2219_, v_a_2220_, v_a_2221_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_);
lean_dec(v_a_2225_);
lean_dec_ref(v_a_2224_);
lean_dec(v_a_2223_);
lean_dec_ref(v_a_2222_);
lean_dec(v_a_2221_);
lean_dec_ref(v_a_2220_);
lean_dec(v_a_2219_);
lean_dec_ref(v_a_2218_);
lean_dec(v_a_2217_);
lean_dec(v_a_2216_);
lean_dec_ref(v_lams_u2082_2215_);
lean_dec_ref(v_lams_u2081_2214_);
return v_res_2227_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg(lean_object* v_x_2228_){
_start:
{
uint8_t v___x_2229_; 
v___x_2229_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2228_);
return v___x_2229_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg___boxed(lean_object* v_x_2230_){
_start:
{
uint8_t v_res_2231_; lean_object* v_r_2232_; 
v_res_2231_ = l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___redArg(v_x_2230_);
lean_dec_ref(v_x_2230_);
v_r_2232_ = lean_box(v_res_2231_);
return v_r_2232_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0(lean_object* v_00_u03b2_2233_, lean_object* v_x_2234_){
_start:
{
uint8_t v___x_2235_; 
v___x_2235_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_x_2234_);
return v___x_2235_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0___boxed(lean_object* v_00_u03b2_2236_, lean_object* v_x_2237_){
_start:
{
uint8_t v_res_2238_; lean_object* v_r_2239_; 
v_res_2238_ = l_Lean_PersistentHashMap_isEmpty___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__0(v_00_u03b2_2236_, v_x_2237_);
lean_dec_ref(v_x_2237_);
v_r_2239_ = lean_box(v_res_2238_);
return v_r_2239_;
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(lean_object* v_xs_2240_, lean_object* v_v_2241_, lean_object* v_i_2242_){
_start:
{
lean_object* v___x_2243_; uint8_t v___x_2244_; 
v___x_2243_ = lean_array_get_size(v_xs_2240_);
v___x_2244_ = lean_nat_dec_lt(v_i_2242_, v___x_2243_);
if (v___x_2244_ == 0)
{
lean_object* v___x_2245_; 
lean_dec(v_i_2242_);
v___x_2245_ = lean_box(0);
return v___x_2245_;
}
else
{
lean_object* v___x_2246_; size_t v___x_2247_; size_t v___x_2248_; uint8_t v___x_2249_; 
v___x_2246_ = lean_array_fget_borrowed(v_xs_2240_, v_i_2242_);
v___x_2247_ = lean_ptr_addr(v___x_2246_);
v___x_2248_ = lean_ptr_addr(v_v_2241_);
v___x_2249_ = lean_usize_dec_eq(v___x_2247_, v___x_2248_);
if (v___x_2249_ == 0)
{
lean_object* v___x_2250_; lean_object* v___x_2251_; 
v___x_2250_ = lean_unsigned_to_nat(1u);
v___x_2251_ = lean_nat_add(v_i_2242_, v___x_2250_);
lean_dec(v_i_2242_);
v_i_2242_ = v___x_2251_;
goto _start;
}
else
{
lean_object* v___x_2253_; 
v___x_2253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2253_, 0, v_i_2242_);
return v___x_2253_;
}
}
}
}
LEAN_EXPORT lean_object* l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8___boxed(lean_object* v_xs_2254_, lean_object* v_v_2255_, lean_object* v_i_2256_){
_start:
{
lean_object* v_res_2257_; 
v_res_2257_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(v_xs_2254_, v_v_2255_, v_i_2256_);
lean_dec_ref(v_v_2255_);
lean_dec_ref(v_xs_2254_);
return v_res_2257_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(lean_object* v_xs_2258_, lean_object* v_v_2259_){
_start:
{
lean_object* v___x_2260_; lean_object* v___x_2261_; 
v___x_2260_ = lean_unsigned_to_nat(0u);
v___x_2261_ = l_Array_idxOfAux___at___00Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5_spec__8(v_xs_2258_, v_v_2259_, v___x_2260_);
return v___x_2261_;
}
}
LEAN_EXPORT lean_object* l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5___boxed(lean_object* v_xs_2262_, lean_object* v_v_2263_){
_start:
{
lean_object* v_res_2264_; 
v_res_2264_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(v_xs_2262_, v_v_2263_);
lean_dec_ref(v_v_2263_);
lean_dec_ref(v_xs_2262_);
return v_res_2264_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(lean_object* v_x_2265_, size_t v_x_2266_, lean_object* v_x_2267_){
_start:
{
if (lean_obj_tag(v_x_2265_) == 0)
{
lean_object* v_es_2268_; lean_object* v___x_2269_; size_t v___x_2270_; size_t v___x_2271_; lean_object* v_j_2272_; lean_object* v_entry_2273_; 
v_es_2268_ = lean_ctor_get(v_x_2265_, 0);
v___x_2269_ = lean_box(2);
v___x_2270_ = ((size_t)31ULL);
v___x_2271_ = lean_usize_land(v_x_2266_, v___x_2270_);
v_j_2272_ = lean_usize_to_nat(v___x_2271_);
v_entry_2273_ = lean_array_get(v___x_2269_, v_es_2268_, v_j_2272_);
switch(lean_obj_tag(v_entry_2273_))
{
case 0:
{
lean_object* v_key_2274_; size_t v___x_2275_; size_t v___x_2276_; uint8_t v___x_2277_; 
v_key_2274_ = lean_ctor_get(v_entry_2273_, 0);
lean_inc(v_key_2274_);
lean_dec_ref_known(v_entry_2273_, 2);
v___x_2275_ = lean_ptr_addr(v_x_2267_);
v___x_2276_ = lean_ptr_addr(v_key_2274_);
lean_dec(v_key_2274_);
v___x_2277_ = lean_usize_dec_eq(v___x_2275_, v___x_2276_);
if (v___x_2277_ == 0)
{
lean_dec(v_j_2272_);
return v_x_2265_;
}
else
{
lean_object* v___x_2279_; uint8_t v_isShared_2280_; uint8_t v_isSharedCheck_2285_; 
lean_inc_ref(v_es_2268_);
v_isSharedCheck_2285_ = !lean_is_exclusive(v_x_2265_);
if (v_isSharedCheck_2285_ == 0)
{
lean_object* v_unused_2286_; 
v_unused_2286_ = lean_ctor_get(v_x_2265_, 0);
lean_dec(v_unused_2286_);
v___x_2279_ = v_x_2265_;
v_isShared_2280_ = v_isSharedCheck_2285_;
goto v_resetjp_2278_;
}
else
{
lean_dec(v_x_2265_);
v___x_2279_ = lean_box(0);
v_isShared_2280_ = v_isSharedCheck_2285_;
goto v_resetjp_2278_;
}
v_resetjp_2278_:
{
lean_object* v___x_2281_; lean_object* v___x_2283_; 
v___x_2281_ = lean_array_set(v_es_2268_, v_j_2272_, v___x_2269_);
lean_dec(v_j_2272_);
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
}
case 1:
{
lean_object* v___x_2288_; uint8_t v_isShared_2289_; uint8_t v_isSharedCheck_2321_; 
lean_inc_ref(v_es_2268_);
v_isSharedCheck_2321_ = !lean_is_exclusive(v_x_2265_);
if (v_isSharedCheck_2321_ == 0)
{
lean_object* v_unused_2322_; 
v_unused_2322_ = lean_ctor_get(v_x_2265_, 0);
lean_dec(v_unused_2322_);
v___x_2288_ = v_x_2265_;
v_isShared_2289_ = v_isSharedCheck_2321_;
goto v_resetjp_2287_;
}
else
{
lean_dec(v_x_2265_);
v___x_2288_ = lean_box(0);
v_isShared_2289_ = v_isSharedCheck_2321_;
goto v_resetjp_2287_;
}
v_resetjp_2287_:
{
lean_object* v_node_2290_; lean_object* v___x_2292_; uint8_t v_isShared_2293_; uint8_t v_isSharedCheck_2320_; 
v_node_2290_ = lean_ctor_get(v_entry_2273_, 0);
v_isSharedCheck_2320_ = !lean_is_exclusive(v_entry_2273_);
if (v_isSharedCheck_2320_ == 0)
{
v___x_2292_ = v_entry_2273_;
v_isShared_2293_ = v_isSharedCheck_2320_;
goto v_resetjp_2291_;
}
else
{
lean_inc(v_node_2290_);
lean_dec(v_entry_2273_);
v___x_2292_ = lean_box(0);
v_isShared_2293_ = v_isSharedCheck_2320_;
goto v_resetjp_2291_;
}
v_resetjp_2291_:
{
size_t v___x_2294_; lean_object* v_entries_2295_; size_t v___x_2296_; lean_object* v_newNode_2297_; lean_object* v___x_2298_; 
v___x_2294_ = ((size_t)5ULL);
v_entries_2295_ = lean_array_set(v_es_2268_, v_j_2272_, v___x_2269_);
v___x_2296_ = lean_usize_shift_right(v_x_2266_, v___x_2294_);
v_newNode_2297_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_node_2290_, v___x_2296_, v_x_2267_);
lean_inc_ref(v_newNode_2297_);
v___x_2298_ = l_Lean_PersistentHashMap_isUnaryNode___redArg(v_newNode_2297_);
if (lean_obj_tag(v___x_2298_) == 0)
{
lean_object* v___x_2300_; 
if (v_isShared_2293_ == 0)
{
lean_ctor_set(v___x_2292_, 0, v_newNode_2297_);
v___x_2300_ = v___x_2292_;
goto v_reusejp_2299_;
}
else
{
lean_object* v_reuseFailAlloc_2305_; 
v_reuseFailAlloc_2305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2305_, 0, v_newNode_2297_);
v___x_2300_ = v_reuseFailAlloc_2305_;
goto v_reusejp_2299_;
}
v_reusejp_2299_:
{
lean_object* v___x_2301_; lean_object* v___x_2303_; 
v___x_2301_ = lean_array_set(v_entries_2295_, v_j_2272_, v___x_2300_);
lean_dec(v_j_2272_);
if (v_isShared_2289_ == 0)
{
lean_ctor_set(v___x_2288_, 0, v___x_2301_);
v___x_2303_ = v___x_2288_;
goto v_reusejp_2302_;
}
else
{
lean_object* v_reuseFailAlloc_2304_; 
v_reuseFailAlloc_2304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2304_, 0, v___x_2301_);
v___x_2303_ = v_reuseFailAlloc_2304_;
goto v_reusejp_2302_;
}
v_reusejp_2302_:
{
return v___x_2303_;
}
}
}
else
{
lean_object* v_val_2306_; lean_object* v_fst_2307_; lean_object* v_snd_2308_; lean_object* v___x_2310_; uint8_t v_isShared_2311_; uint8_t v_isSharedCheck_2319_; 
lean_dec_ref(v_newNode_2297_);
lean_del_object(v___x_2292_);
v_val_2306_ = lean_ctor_get(v___x_2298_, 0);
lean_inc(v_val_2306_);
lean_dec_ref_known(v___x_2298_, 1);
v_fst_2307_ = lean_ctor_get(v_val_2306_, 0);
v_snd_2308_ = lean_ctor_get(v_val_2306_, 1);
v_isSharedCheck_2319_ = !lean_is_exclusive(v_val_2306_);
if (v_isSharedCheck_2319_ == 0)
{
v___x_2310_ = v_val_2306_;
v_isShared_2311_ = v_isSharedCheck_2319_;
goto v_resetjp_2309_;
}
else
{
lean_inc(v_snd_2308_);
lean_inc(v_fst_2307_);
lean_dec(v_val_2306_);
v___x_2310_ = lean_box(0);
v_isShared_2311_ = v_isSharedCheck_2319_;
goto v_resetjp_2309_;
}
v_resetjp_2309_:
{
lean_object* v___x_2313_; 
if (v_isShared_2311_ == 0)
{
v___x_2313_ = v___x_2310_;
goto v_reusejp_2312_;
}
else
{
lean_object* v_reuseFailAlloc_2318_; 
v_reuseFailAlloc_2318_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2318_, 0, v_fst_2307_);
lean_ctor_set(v_reuseFailAlloc_2318_, 1, v_snd_2308_);
v___x_2313_ = v_reuseFailAlloc_2318_;
goto v_reusejp_2312_;
}
v_reusejp_2312_:
{
lean_object* v___x_2314_; lean_object* v___x_2316_; 
v___x_2314_ = lean_array_set(v_entries_2295_, v_j_2272_, v___x_2313_);
lean_dec(v_j_2272_);
if (v_isShared_2289_ == 0)
{
lean_ctor_set(v___x_2288_, 0, v___x_2314_);
v___x_2316_ = v___x_2288_;
goto v_reusejp_2315_;
}
else
{
lean_object* v_reuseFailAlloc_2317_; 
v_reuseFailAlloc_2317_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2317_, 0, v___x_2314_);
v___x_2316_ = v_reuseFailAlloc_2317_;
goto v_reusejp_2315_;
}
v_reusejp_2315_:
{
return v___x_2316_;
}
}
}
}
}
}
}
default: 
{
lean_dec(v_j_2272_);
return v_x_2265_;
}
}
}
else
{
lean_object* v_ks_2323_; lean_object* v_vs_2324_; lean_object* v___x_2326_; uint8_t v_isShared_2327_; uint8_t v_isSharedCheck_2338_; 
v_ks_2323_ = lean_ctor_get(v_x_2265_, 0);
v_vs_2324_ = lean_ctor_get(v_x_2265_, 1);
v_isSharedCheck_2338_ = !lean_is_exclusive(v_x_2265_);
if (v_isSharedCheck_2338_ == 0)
{
v___x_2326_ = v_x_2265_;
v_isShared_2327_ = v_isSharedCheck_2338_;
goto v_resetjp_2325_;
}
else
{
lean_inc(v_vs_2324_);
lean_inc(v_ks_2323_);
lean_dec(v_x_2265_);
v___x_2326_ = lean_box(0);
v_isShared_2327_ = v_isSharedCheck_2338_;
goto v_resetjp_2325_;
}
v_resetjp_2325_:
{
lean_object* v___x_2328_; 
v___x_2328_ = l_Array_finIdxOf_x3f___at___00Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3_spec__5(v_ks_2323_, v_x_2267_);
if (lean_obj_tag(v___x_2328_) == 0)
{
lean_object* v___x_2330_; 
if (v_isShared_2327_ == 0)
{
v___x_2330_ = v___x_2326_;
goto v_reusejp_2329_;
}
else
{
lean_object* v_reuseFailAlloc_2331_; 
v_reuseFailAlloc_2331_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2331_, 0, v_ks_2323_);
lean_ctor_set(v_reuseFailAlloc_2331_, 1, v_vs_2324_);
v___x_2330_ = v_reuseFailAlloc_2331_;
goto v_reusejp_2329_;
}
v_reusejp_2329_:
{
return v___x_2330_;
}
}
else
{
lean_object* v_val_2332_; lean_object* v_keys_x27_2333_; lean_object* v_vals_x27_2334_; lean_object* v___x_2336_; 
v_val_2332_ = lean_ctor_get(v___x_2328_, 0);
lean_inc_n(v_val_2332_, 2);
lean_dec_ref_known(v___x_2328_, 1);
v_keys_x27_2333_ = l_Array_eraseIdx___redArg(v_ks_2323_, v_val_2332_);
v_vals_x27_2334_ = l_Array_eraseIdx___redArg(v_vs_2324_, v_val_2332_);
if (v_isShared_2327_ == 0)
{
lean_ctor_set(v___x_2326_, 1, v_vals_x27_2334_);
lean_ctor_set(v___x_2326_, 0, v_keys_x27_2333_);
v___x_2336_ = v___x_2326_;
goto v_reusejp_2335_;
}
else
{
lean_object* v_reuseFailAlloc_2337_; 
v_reuseFailAlloc_2337_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2337_, 0, v_keys_x27_2333_);
lean_ctor_set(v_reuseFailAlloc_2337_, 1, v_vals_x27_2334_);
v___x_2336_ = v_reuseFailAlloc_2337_;
goto v_reusejp_2335_;
}
v_reusejp_2335_:
{
return v___x_2336_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg___boxed(lean_object* v_x_2339_, lean_object* v_x_2340_, lean_object* v_x_2341_){
_start:
{
size_t v_x_19845__boxed_2342_; lean_object* v_res_2343_; 
v_x_19845__boxed_2342_ = lean_unbox_usize(v_x_2340_);
lean_dec(v_x_2340_);
v_res_2343_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2339_, v_x_19845__boxed_2342_, v_x_2341_);
lean_dec_ref(v_x_2341_);
return v_res_2343_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(lean_object* v_x_2344_, lean_object* v_x_2345_){
_start:
{
size_t v___x_2346_; size_t v___x_2347_; size_t v___x_2348_; uint64_t v___x_2349_; size_t v_h_2350_; lean_object* v___x_2351_; 
v___x_2346_ = lean_ptr_addr(v_x_2345_);
v___x_2347_ = ((size_t)3ULL);
v___x_2348_ = lean_usize_shift_right(v___x_2346_, v___x_2347_);
v___x_2349_ = lean_usize_to_uint64(v___x_2348_);
v_h_2350_ = lean_uint64_to_usize(v___x_2349_);
v___x_2351_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2344_, v_h_2350_, v_x_2345_);
return v___x_2351_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg___boxed(lean_object* v_x_2352_, lean_object* v_x_2353_){
_start:
{
lean_object* v_res_2354_; 
v_res_2354_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_x_2352_, v_x_2353_);
lean_dec_ref(v_x_2353_);
return v_res_2354_;
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(lean_object* v_as_2355_, lean_object* v___y_2356_, lean_object* v___y_2357_, lean_object* v___y_2358_, lean_object* v___y_2359_, lean_object* v___y_2360_, lean_object* v___y_2361_, lean_object* v___y_2362_, lean_object* v___y_2363_, lean_object* v___y_2364_, lean_object* v___y_2365_){
_start:
{
if (lean_obj_tag(v_as_2355_) == 0)
{
lean_object* v___x_2367_; lean_object* v___x_2368_; 
v___x_2367_ = lean_box(0);
v___x_2368_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2367_);
return v___x_2368_;
}
else
{
lean_object* v_head_2369_; lean_object* v_tail_2370_; lean_object* v___x_2371_; 
v_head_2369_ = lean_ctor_get(v_as_2355_, 0);
lean_inc(v_head_2369_);
v_tail_2370_ = lean_ctor_get(v_as_2355_, 1);
lean_inc(v_tail_2370_);
lean_dec_ref_known(v_as_2355_, 2);
v___x_2371_ = l_Lean_Meta_Grind_DelayedTheoremInstance_check(v_head_2369_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_);
if (lean_obj_tag(v___x_2371_) == 0)
{
lean_dec_ref_known(v___x_2371_, 1);
v_as_2355_ = v_tail_2370_;
goto _start;
}
else
{
lean_dec(v_tail_2370_);
return v___x_2371_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3___boxed(lean_object* v_as_2373_, lean_object* v___y_2374_, lean_object* v___y_2375_, lean_object* v___y_2376_, lean_object* v___y_2377_, lean_object* v___y_2378_, lean_object* v___y_2379_, lean_object* v___y_2380_, lean_object* v___y_2381_, lean_object* v___y_2382_, lean_object* v___y_2383_, lean_object* v___y_2384_){
_start:
{
lean_object* v_res_2385_; 
v_res_2385_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(v_as_2373_, v___y_2374_, v___y_2375_, v___y_2376_, v___y_2377_, v___y_2378_, v___y_2379_, v___y_2380_, v___y_2381_, v___y_2382_, v___y_2383_);
lean_dec(v___y_2383_);
lean_dec_ref(v___y_2382_);
lean_dec(v___y_2381_);
lean_dec_ref(v___y_2380_);
lean_dec(v___y_2379_);
lean_dec_ref(v___y_2378_);
lean_dec(v___y_2377_);
lean_dec_ref(v___y_2376_);
lean_dec(v___y_2375_);
lean_dec(v___y_2374_);
return v_res_2385_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(lean_object* v_keys_2386_, lean_object* v_vals_2387_, lean_object* v_i_2388_, lean_object* v_k_2389_){
_start:
{
lean_object* v___x_2390_; uint8_t v___x_2391_; 
v___x_2390_ = lean_array_get_size(v_keys_2386_);
v___x_2391_ = lean_nat_dec_lt(v_i_2388_, v___x_2390_);
if (v___x_2391_ == 0)
{
lean_object* v___x_2392_; 
lean_dec(v_i_2388_);
v___x_2392_ = lean_box(0);
return v___x_2392_;
}
else
{
lean_object* v_k_x27_2393_; size_t v___x_2394_; size_t v___x_2395_; uint8_t v___x_2396_; 
v_k_x27_2393_ = lean_array_fget_borrowed(v_keys_2386_, v_i_2388_);
v___x_2394_ = lean_ptr_addr(v_k_2389_);
v___x_2395_ = lean_ptr_addr(v_k_x27_2393_);
v___x_2396_ = lean_usize_dec_eq(v___x_2394_, v___x_2395_);
if (v___x_2396_ == 0)
{
lean_object* v___x_2397_; lean_object* v___x_2398_; 
v___x_2397_ = lean_unsigned_to_nat(1u);
v___x_2398_ = lean_nat_add(v_i_2388_, v___x_2397_);
lean_dec(v_i_2388_);
v_i_2388_ = v___x_2398_;
goto _start;
}
else
{
lean_object* v___x_2400_; lean_object* v___x_2401_; 
v___x_2400_ = lean_array_fget_borrowed(v_vals_2387_, v_i_2388_);
lean_dec(v_i_2388_);
lean_inc(v___x_2400_);
v___x_2401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2401_, 0, v___x_2400_);
return v___x_2401_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg___boxed(lean_object* v_keys_2402_, lean_object* v_vals_2403_, lean_object* v_i_2404_, lean_object* v_k_2405_){
_start:
{
lean_object* v_res_2406_; 
v_res_2406_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_keys_2402_, v_vals_2403_, v_i_2404_, v_k_2405_);
lean_dec_ref(v_k_2405_);
lean_dec_ref(v_vals_2403_);
lean_dec_ref(v_keys_2402_);
return v_res_2406_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(lean_object* v_x_2407_, size_t v_x_2408_, lean_object* v_x_2409_){
_start:
{
if (lean_obj_tag(v_x_2407_) == 0)
{
lean_object* v_es_2410_; lean_object* v___x_2411_; size_t v___x_2412_; size_t v___x_2413_; lean_object* v_j_2414_; lean_object* v___x_2415_; 
v_es_2410_ = lean_ctor_get(v_x_2407_, 0);
v___x_2411_ = lean_box(2);
v___x_2412_ = ((size_t)31ULL);
v___x_2413_ = lean_usize_land(v_x_2408_, v___x_2412_);
v_j_2414_ = lean_usize_to_nat(v___x_2413_);
v___x_2415_ = lean_array_get_borrowed(v___x_2411_, v_es_2410_, v_j_2414_);
lean_dec(v_j_2414_);
switch(lean_obj_tag(v___x_2415_))
{
case 0:
{
lean_object* v_key_2416_; lean_object* v_val_2417_; size_t v___x_2418_; size_t v___x_2419_; uint8_t v___x_2420_; 
v_key_2416_ = lean_ctor_get(v___x_2415_, 0);
v_val_2417_ = lean_ctor_get(v___x_2415_, 1);
v___x_2418_ = lean_ptr_addr(v_x_2409_);
v___x_2419_ = lean_ptr_addr(v_key_2416_);
v___x_2420_ = lean_usize_dec_eq(v___x_2418_, v___x_2419_);
if (v___x_2420_ == 0)
{
lean_object* v___x_2421_; 
v___x_2421_ = lean_box(0);
return v___x_2421_;
}
else
{
lean_object* v___x_2422_; 
lean_inc(v_val_2417_);
v___x_2422_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2422_, 0, v_val_2417_);
return v___x_2422_;
}
}
case 1:
{
lean_object* v_node_2423_; size_t v___x_2424_; size_t v___x_2425_; 
v_node_2423_ = lean_ctor_get(v___x_2415_, 0);
v___x_2424_ = ((size_t)5ULL);
v___x_2425_ = lean_usize_shift_right(v_x_2408_, v___x_2424_);
v_x_2407_ = v_node_2423_;
v_x_2408_ = v___x_2425_;
goto _start;
}
default: 
{
lean_object* v___x_2427_; 
v___x_2427_ = lean_box(0);
return v___x_2427_;
}
}
}
else
{
lean_object* v_ks_2428_; lean_object* v_vs_2429_; lean_object* v___x_2430_; lean_object* v___x_2431_; 
v_ks_2428_ = lean_ctor_get(v_x_2407_, 0);
v_vs_2429_ = lean_ctor_get(v_x_2407_, 1);
v___x_2430_ = lean_unsigned_to_nat(0u);
v___x_2431_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_ks_2428_, v_vs_2429_, v___x_2430_, v_x_2409_);
return v___x_2431_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg___boxed(lean_object* v_x_2432_, lean_object* v_x_2433_, lean_object* v_x_2434_){
_start:
{
size_t v_x_20070__boxed_2435_; lean_object* v_res_2436_; 
v_x_20070__boxed_2435_ = lean_unbox_usize(v_x_2433_);
lean_dec(v_x_2433_);
v_res_2436_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2432_, v_x_20070__boxed_2435_, v_x_2434_);
lean_dec_ref(v_x_2434_);
lean_dec_ref(v_x_2432_);
return v_res_2436_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(lean_object* v_x_2437_, lean_object* v_x_2438_){
_start:
{
size_t v___x_2439_; size_t v___x_2440_; size_t v___x_2441_; uint64_t v___x_2442_; size_t v___x_2443_; lean_object* v___x_2444_; 
v___x_2439_ = lean_ptr_addr(v_x_2438_);
v___x_2440_ = ((size_t)3ULL);
v___x_2441_ = lean_usize_shift_right(v___x_2439_, v___x_2440_);
v___x_2442_ = lean_usize_to_uint64(v___x_2441_);
v___x_2443_ = lean_uint64_to_usize(v___x_2442_);
v___x_2444_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2437_, v___x_2443_, v_x_2438_);
return v___x_2444_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg___boxed(lean_object* v_x_2445_, lean_object* v_x_2446_){
_start:
{
lean_object* v_res_2447_; 
v_res_2447_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_x_2445_, v_x_2446_);
lean_dec_ref(v_x_2446_);
lean_dec_ref(v_x_2445_);
return v_res_2447_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(lean_object* v_as_x27_2448_, lean_object* v_b_2449_, lean_object* v___y_2450_, lean_object* v___y_2451_, lean_object* v___y_2452_, lean_object* v___y_2453_, lean_object* v___y_2454_, lean_object* v___y_2455_, lean_object* v___y_2456_, lean_object* v___y_2457_, lean_object* v___y_2458_, lean_object* v___y_2459_){
_start:
{
if (lean_obj_tag(v_as_x27_2448_) == 0)
{
lean_object* v___x_2461_; 
v___x_2461_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2461_, 0, v_b_2449_);
return v___x_2461_;
}
else
{
lean_object* v_head_2462_; lean_object* v_tail_2463_; lean_object* v___x_2464_; lean_object* v___x_2465_; lean_object* v_toGoalState_2466_; lean_object* v_ematch_2467_; lean_object* v_delayedThmInsts_2468_; lean_object* v___x_2469_; 
v_head_2462_ = lean_ctor_get(v_as_x27_2448_, 0);
v_tail_2463_ = lean_ctor_get(v_as_x27_2448_, 1);
v___x_2464_ = lean_box(0);
v___x_2465_ = lean_st_ref_get(v___y_2450_);
v_toGoalState_2466_ = lean_ctor_get(v___x_2465_, 0);
lean_inc_ref(v_toGoalState_2466_);
lean_dec(v___x_2465_);
v_ematch_2467_ = lean_ctor_get(v_toGoalState_2466_, 14);
lean_inc_ref(v_ematch_2467_);
lean_dec_ref(v_toGoalState_2466_);
v_delayedThmInsts_2468_ = lean_ctor_get(v_ematch_2467_, 10);
lean_inc_ref(v_delayedThmInsts_2468_);
lean_dec_ref(v_ematch_2467_);
v___x_2469_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_delayedThmInsts_2468_, v_head_2462_);
lean_dec_ref(v_delayedThmInsts_2468_);
if (lean_obj_tag(v___x_2469_) == 1)
{
lean_object* v_val_2470_; lean_object* v___x_2471_; lean_object* v_toGoalState_2472_; lean_object* v_ematch_2473_; lean_object* v_mvarId_2474_; lean_object* v___x_2476_; uint8_t v_isShared_2477_; uint8_t v_isSharedCheck_2534_; 
v_val_2470_ = lean_ctor_get(v___x_2469_, 0);
lean_inc(v_val_2470_);
lean_dec_ref_known(v___x_2469_, 1);
v___x_2471_ = lean_st_ref_take(v___y_2450_);
v_toGoalState_2472_ = lean_ctor_get(v___x_2471_, 0);
lean_inc_ref(v_toGoalState_2472_);
v_ematch_2473_ = lean_ctor_get(v_toGoalState_2472_, 14);
lean_inc_ref(v_ematch_2473_);
v_mvarId_2474_ = lean_ctor_get(v___x_2471_, 1);
v_isSharedCheck_2534_ = !lean_is_exclusive(v___x_2471_);
if (v_isSharedCheck_2534_ == 0)
{
lean_object* v_unused_2535_; 
v_unused_2535_ = lean_ctor_get(v___x_2471_, 0);
lean_dec(v_unused_2535_);
v___x_2476_ = v___x_2471_;
v_isShared_2477_ = v_isSharedCheck_2534_;
goto v_resetjp_2475_;
}
else
{
lean_inc(v_mvarId_2474_);
lean_dec(v___x_2471_);
v___x_2476_ = lean_box(0);
v_isShared_2477_ = v_isSharedCheck_2534_;
goto v_resetjp_2475_;
}
v_resetjp_2475_:
{
lean_object* v_nextDeclIdx_2478_; lean_object* v_enodeMap_2479_; lean_object* v_exprs_2480_; lean_object* v_parents_2481_; lean_object* v_congrTable_2482_; lean_object* v_appMap_2483_; lean_object* v_indicesFound_2484_; lean_object* v_toProcess_2485_; lean_object* v_internalizing_2486_; uint8_t v_inconsistent_2487_; lean_object* v_nextIdx_2488_; lean_object* v_newRawFacts_2489_; lean_object* v_facts_2490_; lean_object* v_extThms_2491_; lean_object* v_numExtInstances_2492_; lean_object* v_inj_2493_; lean_object* v_split_2494_; lean_object* v_clean_2495_; lean_object* v_sstates_2496_; lean_object* v_goalStack_2497_; uint64_t v_introBase_2498_; lean_object* v_numIntros_2499_; lean_object* v_relevance_2500_; lean_object* v___x_2502_; uint8_t v_isShared_2503_; uint8_t v_isSharedCheck_2532_; 
v_nextDeclIdx_2478_ = lean_ctor_get(v_toGoalState_2472_, 0);
v_enodeMap_2479_ = lean_ctor_get(v_toGoalState_2472_, 1);
v_exprs_2480_ = lean_ctor_get(v_toGoalState_2472_, 2);
v_parents_2481_ = lean_ctor_get(v_toGoalState_2472_, 3);
v_congrTable_2482_ = lean_ctor_get(v_toGoalState_2472_, 4);
v_appMap_2483_ = lean_ctor_get(v_toGoalState_2472_, 5);
v_indicesFound_2484_ = lean_ctor_get(v_toGoalState_2472_, 6);
v_toProcess_2485_ = lean_ctor_get(v_toGoalState_2472_, 7);
v_internalizing_2486_ = lean_ctor_get(v_toGoalState_2472_, 8);
v_inconsistent_2487_ = lean_ctor_get_uint8(v_toGoalState_2472_, sizeof(void*)*22 + 8);
v_nextIdx_2488_ = lean_ctor_get(v_toGoalState_2472_, 9);
v_newRawFacts_2489_ = lean_ctor_get(v_toGoalState_2472_, 10);
v_facts_2490_ = lean_ctor_get(v_toGoalState_2472_, 11);
v_extThms_2491_ = lean_ctor_get(v_toGoalState_2472_, 12);
v_numExtInstances_2492_ = lean_ctor_get(v_toGoalState_2472_, 13);
v_inj_2493_ = lean_ctor_get(v_toGoalState_2472_, 15);
v_split_2494_ = lean_ctor_get(v_toGoalState_2472_, 16);
v_clean_2495_ = lean_ctor_get(v_toGoalState_2472_, 17);
v_sstates_2496_ = lean_ctor_get(v_toGoalState_2472_, 18);
v_goalStack_2497_ = lean_ctor_get(v_toGoalState_2472_, 19);
v_introBase_2498_ = lean_ctor_get_uint64(v_toGoalState_2472_, sizeof(void*)*22);
v_numIntros_2499_ = lean_ctor_get(v_toGoalState_2472_, 20);
v_relevance_2500_ = lean_ctor_get(v_toGoalState_2472_, 21);
v_isSharedCheck_2532_ = !lean_is_exclusive(v_toGoalState_2472_);
if (v_isSharedCheck_2532_ == 0)
{
lean_object* v_unused_2533_; 
v_unused_2533_ = lean_ctor_get(v_toGoalState_2472_, 14);
lean_dec(v_unused_2533_);
v___x_2502_ = v_toGoalState_2472_;
v_isShared_2503_ = v_isSharedCheck_2532_;
goto v_resetjp_2501_;
}
else
{
lean_inc(v_relevance_2500_);
lean_inc(v_numIntros_2499_);
lean_inc(v_goalStack_2497_);
lean_inc(v_sstates_2496_);
lean_inc(v_clean_2495_);
lean_inc(v_split_2494_);
lean_inc(v_inj_2493_);
lean_inc(v_numExtInstances_2492_);
lean_inc(v_extThms_2491_);
lean_inc(v_facts_2490_);
lean_inc(v_newRawFacts_2489_);
lean_inc(v_nextIdx_2488_);
lean_inc(v_internalizing_2486_);
lean_inc(v_toProcess_2485_);
lean_inc(v_indicesFound_2484_);
lean_inc(v_appMap_2483_);
lean_inc(v_congrTable_2482_);
lean_inc(v_parents_2481_);
lean_inc(v_exprs_2480_);
lean_inc(v_enodeMap_2479_);
lean_inc(v_nextDeclIdx_2478_);
lean_dec(v_toGoalState_2472_);
v___x_2502_ = lean_box(0);
v_isShared_2503_ = v_isSharedCheck_2532_;
goto v_resetjp_2501_;
}
v_resetjp_2501_:
{
lean_object* v_thmMap_2504_; lean_object* v_gmt_2505_; lean_object* v_thms_2506_; lean_object* v_newThms_2507_; lean_object* v_numInstances_2508_; lean_object* v_numDelayedInstances_2509_; lean_object* v_num_2510_; lean_object* v_preInstances_2511_; lean_object* v_nextThmIdx_2512_; lean_object* v_matchEqNames_2513_; lean_object* v_delayedThmInsts_2514_; lean_object* v___x_2516_; uint8_t v_isShared_2517_; uint8_t v_isSharedCheck_2531_; 
v_thmMap_2504_ = lean_ctor_get(v_ematch_2473_, 0);
v_gmt_2505_ = lean_ctor_get(v_ematch_2473_, 1);
v_thms_2506_ = lean_ctor_get(v_ematch_2473_, 2);
v_newThms_2507_ = lean_ctor_get(v_ematch_2473_, 3);
v_numInstances_2508_ = lean_ctor_get(v_ematch_2473_, 4);
v_numDelayedInstances_2509_ = lean_ctor_get(v_ematch_2473_, 5);
v_num_2510_ = lean_ctor_get(v_ematch_2473_, 6);
v_preInstances_2511_ = lean_ctor_get(v_ematch_2473_, 7);
v_nextThmIdx_2512_ = lean_ctor_get(v_ematch_2473_, 8);
v_matchEqNames_2513_ = lean_ctor_get(v_ematch_2473_, 9);
v_delayedThmInsts_2514_ = lean_ctor_get(v_ematch_2473_, 10);
v_isSharedCheck_2531_ = !lean_is_exclusive(v_ematch_2473_);
if (v_isSharedCheck_2531_ == 0)
{
v___x_2516_ = v_ematch_2473_;
v_isShared_2517_ = v_isSharedCheck_2531_;
goto v_resetjp_2515_;
}
else
{
lean_inc(v_delayedThmInsts_2514_);
lean_inc(v_matchEqNames_2513_);
lean_inc(v_nextThmIdx_2512_);
lean_inc(v_preInstances_2511_);
lean_inc(v_num_2510_);
lean_inc(v_numDelayedInstances_2509_);
lean_inc(v_numInstances_2508_);
lean_inc(v_newThms_2507_);
lean_inc(v_thms_2506_);
lean_inc(v_gmt_2505_);
lean_inc(v_thmMap_2504_);
lean_dec(v_ematch_2473_);
v___x_2516_ = lean_box(0);
v_isShared_2517_ = v_isSharedCheck_2531_;
goto v_resetjp_2515_;
}
v_resetjp_2515_:
{
lean_object* v___x_2518_; lean_object* v___x_2520_; 
v___x_2518_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_delayedThmInsts_2514_, v_head_2462_);
if (v_isShared_2517_ == 0)
{
lean_ctor_set(v___x_2516_, 10, v___x_2518_);
v___x_2520_ = v___x_2516_;
goto v_reusejp_2519_;
}
else
{
lean_object* v_reuseFailAlloc_2530_; 
v_reuseFailAlloc_2530_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2530_, 0, v_thmMap_2504_);
lean_ctor_set(v_reuseFailAlloc_2530_, 1, v_gmt_2505_);
lean_ctor_set(v_reuseFailAlloc_2530_, 2, v_thms_2506_);
lean_ctor_set(v_reuseFailAlloc_2530_, 3, v_newThms_2507_);
lean_ctor_set(v_reuseFailAlloc_2530_, 4, v_numInstances_2508_);
lean_ctor_set(v_reuseFailAlloc_2530_, 5, v_numDelayedInstances_2509_);
lean_ctor_set(v_reuseFailAlloc_2530_, 6, v_num_2510_);
lean_ctor_set(v_reuseFailAlloc_2530_, 7, v_preInstances_2511_);
lean_ctor_set(v_reuseFailAlloc_2530_, 8, v_nextThmIdx_2512_);
lean_ctor_set(v_reuseFailAlloc_2530_, 9, v_matchEqNames_2513_);
lean_ctor_set(v_reuseFailAlloc_2530_, 10, v___x_2518_);
v___x_2520_ = v_reuseFailAlloc_2530_;
goto v_reusejp_2519_;
}
v_reusejp_2519_:
{
lean_object* v___x_2522_; 
if (v_isShared_2503_ == 0)
{
lean_ctor_set(v___x_2502_, 14, v___x_2520_);
v___x_2522_ = v___x_2502_;
goto v_reusejp_2521_;
}
else
{
lean_object* v_reuseFailAlloc_2529_; 
v_reuseFailAlloc_2529_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_2529_, 0, v_nextDeclIdx_2478_);
lean_ctor_set(v_reuseFailAlloc_2529_, 1, v_enodeMap_2479_);
lean_ctor_set(v_reuseFailAlloc_2529_, 2, v_exprs_2480_);
lean_ctor_set(v_reuseFailAlloc_2529_, 3, v_parents_2481_);
lean_ctor_set(v_reuseFailAlloc_2529_, 4, v_congrTable_2482_);
lean_ctor_set(v_reuseFailAlloc_2529_, 5, v_appMap_2483_);
lean_ctor_set(v_reuseFailAlloc_2529_, 6, v_indicesFound_2484_);
lean_ctor_set(v_reuseFailAlloc_2529_, 7, v_toProcess_2485_);
lean_ctor_set(v_reuseFailAlloc_2529_, 8, v_internalizing_2486_);
lean_ctor_set(v_reuseFailAlloc_2529_, 9, v_nextIdx_2488_);
lean_ctor_set(v_reuseFailAlloc_2529_, 10, v_newRawFacts_2489_);
lean_ctor_set(v_reuseFailAlloc_2529_, 11, v_facts_2490_);
lean_ctor_set(v_reuseFailAlloc_2529_, 12, v_extThms_2491_);
lean_ctor_set(v_reuseFailAlloc_2529_, 13, v_numExtInstances_2492_);
lean_ctor_set(v_reuseFailAlloc_2529_, 14, v___x_2520_);
lean_ctor_set(v_reuseFailAlloc_2529_, 15, v_inj_2493_);
lean_ctor_set(v_reuseFailAlloc_2529_, 16, v_split_2494_);
lean_ctor_set(v_reuseFailAlloc_2529_, 17, v_clean_2495_);
lean_ctor_set(v_reuseFailAlloc_2529_, 18, v_sstates_2496_);
lean_ctor_set(v_reuseFailAlloc_2529_, 19, v_goalStack_2497_);
lean_ctor_set(v_reuseFailAlloc_2529_, 20, v_numIntros_2499_);
lean_ctor_set(v_reuseFailAlloc_2529_, 21, v_relevance_2500_);
lean_ctor_set_uint8(v_reuseFailAlloc_2529_, sizeof(void*)*22 + 8, v_inconsistent_2487_);
lean_ctor_set_uint64(v_reuseFailAlloc_2529_, sizeof(void*)*22, v_introBase_2498_);
v___x_2522_ = v_reuseFailAlloc_2529_;
goto v_reusejp_2521_;
}
v_reusejp_2521_:
{
lean_object* v___x_2524_; 
if (v_isShared_2477_ == 0)
{
lean_ctor_set(v___x_2476_, 0, v___x_2522_);
v___x_2524_ = v___x_2476_;
goto v_reusejp_2523_;
}
else
{
lean_object* v_reuseFailAlloc_2528_; 
v_reuseFailAlloc_2528_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2528_, 0, v___x_2522_);
lean_ctor_set(v_reuseFailAlloc_2528_, 1, v_mvarId_2474_);
v___x_2524_ = v_reuseFailAlloc_2528_;
goto v_reusejp_2523_;
}
v_reusejp_2523_:
{
lean_object* v___x_2525_; lean_object* v___x_2526_; 
v___x_2525_ = lean_st_ref_put(v___y_2450_, v___x_2524_);
v___x_2526_ = l_List_forM___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__3(v_val_2470_, v___y_2450_, v___y_2451_, v___y_2452_, v___y_2453_, v___y_2454_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_, v___y_2459_);
if (lean_obj_tag(v___x_2526_) == 0)
{
lean_dec_ref_known(v___x_2526_, 1);
v_as_x27_2448_ = v_tail_2463_;
v_b_2449_ = v___x_2464_;
goto _start;
}
else
{
return v___x_2526_;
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
lean_dec(v___x_2469_);
v_as_x27_2448_ = v_tail_2463_;
v_b_2449_ = v___x_2464_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg___boxed(lean_object* v_as_x27_2537_, lean_object* v_b_2538_, lean_object* v___y_2539_, lean_object* v___y_2540_, lean_object* v___y_2541_, lean_object* v___y_2542_, lean_object* v___y_2543_, lean_object* v___y_2544_, lean_object* v___y_2545_, lean_object* v___y_2546_, lean_object* v___y_2547_, lean_object* v___y_2548_, lean_object* v___y_2549_){
_start:
{
lean_object* v_res_2550_; 
v_res_2550_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_as_x27_2537_, v_b_2538_, v___y_2539_, v___y_2540_, v___y_2541_, v___y_2542_, v___y_2543_, v___y_2544_, v___y_2545_, v___y_2546_, v___y_2547_, v___y_2548_);
lean_dec(v___y_2548_);
lean_dec_ref(v___y_2547_);
lean_dec(v___y_2546_);
lean_dec_ref(v___y_2545_);
lean_dec(v___y_2544_);
lean_dec_ref(v___y_2543_);
lean_dec(v___y_2542_);
lean_dec_ref(v___y_2541_);
lean_dec(v___y_2540_);
lean_dec(v___y_2539_);
lean_dec(v_as_x27_2537_);
return v_res_2550_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(lean_object* v_toPropagateDown_2551_, lean_object* v_a_2552_, lean_object* v_a_2553_, lean_object* v_a_2554_, lean_object* v_a_2555_, lean_object* v_a_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_){
_start:
{
lean_object* v___x_2563_; 
v___x_2563_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_2552_);
if (lean_obj_tag(v___x_2563_) == 0)
{
lean_object* v_a_2564_; lean_object* v___x_2566_; uint8_t v_isShared_2567_; uint8_t v_isSharedCheck_2592_; 
v_a_2564_ = lean_ctor_get(v___x_2563_, 0);
v_isSharedCheck_2592_ = !lean_is_exclusive(v___x_2563_);
if (v_isSharedCheck_2592_ == 0)
{
v___x_2566_ = v___x_2563_;
v_isShared_2567_ = v_isSharedCheck_2592_;
goto v_resetjp_2565_;
}
else
{
lean_inc(v_a_2564_);
lean_dec(v___x_2563_);
v___x_2566_ = lean_box(0);
v_isShared_2567_ = v_isSharedCheck_2592_;
goto v_resetjp_2565_;
}
v_resetjp_2565_:
{
uint8_t v___x_2568_; 
v___x_2568_ = lean_unbox(v_a_2564_);
lean_dec(v_a_2564_);
if (v___x_2568_ == 0)
{
lean_object* v___x_2569_; lean_object* v_toGoalState_2570_; lean_object* v_ematch_2571_; lean_object* v_delayedThmInsts_2572_; uint8_t v___x_2573_; 
v___x_2569_ = lean_st_ref_get(v_a_2552_);
v_toGoalState_2570_ = lean_ctor_get(v___x_2569_, 0);
lean_inc_ref(v_toGoalState_2570_);
lean_dec(v___x_2569_);
v_ematch_2571_ = lean_ctor_get(v_toGoalState_2570_, 14);
lean_inc_ref(v_ematch_2571_);
lean_dec_ref(v_toGoalState_2570_);
v_delayedThmInsts_2572_ = lean_ctor_get(v_ematch_2571_, 10);
lean_inc_ref(v_delayedThmInsts_2572_);
lean_dec_ref(v_ematch_2571_);
v___x_2573_ = l_Lean_PersistentHashMap_Node_isEmpty___redArg(v_delayedThmInsts_2572_);
lean_dec_ref(v_delayedThmInsts_2572_);
if (v___x_2573_ == 0)
{
lean_object* v___x_2574_; lean_object* v___x_2575_; 
lean_del_object(v___x_2566_);
v___x_2574_ = lean_box(0);
v___x_2575_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_toPropagateDown_2551_, v___x_2574_, v_a_2552_, v_a_2553_, v_a_2554_, v_a_2555_, v_a_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_);
if (lean_obj_tag(v___x_2575_) == 0)
{
lean_object* v___x_2577_; uint8_t v_isShared_2578_; uint8_t v_isSharedCheck_2582_; 
v_isSharedCheck_2582_ = !lean_is_exclusive(v___x_2575_);
if (v_isSharedCheck_2582_ == 0)
{
lean_object* v_unused_2583_; 
v_unused_2583_ = lean_ctor_get(v___x_2575_, 0);
lean_dec(v_unused_2583_);
v___x_2577_ = v___x_2575_;
v_isShared_2578_ = v_isSharedCheck_2582_;
goto v_resetjp_2576_;
}
else
{
lean_dec(v___x_2575_);
v___x_2577_ = lean_box(0);
v_isShared_2578_ = v_isSharedCheck_2582_;
goto v_resetjp_2576_;
}
v_resetjp_2576_:
{
lean_object* v___x_2580_; 
if (v_isShared_2578_ == 0)
{
lean_ctor_set(v___x_2577_, 0, v___x_2574_);
v___x_2580_ = v___x_2577_;
goto v_reusejp_2579_;
}
else
{
lean_object* v_reuseFailAlloc_2581_; 
v_reuseFailAlloc_2581_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2581_, 0, v___x_2574_);
v___x_2580_ = v_reuseFailAlloc_2581_;
goto v_reusejp_2579_;
}
v_reusejp_2579_:
{
return v___x_2580_;
}
}
}
else
{
return v___x_2575_;
}
}
else
{
lean_object* v___x_2584_; lean_object* v___x_2586_; 
v___x_2584_ = lean_box(0);
if (v_isShared_2567_ == 0)
{
lean_ctor_set(v___x_2566_, 0, v___x_2584_);
v___x_2586_ = v___x_2566_;
goto v_reusejp_2585_;
}
else
{
lean_object* v_reuseFailAlloc_2587_; 
v_reuseFailAlloc_2587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2587_, 0, v___x_2584_);
v___x_2586_ = v_reuseFailAlloc_2587_;
goto v_reusejp_2585_;
}
v_reusejp_2585_:
{
return v___x_2586_;
}
}
}
else
{
lean_object* v___x_2588_; lean_object* v___x_2590_; 
v___x_2588_ = lean_box(0);
if (v_isShared_2567_ == 0)
{
lean_ctor_set(v___x_2566_, 0, v___x_2588_);
v___x_2590_ = v___x_2566_;
goto v_reusejp_2589_;
}
else
{
lean_object* v_reuseFailAlloc_2591_; 
v_reuseFailAlloc_2591_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2591_, 0, v___x_2588_);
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
else
{
lean_object* v_a_2593_; lean_object* v___x_2595_; uint8_t v_isShared_2596_; uint8_t v_isSharedCheck_2600_; 
v_a_2593_ = lean_ctor_get(v___x_2563_, 0);
v_isSharedCheck_2600_ = !lean_is_exclusive(v___x_2563_);
if (v_isSharedCheck_2600_ == 0)
{
v___x_2595_ = v___x_2563_;
v_isShared_2596_ = v_isSharedCheck_2600_;
goto v_resetjp_2594_;
}
else
{
lean_inc(v_a_2593_);
lean_dec(v___x_2563_);
v___x_2595_ = lean_box(0);
v_isShared_2596_ = v_isSharedCheck_2600_;
goto v_resetjp_2594_;
}
v_resetjp_2594_:
{
lean_object* v___x_2598_; 
if (v_isShared_2596_ == 0)
{
v___x_2598_ = v___x_2595_;
goto v_reusejp_2597_;
}
else
{
lean_object* v_reuseFailAlloc_2599_; 
v_reuseFailAlloc_2599_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2599_, 0, v_a_2593_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts___boxed(lean_object* v_toPropagateDown_2601_, lean_object* v_a_2602_, lean_object* v_a_2603_, lean_object* v_a_2604_, lean_object* v_a_2605_, lean_object* v_a_2606_, lean_object* v_a_2607_, lean_object* v_a_2608_, lean_object* v_a_2609_, lean_object* v_a_2610_, lean_object* v_a_2611_, lean_object* v_a_2612_){
_start:
{
lean_object* v_res_2613_; 
v_res_2613_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(v_toPropagateDown_2601_, v_a_2602_, v_a_2603_, v_a_2604_, v_a_2605_, v_a_2606_, v_a_2607_, v_a_2608_, v_a_2609_, v_a_2610_, v_a_2611_);
lean_dec(v_a_2611_);
lean_dec_ref(v_a_2610_);
lean_dec(v_a_2609_);
lean_dec_ref(v_a_2608_);
lean_dec(v_a_2607_);
lean_dec_ref(v_a_2606_);
lean_dec(v_a_2605_);
lean_dec_ref(v_a_2604_);
lean_dec(v_a_2603_);
lean_dec(v_a_2602_);
lean_dec(v_toPropagateDown_2601_);
return v_res_2613_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1(lean_object* v_00_u03b2_2614_, lean_object* v_x_2615_, lean_object* v_x_2616_){
_start:
{
lean_object* v___x_2617_; 
v___x_2617_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___redArg(v_x_2615_, v_x_2616_);
return v___x_2617_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1___boxed(lean_object* v_00_u03b2_2618_, lean_object* v_x_2619_, lean_object* v_x_2620_){
_start:
{
lean_object* v_res_2621_; 
v_res_2621_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1(v_00_u03b2_2618_, v_x_2619_, v_x_2620_);
lean_dec_ref(v_x_2620_);
lean_dec_ref(v_x_2619_);
return v_res_2621_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2(lean_object* v_00_u03b2_2622_, lean_object* v_x_2623_, lean_object* v_x_2624_){
_start:
{
lean_object* v___x_2625_; 
v___x_2625_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___redArg(v_x_2623_, v_x_2624_);
return v___x_2625_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2___boxed(lean_object* v_00_u03b2_2626_, lean_object* v_x_2627_, lean_object* v_x_2628_){
_start:
{
lean_object* v_res_2629_; 
v_res_2629_ = l_Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2(v_00_u03b2_2626_, v_x_2627_, v_x_2628_);
lean_dec_ref(v_x_2628_);
return v_res_2629_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4(lean_object* v_as_2630_, lean_object* v_as_x27_2631_, lean_object* v_b_2632_, lean_object* v_a_2633_, lean_object* v___y_2634_, lean_object* v___y_2635_, lean_object* v___y_2636_, lean_object* v___y_2637_, lean_object* v___y_2638_, lean_object* v___y_2639_, lean_object* v___y_2640_, lean_object* v___y_2641_, lean_object* v___y_2642_, lean_object* v___y_2643_){
_start:
{
lean_object* v___x_2645_; 
v___x_2645_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___redArg(v_as_x27_2631_, v_b_2632_, v___y_2634_, v___y_2635_, v___y_2636_, v___y_2637_, v___y_2638_, v___y_2639_, v___y_2640_, v___y_2641_, v___y_2642_, v___y_2643_);
return v___x_2645_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4___boxed(lean_object* v_as_2646_, lean_object* v_as_x27_2647_, lean_object* v_b_2648_, lean_object* v_a_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_, lean_object* v___y_2655_, lean_object* v___y_2656_, lean_object* v___y_2657_, lean_object* v___y_2658_, lean_object* v___y_2659_, lean_object* v___y_2660_){
_start:
{
lean_object* v_res_2661_; 
v_res_2661_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__4(v_as_2646_, v_as_x27_2647_, v_b_2648_, v_a_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_, v___y_2655_, v___y_2656_, v___y_2657_, v___y_2658_, v___y_2659_);
lean_dec(v___y_2659_);
lean_dec_ref(v___y_2658_);
lean_dec(v___y_2657_);
lean_dec_ref(v___y_2656_);
lean_dec(v___y_2655_);
lean_dec_ref(v___y_2654_);
lean_dec(v___y_2653_);
lean_dec_ref(v___y_2652_);
lean_dec(v___y_2651_);
lean_dec(v___y_2650_);
lean_dec(v_as_x27_2647_);
lean_dec(v_as_2646_);
return v_res_2661_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1(lean_object* v_00_u03b2_2662_, lean_object* v_x_2663_, size_t v_x_2664_, lean_object* v_x_2665_){
_start:
{
lean_object* v___x_2666_; 
v___x_2666_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___redArg(v_x_2663_, v_x_2664_, v_x_2665_);
return v___x_2666_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2667_, lean_object* v_x_2668_, lean_object* v_x_2669_, lean_object* v_x_2670_){
_start:
{
size_t v_x_20375__boxed_2671_; lean_object* v_res_2672_; 
v_x_20375__boxed_2671_ = lean_unbox_usize(v_x_2669_);
lean_dec(v_x_2669_);
v_res_2672_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1(v_00_u03b2_2667_, v_x_2668_, v_x_20375__boxed_2671_, v_x_2670_);
lean_dec_ref(v_x_2670_);
lean_dec_ref(v_x_2668_);
return v_res_2672_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3(lean_object* v_00_u03b2_2673_, lean_object* v_x_2674_, size_t v_x_2675_, lean_object* v_x_2676_){
_start:
{
lean_object* v___x_2677_; 
v___x_2677_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___redArg(v_x_2674_, v_x_2675_, v_x_2676_);
return v___x_2677_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3___boxed(lean_object* v_00_u03b2_2678_, lean_object* v_x_2679_, lean_object* v_x_2680_, lean_object* v_x_2681_){
_start:
{
size_t v_x_20386__boxed_2682_; lean_object* v_res_2683_; 
v_x_20386__boxed_2682_ = lean_unbox_usize(v_x_2680_);
lean_dec(v_x_2680_);
v_res_2683_ = l_Lean_PersistentHashMap_eraseAux___at___00Lean_PersistentHashMap_erase___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__2_spec__3(v_00_u03b2_2678_, v_x_2679_, v_x_20386__boxed_2682_, v_x_2681_);
lean_dec_ref(v_x_2681_);
return v_res_2683_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2(lean_object* v_00_u03b2_2684_, lean_object* v_keys_2685_, lean_object* v_vals_2686_, lean_object* v_heq_2687_, lean_object* v_i_2688_, lean_object* v_k_2689_){
_start:
{
lean_object* v___x_2690_; 
v___x_2690_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___redArg(v_keys_2685_, v_vals_2686_, v_i_2688_, v_k_2689_);
return v___x_2690_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2___boxed(lean_object* v_00_u03b2_2691_, lean_object* v_keys_2692_, lean_object* v_vals_2693_, lean_object* v_heq_2694_, lean_object* v_i_2695_, lean_object* v_k_2696_){
_start:
{
lean_object* v_res_2697_; 
v_res_2697_ = l_Lean_PersistentHashMap_findAtAux___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts_spec__1_spec__1_spec__2(v_00_u03b2_2691_, v_keys_2692_, v_vals_2693_, v_heq_2694_, v_i_2695_, v_k_2696_);
lean_dec_ref(v_k_2696_);
lean_dec_ref(v_vals_2693_);
lean_dec_ref(v_keys_2692_);
return v_res_2697_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(lean_object* v___x_2698_, lean_object* v_keys_2699_, lean_object* v_vals_2700_, lean_object* v_i_2701_, lean_object* v_k_2702_){
_start:
{
lean_object* v___x_2703_; uint8_t v___x_2704_; 
v___x_2703_ = lean_array_get_size(v_keys_2699_);
v___x_2704_ = lean_nat_dec_lt(v_i_2701_, v___x_2703_);
if (v___x_2704_ == 0)
{
lean_object* v___x_2705_; 
lean_dec_ref(v_k_2702_);
lean_dec(v_i_2701_);
v___x_2705_ = lean_box(0);
return v___x_2705_;
}
else
{
lean_object* v_k_x27_2706_; uint8_t v___x_2707_; 
v_k_x27_2706_ = lean_array_fget_borrowed(v_keys_2699_, v_i_2701_);
lean_inc(v_k_x27_2706_);
lean_inc_ref(v_k_2702_);
v___x_2707_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2698_, v_k_2702_, v_k_x27_2706_);
if (v___x_2707_ == 0)
{
lean_object* v___x_2708_; lean_object* v___x_2709_; 
v___x_2708_ = lean_unsigned_to_nat(1u);
v___x_2709_ = lean_nat_add(v_i_2701_, v___x_2708_);
lean_dec(v_i_2701_);
v_i_2701_ = v___x_2709_;
goto _start;
}
else
{
lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; 
lean_dec_ref(v_k_2702_);
v___x_2711_ = lean_array_fget_borrowed(v_vals_2700_, v_i_2701_);
lean_dec(v_i_2701_);
lean_inc(v___x_2711_);
lean_inc(v_k_x27_2706_);
v___x_2712_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2712_, 0, v_k_x27_2706_);
lean_ctor_set(v___x_2712_, 1, v___x_2711_);
v___x_2713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2713_, 0, v___x_2712_);
return v___x_2713_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v___x_2714_, lean_object* v_keys_2715_, lean_object* v_vals_2716_, lean_object* v_i_2717_, lean_object* v_k_2718_){
_start:
{
lean_object* v_res_2719_; 
v_res_2719_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_2714_, v_keys_2715_, v_vals_2716_, v_i_2717_, v_k_2718_);
lean_dec_ref(v_vals_2716_);
lean_dec_ref(v_keys_2715_);
lean_dec_ref(v___x_2714_);
return v_res_2719_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(lean_object* v___x_2720_, lean_object* v_x_2721_, size_t v_x_2722_, lean_object* v_x_2723_){
_start:
{
if (lean_obj_tag(v_x_2721_) == 0)
{
lean_object* v_es_2724_; lean_object* v___x_2725_; size_t v___x_2726_; size_t v___x_2727_; lean_object* v_j_2728_; lean_object* v___x_2729_; 
v_es_2724_ = lean_ctor_get(v_x_2721_, 0);
lean_inc_ref(v_es_2724_);
lean_dec_ref_known(v_x_2721_, 1);
v___x_2725_ = lean_box(2);
v___x_2726_ = ((size_t)31ULL);
v___x_2727_ = lean_usize_land(v_x_2722_, v___x_2726_);
v_j_2728_ = lean_usize_to_nat(v___x_2727_);
v___x_2729_ = lean_array_get(v___x_2725_, v_es_2724_, v_j_2728_);
lean_dec(v_j_2728_);
lean_dec_ref(v_es_2724_);
switch(lean_obj_tag(v___x_2729_))
{
case 0:
{
lean_object* v_key_2730_; lean_object* v_val_2731_; uint8_t v___x_2732_; 
v_key_2730_ = lean_ctor_get(v___x_2729_, 0);
lean_inc_n(v_key_2730_, 2);
v_val_2731_ = lean_ctor_get(v___x_2729_, 1);
lean_inc(v_val_2731_);
lean_dec_ref_known(v___x_2729_, 2);
v___x_2732_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2720_, v_x_2723_, v_key_2730_);
if (v___x_2732_ == 0)
{
lean_object* v___x_2733_; 
lean_dec(v_val_2731_);
lean_dec(v_key_2730_);
v___x_2733_ = lean_box(0);
return v___x_2733_;
}
else
{
lean_object* v___x_2734_; lean_object* v___x_2735_; 
v___x_2734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2734_, 0, v_key_2730_);
lean_ctor_set(v___x_2734_, 1, v_val_2731_);
v___x_2735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2734_);
return v___x_2735_;
}
}
case 1:
{
lean_object* v_node_2736_; size_t v___x_2737_; size_t v___x_2738_; 
v_node_2736_ = lean_ctor_get(v___x_2729_, 0);
lean_inc(v_node_2736_);
lean_dec_ref_known(v___x_2729_, 1);
v___x_2737_ = ((size_t)5ULL);
v___x_2738_ = lean_usize_shift_right(v_x_2722_, v___x_2737_);
v_x_2721_ = v_node_2736_;
v_x_2722_ = v___x_2738_;
goto _start;
}
default: 
{
lean_object* v___x_2740_; 
lean_dec_ref(v_x_2723_);
v___x_2740_ = lean_box(0);
return v___x_2740_;
}
}
}
else
{
lean_object* v_ks_2741_; lean_object* v_vs_2742_; lean_object* v___x_2743_; lean_object* v___x_2744_; 
v_ks_2741_ = lean_ctor_get(v_x_2721_, 0);
lean_inc_ref(v_ks_2741_);
v_vs_2742_ = lean_ctor_get(v_x_2721_, 1);
lean_inc_ref(v_vs_2742_);
lean_dec_ref_known(v_x_2721_, 2);
v___x_2743_ = lean_unsigned_to_nat(0u);
v___x_2744_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_2720_, v_ks_2741_, v_vs_2742_, v___x_2743_, v_x_2723_);
lean_dec_ref(v_vs_2742_);
lean_dec_ref(v_ks_2741_);
return v___x_2744_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg___boxed(lean_object* v___x_2745_, lean_object* v_x_2746_, lean_object* v_x_2747_, lean_object* v_x_2748_){
_start:
{
size_t v_x_26751__boxed_2749_; lean_object* v_res_2750_; 
v_x_26751__boxed_2749_ = lean_unbox_usize(v_x_2747_);
lean_dec(v_x_2747_);
v_res_2750_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_2745_, v_x_2746_, v_x_26751__boxed_2749_, v_x_2748_);
lean_dec_ref(v___x_2745_);
return v_res_2750_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(lean_object* v___x_2751_, lean_object* v_x_2752_, lean_object* v_x_2753_){
_start:
{
uint64_t v___x_2754_; size_t v___x_2755_; lean_object* v___x_2756_; 
v___x_2754_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2751_, v_x_2753_);
v___x_2755_ = lean_uint64_to_usize(v___x_2754_);
lean_inc_ref(v_x_2752_);
v___x_2756_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_2751_, v_x_2752_, v___x_2755_, v_x_2753_);
return v___x_2756_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg___boxed(lean_object* v___x_2757_, lean_object* v_x_2758_, lean_object* v_x_2759_){
_start:
{
lean_object* v_res_2760_; 
v_res_2760_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v___x_2757_, v_x_2758_, v_x_2759_);
lean_dec_ref(v_x_2758_);
lean_dec_ref(v___x_2757_);
return v_res_2760_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(lean_object* v___x_2761_, lean_object* v_x_2762_, lean_object* v_x_2763_, lean_object* v_x_2764_, lean_object* v_x_2765_){
_start:
{
lean_object* v_ks_2766_; lean_object* v_vs_2767_; lean_object* v___x_2769_; uint8_t v_isShared_2770_; uint8_t v_isSharedCheck_2791_; 
v_ks_2766_ = lean_ctor_get(v_x_2762_, 0);
v_vs_2767_ = lean_ctor_get(v_x_2762_, 1);
v_isSharedCheck_2791_ = !lean_is_exclusive(v_x_2762_);
if (v_isSharedCheck_2791_ == 0)
{
v___x_2769_ = v_x_2762_;
v_isShared_2770_ = v_isSharedCheck_2791_;
goto v_resetjp_2768_;
}
else
{
lean_inc(v_vs_2767_);
lean_inc(v_ks_2766_);
lean_dec(v_x_2762_);
v___x_2769_ = lean_box(0);
v_isShared_2770_ = v_isSharedCheck_2791_;
goto v_resetjp_2768_;
}
v_resetjp_2768_:
{
lean_object* v___x_2771_; uint8_t v___x_2772_; 
v___x_2771_ = lean_array_get_size(v_ks_2766_);
v___x_2772_ = lean_nat_dec_lt(v_x_2763_, v___x_2771_);
if (v___x_2772_ == 0)
{
lean_object* v___x_2773_; lean_object* v___x_2774_; lean_object* v___x_2776_; 
lean_dec(v_x_2763_);
v___x_2773_ = lean_array_push(v_ks_2766_, v_x_2764_);
v___x_2774_ = lean_array_push(v_vs_2767_, v_x_2765_);
if (v_isShared_2770_ == 0)
{
lean_ctor_set(v___x_2769_, 1, v___x_2774_);
lean_ctor_set(v___x_2769_, 0, v___x_2773_);
v___x_2776_ = v___x_2769_;
goto v_reusejp_2775_;
}
else
{
lean_object* v_reuseFailAlloc_2777_; 
v_reuseFailAlloc_2777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2777_, 0, v___x_2773_);
lean_ctor_set(v_reuseFailAlloc_2777_, 1, v___x_2774_);
v___x_2776_ = v_reuseFailAlloc_2777_;
goto v_reusejp_2775_;
}
v_reusejp_2775_:
{
return v___x_2776_;
}
}
else
{
lean_object* v_k_x27_2778_; uint8_t v___x_2779_; 
v_k_x27_2778_ = lean_array_fget_borrowed(v_ks_2766_, v_x_2763_);
lean_inc(v_k_x27_2778_);
lean_inc_ref(v_x_2764_);
v___x_2779_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2761_, v_x_2764_, v_k_x27_2778_);
if (v___x_2779_ == 0)
{
lean_object* v___x_2781_; 
if (v_isShared_2770_ == 0)
{
v___x_2781_ = v___x_2769_;
goto v_reusejp_2780_;
}
else
{
lean_object* v_reuseFailAlloc_2785_; 
v_reuseFailAlloc_2785_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2785_, 0, v_ks_2766_);
lean_ctor_set(v_reuseFailAlloc_2785_, 1, v_vs_2767_);
v___x_2781_ = v_reuseFailAlloc_2785_;
goto v_reusejp_2780_;
}
v_reusejp_2780_:
{
lean_object* v___x_2782_; lean_object* v___x_2783_; 
v___x_2782_ = lean_unsigned_to_nat(1u);
v___x_2783_ = lean_nat_add(v_x_2763_, v___x_2782_);
lean_dec(v_x_2763_);
v_x_2762_ = v___x_2781_;
v_x_2763_ = v___x_2783_;
goto _start;
}
}
else
{
lean_object* v___x_2786_; lean_object* v___x_2787_; lean_object* v___x_2789_; 
v___x_2786_ = lean_array_fset(v_ks_2766_, v_x_2763_, v_x_2764_);
v___x_2787_ = lean_array_fset(v_vs_2767_, v_x_2763_, v_x_2765_);
lean_dec(v_x_2763_);
if (v_isShared_2770_ == 0)
{
lean_ctor_set(v___x_2769_, 1, v___x_2787_);
lean_ctor_set(v___x_2769_, 0, v___x_2786_);
v___x_2789_ = v___x_2769_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2790_; 
v_reuseFailAlloc_2790_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2790_, 0, v___x_2786_);
lean_ctor_set(v_reuseFailAlloc_2790_, 1, v___x_2787_);
v___x_2789_ = v_reuseFailAlloc_2790_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
return v___x_2789_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v___x_2792_, lean_object* v_x_2793_, lean_object* v_x_2794_, lean_object* v_x_2795_, lean_object* v_x_2796_){
_start:
{
lean_object* v_res_2797_; 
v_res_2797_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_2792_, v_x_2793_, v_x_2794_, v_x_2795_, v_x_2796_);
lean_dec_ref(v___x_2792_);
return v_res_2797_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(lean_object* v___x_2798_, lean_object* v_n_2799_, lean_object* v_k_2800_, lean_object* v_v_2801_){
_start:
{
lean_object* v___x_2802_; lean_object* v___x_2803_; 
v___x_2802_ = lean_unsigned_to_nat(0u);
v___x_2803_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_2798_, v_n_2799_, v___x_2802_, v_k_2800_, v_v_2801_);
return v___x_2803_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v___x_2804_, lean_object* v_n_2805_, lean_object* v_k_2806_, lean_object* v_v_2807_){
_start:
{
lean_object* v_res_2808_; 
v_res_2808_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_2804_, v_n_2805_, v_k_2806_, v_v_2807_);
lean_dec_ref(v___x_2804_);
return v_res_2808_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0(void){
_start:
{
lean_object* v___x_2809_; 
v___x_2809_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_2809_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(lean_object* v___x_2810_, lean_object* v_x_2811_, size_t v_x_2812_, size_t v_x_2813_, lean_object* v_x_2814_, lean_object* v_x_2815_){
_start:
{
if (lean_obj_tag(v_x_2811_) == 0)
{
lean_object* v_es_2816_; size_t v___x_2817_; size_t v___x_2818_; lean_object* v_j_2819_; lean_object* v___x_2820_; uint8_t v___x_2821_; 
v_es_2816_ = lean_ctor_get(v_x_2811_, 0);
v___x_2817_ = ((size_t)31ULL);
v___x_2818_ = lean_usize_land(v_x_2812_, v___x_2817_);
v_j_2819_ = lean_usize_to_nat(v___x_2818_);
v___x_2820_ = lean_array_get_size(v_es_2816_);
v___x_2821_ = lean_nat_dec_lt(v_j_2819_, v___x_2820_);
if (v___x_2821_ == 0)
{
lean_dec(v_j_2819_);
lean_dec(v_x_2815_);
lean_dec_ref(v_x_2814_);
return v_x_2811_;
}
else
{
lean_object* v___x_2823_; uint8_t v_isShared_2824_; uint8_t v_isSharedCheck_2860_; 
lean_inc_ref(v_es_2816_);
v_isSharedCheck_2860_ = !lean_is_exclusive(v_x_2811_);
if (v_isSharedCheck_2860_ == 0)
{
lean_object* v_unused_2861_; 
v_unused_2861_ = lean_ctor_get(v_x_2811_, 0);
lean_dec(v_unused_2861_);
v___x_2823_ = v_x_2811_;
v_isShared_2824_ = v_isSharedCheck_2860_;
goto v_resetjp_2822_;
}
else
{
lean_dec(v_x_2811_);
v___x_2823_ = lean_box(0);
v_isShared_2824_ = v_isSharedCheck_2860_;
goto v_resetjp_2822_;
}
v_resetjp_2822_:
{
lean_object* v_v_2825_; lean_object* v___x_2826_; lean_object* v_xs_x27_2827_; lean_object* v___y_2829_; 
v_v_2825_ = lean_array_fget(v_es_2816_, v_j_2819_);
v___x_2826_ = lean_box(0);
v_xs_x27_2827_ = lean_array_fset(v_es_2816_, v_j_2819_, v___x_2826_);
switch(lean_obj_tag(v_v_2825_))
{
case 0:
{
lean_object* v_key_2834_; lean_object* v_val_2835_; lean_object* v___x_2837_; uint8_t v_isShared_2838_; uint8_t v_isSharedCheck_2845_; 
v_key_2834_ = lean_ctor_get(v_v_2825_, 0);
v_val_2835_ = lean_ctor_get(v_v_2825_, 1);
v_isSharedCheck_2845_ = !lean_is_exclusive(v_v_2825_);
if (v_isSharedCheck_2845_ == 0)
{
v___x_2837_ = v_v_2825_;
v_isShared_2838_ = v_isSharedCheck_2845_;
goto v_resetjp_2836_;
}
else
{
lean_inc(v_val_2835_);
lean_inc(v_key_2834_);
lean_dec(v_v_2825_);
v___x_2837_ = lean_box(0);
v_isShared_2838_ = v_isSharedCheck_2845_;
goto v_resetjp_2836_;
}
v_resetjp_2836_:
{
uint8_t v___x_2839_; 
lean_inc(v_key_2834_);
lean_inc_ref(v_x_2814_);
v___x_2839_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_2810_, v_x_2814_, v_key_2834_);
if (v___x_2839_ == 0)
{
lean_object* v___x_2840_; lean_object* v___x_2841_; 
lean_del_object(v___x_2837_);
v___x_2840_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_2834_, v_val_2835_, v_x_2814_, v_x_2815_);
v___x_2841_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2841_, 0, v___x_2840_);
v___y_2829_ = v___x_2841_;
goto v___jp_2828_;
}
else
{
lean_object* v___x_2843_; 
lean_dec(v_val_2835_);
lean_dec(v_key_2834_);
if (v_isShared_2838_ == 0)
{
lean_ctor_set(v___x_2837_, 1, v_x_2815_);
lean_ctor_set(v___x_2837_, 0, v_x_2814_);
v___x_2843_ = v___x_2837_;
goto v_reusejp_2842_;
}
else
{
lean_object* v_reuseFailAlloc_2844_; 
v_reuseFailAlloc_2844_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2844_, 0, v_x_2814_);
lean_ctor_set(v_reuseFailAlloc_2844_, 1, v_x_2815_);
v___x_2843_ = v_reuseFailAlloc_2844_;
goto v_reusejp_2842_;
}
v_reusejp_2842_:
{
v___y_2829_ = v___x_2843_;
goto v___jp_2828_;
}
}
}
}
case 1:
{
lean_object* v_node_2846_; lean_object* v___x_2848_; uint8_t v_isShared_2849_; uint8_t v_isSharedCheck_2858_; 
v_node_2846_ = lean_ctor_get(v_v_2825_, 0);
v_isSharedCheck_2858_ = !lean_is_exclusive(v_v_2825_);
if (v_isSharedCheck_2858_ == 0)
{
v___x_2848_ = v_v_2825_;
v_isShared_2849_ = v_isSharedCheck_2858_;
goto v_resetjp_2847_;
}
else
{
lean_inc(v_node_2846_);
lean_dec(v_v_2825_);
v___x_2848_ = lean_box(0);
v_isShared_2849_ = v_isSharedCheck_2858_;
goto v_resetjp_2847_;
}
v_resetjp_2847_:
{
size_t v___x_2850_; size_t v___x_2851_; size_t v___x_2852_; size_t v___x_2853_; lean_object* v___x_2854_; lean_object* v___x_2856_; 
v___x_2850_ = ((size_t)5ULL);
v___x_2851_ = lean_usize_shift_right(v_x_2812_, v___x_2850_);
v___x_2852_ = ((size_t)1ULL);
v___x_2853_ = lean_usize_add(v_x_2813_, v___x_2852_);
v___x_2854_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2810_, v_node_2846_, v___x_2851_, v___x_2853_, v_x_2814_, v_x_2815_);
if (v_isShared_2849_ == 0)
{
lean_ctor_set(v___x_2848_, 0, v___x_2854_);
v___x_2856_ = v___x_2848_;
goto v_reusejp_2855_;
}
else
{
lean_object* v_reuseFailAlloc_2857_; 
v_reuseFailAlloc_2857_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2857_, 0, v___x_2854_);
v___x_2856_ = v_reuseFailAlloc_2857_;
goto v_reusejp_2855_;
}
v_reusejp_2855_:
{
v___y_2829_ = v___x_2856_;
goto v___jp_2828_;
}
}
}
default: 
{
lean_object* v___x_2859_; 
v___x_2859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2859_, 0, v_x_2814_);
lean_ctor_set(v___x_2859_, 1, v_x_2815_);
v___y_2829_ = v___x_2859_;
goto v___jp_2828_;
}
}
v___jp_2828_:
{
lean_object* v___x_2830_; lean_object* v___x_2832_; 
v___x_2830_ = lean_array_fset(v_xs_x27_2827_, v_j_2819_, v___y_2829_);
lean_dec(v_j_2819_);
if (v_isShared_2824_ == 0)
{
lean_ctor_set(v___x_2823_, 0, v___x_2830_);
v___x_2832_ = v___x_2823_;
goto v_reusejp_2831_;
}
else
{
lean_object* v_reuseFailAlloc_2833_; 
v_reuseFailAlloc_2833_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2833_, 0, v___x_2830_);
v___x_2832_ = v_reuseFailAlloc_2833_;
goto v_reusejp_2831_;
}
v_reusejp_2831_:
{
return v___x_2832_;
}
}
}
}
}
else
{
lean_object* v_ks_2862_; lean_object* v_vs_2863_; lean_object* v___x_2865_; uint8_t v_isShared_2866_; uint8_t v_isSharedCheck_2881_; 
v_ks_2862_ = lean_ctor_get(v_x_2811_, 0);
v_vs_2863_ = lean_ctor_get(v_x_2811_, 1);
v_isSharedCheck_2881_ = !lean_is_exclusive(v_x_2811_);
if (v_isSharedCheck_2881_ == 0)
{
v___x_2865_ = v_x_2811_;
v_isShared_2866_ = v_isSharedCheck_2881_;
goto v_resetjp_2864_;
}
else
{
lean_inc(v_vs_2863_);
lean_inc(v_ks_2862_);
lean_dec(v_x_2811_);
v___x_2865_ = lean_box(0);
v_isShared_2866_ = v_isSharedCheck_2881_;
goto v_resetjp_2864_;
}
v_resetjp_2864_:
{
lean_object* v___x_2868_; 
if (v_isShared_2866_ == 0)
{
v___x_2868_ = v___x_2865_;
goto v_reusejp_2867_;
}
else
{
lean_object* v_reuseFailAlloc_2880_; 
v_reuseFailAlloc_2880_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2880_, 0, v_ks_2862_);
lean_ctor_set(v_reuseFailAlloc_2880_, 1, v_vs_2863_);
v___x_2868_ = v_reuseFailAlloc_2880_;
goto v_reusejp_2867_;
}
v_reusejp_2867_:
{
lean_object* v_newNode_2869_; size_t v___x_2870_; uint8_t v___x_2871_; 
v_newNode_2869_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_2810_, v___x_2868_, v_x_2814_, v_x_2815_);
v___x_2870_ = ((size_t)7ULL);
v___x_2871_ = lean_usize_dec_le(v___x_2870_, v_x_2813_);
if (v___x_2871_ == 0)
{
lean_object* v___x_2872_; lean_object* v___x_2873_; uint8_t v___x_2874_; 
v___x_2872_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_2869_);
v___x_2873_ = lean_unsigned_to_nat(4u);
v___x_2874_ = lean_nat_dec_lt(v___x_2872_, v___x_2873_);
lean_dec(v___x_2872_);
if (v___x_2874_ == 0)
{
lean_object* v_ks_2875_; lean_object* v_vs_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; lean_object* v___x_2879_; 
v_ks_2875_ = lean_ctor_get(v_newNode_2869_, 0);
lean_inc_ref(v_ks_2875_);
v_vs_2876_ = lean_ctor_get(v_newNode_2869_, 1);
lean_inc_ref(v_vs_2876_);
lean_dec_ref(v_newNode_2869_);
v___x_2877_ = lean_unsigned_to_nat(0u);
v___x_2878_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___closed__0);
v___x_2879_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_2810_, v_x_2813_, v_ks_2875_, v_vs_2876_, v___x_2877_, v___x_2878_);
lean_dec_ref(v_vs_2876_);
lean_dec_ref(v_ks_2875_);
return v___x_2879_;
}
else
{
return v_newNode_2869_;
}
}
else
{
return v_newNode_2869_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(lean_object* v___x_2882_, size_t v_depth_2883_, lean_object* v_keys_2884_, lean_object* v_vals_2885_, lean_object* v_i_2886_, lean_object* v_entries_2887_){
_start:
{
lean_object* v___x_2888_; uint8_t v___x_2889_; 
v___x_2888_ = lean_array_get_size(v_keys_2884_);
v___x_2889_ = lean_nat_dec_lt(v_i_2886_, v___x_2888_);
if (v___x_2889_ == 0)
{
lean_dec(v_i_2886_);
return v_entries_2887_;
}
else
{
lean_object* v_k_2890_; lean_object* v_v_2891_; uint64_t v___x_2892_; size_t v_h_2893_; size_t v___x_2894_; lean_object* v___x_2895_; size_t v___x_2896_; size_t v___x_2897_; size_t v___x_2898_; size_t v_h_2899_; lean_object* v___x_2900_; lean_object* v___x_2901_; 
v_k_2890_ = lean_array_fget_borrowed(v_keys_2884_, v_i_2886_);
v_v_2891_ = lean_array_fget_borrowed(v_vals_2885_, v_i_2886_);
v___x_2892_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2882_, v_k_2890_);
v_h_2893_ = lean_uint64_to_usize(v___x_2892_);
v___x_2894_ = ((size_t)5ULL);
v___x_2895_ = lean_unsigned_to_nat(1u);
v___x_2896_ = ((size_t)1ULL);
v___x_2897_ = lean_usize_sub(v_depth_2883_, v___x_2896_);
v___x_2898_ = lean_usize_mul(v___x_2894_, v___x_2897_);
v_h_2899_ = lean_usize_shift_right(v_h_2893_, v___x_2898_);
v___x_2900_ = lean_nat_add(v_i_2886_, v___x_2895_);
lean_dec(v_i_2886_);
lean_inc(v_v_2891_);
lean_inc(v_k_2890_);
v___x_2901_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2882_, v_entries_2887_, v_h_2899_, v_depth_2883_, v_k_2890_, v_v_2891_);
v_i_2886_ = v___x_2900_;
v_entries_2887_ = v___x_2901_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v___x_2903_, lean_object* v_depth_2904_, lean_object* v_keys_2905_, lean_object* v_vals_2906_, lean_object* v_i_2907_, lean_object* v_entries_2908_){
_start:
{
size_t v_depth_boxed_2909_; lean_object* v_res_2910_; 
v_depth_boxed_2909_ = lean_unbox_usize(v_depth_2904_);
lean_dec(v_depth_2904_);
v_res_2910_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_2903_, v_depth_boxed_2909_, v_keys_2905_, v_vals_2906_, v_i_2907_, v_entries_2908_);
lean_dec_ref(v_vals_2906_);
lean_dec_ref(v_keys_2905_);
lean_dec_ref(v___x_2903_);
return v_res_2910_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg___boxed(lean_object* v___x_2911_, lean_object* v_x_2912_, lean_object* v_x_2913_, lean_object* v_x_2914_, lean_object* v_x_2915_, lean_object* v_x_2916_){
_start:
{
size_t v_x_26905__boxed_2917_; size_t v_x_26906__boxed_2918_; lean_object* v_res_2919_; 
v_x_26905__boxed_2917_ = lean_unbox_usize(v_x_2913_);
lean_dec(v_x_2913_);
v_x_26906__boxed_2918_ = lean_unbox_usize(v_x_2914_);
lean_dec(v_x_2914_);
v_res_2919_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2911_, v_x_2912_, v_x_26905__boxed_2917_, v_x_26906__boxed_2918_, v_x_2915_, v_x_2916_);
lean_dec_ref(v___x_2911_);
return v_res_2919_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(lean_object* v___x_2920_, lean_object* v_x_2921_, lean_object* v_x_2922_, lean_object* v_x_2923_){
_start:
{
uint64_t v___x_2924_; size_t v___x_2925_; size_t v___x_2926_; lean_object* v___x_2927_; 
v___x_2924_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_2920_, v_x_2922_);
v___x_2925_ = lean_uint64_to_usize(v___x_2924_);
v___x_2926_ = ((size_t)1ULL);
v___x_2927_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_2920_, v_x_2921_, v___x_2925_, v___x_2926_, v_x_2922_, v_x_2923_);
return v___x_2927_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg___boxed(lean_object* v___x_2928_, lean_object* v_x_2929_, lean_object* v_x_2930_, lean_object* v_x_2931_){
_start:
{
lean_object* v_res_2932_; 
v_res_2932_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v___x_2928_, v_x_2929_, v_x_2930_, v_x_2931_);
lean_dec_ref(v___x_2928_);
return v_res_2932_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(lean_object* v_lhs_2937_, lean_object* v_rootNew_2938_, uint8_t v_a_2939_, lean_object* v_a_2940_, lean_object* v___y_2941_, lean_object* v___y_2942_, lean_object* v___y_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_){
_start:
{
lean_object* v_snd_2948_; lean_object* v___x_2950_; uint8_t v_isShared_2951_; uint8_t v_isSharedCheck_3138_; 
v_snd_2948_ = lean_ctor_get(v_a_2940_, 1);
v_isSharedCheck_3138_ = !lean_is_exclusive(v_a_2940_);
if (v_isSharedCheck_3138_ == 0)
{
lean_object* v_unused_3139_; 
v_unused_3139_ = lean_ctor_get(v_a_2940_, 0);
lean_dec(v_unused_3139_);
v___x_2950_ = v_a_2940_;
v_isShared_2951_ = v_isSharedCheck_3138_;
goto v_resetjp_2949_;
}
else
{
lean_inc(v_snd_2948_);
lean_dec(v_a_2940_);
v___x_2950_ = lean_box(0);
v_isShared_2951_ = v_isSharedCheck_3138_;
goto v_resetjp_2949_;
}
v_resetjp_2949_:
{
lean_object* v___x_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; 
v___x_2952_ = lean_box(0);
v___x_2953_ = lean_st_ref_get(v___y_2941_);
lean_inc(v_snd_2948_);
v___x_2954_ = l_Lean_Meta_Grind_Goal_getENode(v___x_2953_, v_snd_2948_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_);
lean_dec(v___x_2953_);
if (lean_obj_tag(v___x_2954_) == 0)
{
lean_object* v_a_2955_; lean_object* v___x_2957_; uint8_t v_isShared_2958_; uint8_t v_isSharedCheck_3129_; 
v_a_2955_ = lean_ctor_get(v___x_2954_, 0);
v_isSharedCheck_3129_ = !lean_is_exclusive(v___x_2954_);
if (v_isSharedCheck_3129_ == 0)
{
v___x_2957_ = v___x_2954_;
v_isShared_2958_ = v_isSharedCheck_3129_;
goto v_resetjp_2956_;
}
else
{
lean_inc(v_a_2955_);
lean_dec(v___x_2954_);
v___x_2957_ = lean_box(0);
v_isShared_2958_ = v_isSharedCheck_3129_;
goto v_resetjp_2956_;
}
v_resetjp_2956_:
{
lean_object* v_self_2959_; lean_object* v_next_2960_; lean_object* v_congr_2961_; lean_object* v_target_x3f_2962_; lean_object* v_proof_x3f_2963_; uint8_t v_flipped_2964_; lean_object* v_size_2965_; uint8_t v_interpreted_2966_; uint8_t v_ctor_2967_; uint8_t v_hasLambdas_2968_; uint8_t v_heqProofs_2969_; lean_object* v_idx_2970_; lean_object* v_generation_2971_; lean_object* v_mt_2972_; lean_object* v_sTerms_2973_; uint8_t v_funCC_2974_; lean_object* v_ematchDiagSource_2975_; lean_object* v___x_2977_; uint8_t v_isShared_2978_; uint8_t v_isSharedCheck_3127_; 
v_self_2959_ = lean_ctor_get(v_a_2955_, 0);
v_next_2960_ = lean_ctor_get(v_a_2955_, 1);
v_congr_2961_ = lean_ctor_get(v_a_2955_, 3);
v_target_x3f_2962_ = lean_ctor_get(v_a_2955_, 4);
v_proof_x3f_2963_ = lean_ctor_get(v_a_2955_, 5);
v_flipped_2964_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*12);
v_size_2965_ = lean_ctor_get(v_a_2955_, 6);
v_interpreted_2966_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*12 + 1);
v_ctor_2967_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*12 + 2);
v_hasLambdas_2968_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*12 + 3);
v_heqProofs_2969_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*12 + 4);
v_idx_2970_ = lean_ctor_get(v_a_2955_, 7);
v_generation_2971_ = lean_ctor_get(v_a_2955_, 8);
v_mt_2972_ = lean_ctor_get(v_a_2955_, 9);
v_sTerms_2973_ = lean_ctor_get(v_a_2955_, 10);
v_funCC_2974_ = lean_ctor_get_uint8(v_a_2955_, sizeof(void*)*12 + 5);
v_ematchDiagSource_2975_ = lean_ctor_get(v_a_2955_, 11);
v_isSharedCheck_3127_ = !lean_is_exclusive(v_a_2955_);
if (v_isSharedCheck_3127_ == 0)
{
lean_object* v_unused_3128_; 
v_unused_3128_ = lean_ctor_get(v_a_2955_, 2);
lean_dec(v_unused_3128_);
v___x_2977_ = v_a_2955_;
v_isShared_2978_ = v_isSharedCheck_3127_;
goto v_resetjp_2976_;
}
else
{
lean_inc(v_ematchDiagSource_2975_);
lean_inc(v_sTerms_2973_);
lean_inc(v_mt_2972_);
lean_inc(v_generation_2971_);
lean_inc(v_idx_2970_);
lean_inc(v_size_2965_);
lean_inc(v_proof_x3f_2963_);
lean_inc(v_target_x3f_2962_);
lean_inc(v_congr_2961_);
lean_inc(v_next_2960_);
lean_inc(v_self_2959_);
lean_dec(v_a_2955_);
v___x_2977_ = lean_box(0);
v_isShared_2978_ = v_isSharedCheck_3127_;
goto v_resetjp_2976_;
}
v_resetjp_2976_:
{
lean_object* v___x_2995_; 
lean_inc(v_ematchDiagSource_2975_);
lean_inc(v_sTerms_2973_);
lean_inc(v_mt_2972_);
lean_inc(v_generation_2971_);
lean_inc(v_idx_2970_);
lean_inc(v_size_2965_);
lean_inc(v_proof_x3f_2963_);
lean_inc(v_target_x3f_2962_);
lean_inc_ref(v_rootNew_2938_);
lean_inc_ref(v_next_2960_);
lean_inc_ref(v_self_2959_);
if (v_isShared_2978_ == 0)
{
lean_ctor_set(v___x_2977_, 2, v_rootNew_2938_);
v___x_2995_ = v___x_2977_;
goto v_reusejp_2994_;
}
else
{
lean_object* v_reuseFailAlloc_3126_; 
v_reuseFailAlloc_3126_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3126_, 0, v_self_2959_);
lean_ctor_set(v_reuseFailAlloc_3126_, 1, v_next_2960_);
lean_ctor_set(v_reuseFailAlloc_3126_, 2, v_rootNew_2938_);
lean_ctor_set(v_reuseFailAlloc_3126_, 3, v_congr_2961_);
lean_ctor_set(v_reuseFailAlloc_3126_, 4, v_target_x3f_2962_);
lean_ctor_set(v_reuseFailAlloc_3126_, 5, v_proof_x3f_2963_);
lean_ctor_set(v_reuseFailAlloc_3126_, 6, v_size_2965_);
lean_ctor_set(v_reuseFailAlloc_3126_, 7, v_idx_2970_);
lean_ctor_set(v_reuseFailAlloc_3126_, 8, v_generation_2971_);
lean_ctor_set(v_reuseFailAlloc_3126_, 9, v_mt_2972_);
lean_ctor_set(v_reuseFailAlloc_3126_, 10, v_sTerms_2973_);
lean_ctor_set(v_reuseFailAlloc_3126_, 11, v_ematchDiagSource_2975_);
lean_ctor_set_uint8(v_reuseFailAlloc_3126_, sizeof(void*)*12, v_flipped_2964_);
lean_ctor_set_uint8(v_reuseFailAlloc_3126_, sizeof(void*)*12 + 1, v_interpreted_2966_);
lean_ctor_set_uint8(v_reuseFailAlloc_3126_, sizeof(void*)*12 + 2, v_ctor_2967_);
lean_ctor_set_uint8(v_reuseFailAlloc_3126_, sizeof(void*)*12 + 3, v_hasLambdas_2968_);
lean_ctor_set_uint8(v_reuseFailAlloc_3126_, sizeof(void*)*12 + 4, v_heqProofs_2969_);
lean_ctor_set_uint8(v_reuseFailAlloc_3126_, sizeof(void*)*12 + 5, v_funCC_2974_);
v___x_2995_ = v_reuseFailAlloc_3126_;
goto v_reusejp_2994_;
}
v___jp_2979_:
{
size_t v___x_2980_; size_t v___x_2981_; uint8_t v___x_2982_; 
v___x_2980_ = lean_ptr_addr(v_next_2960_);
v___x_2981_ = lean_ptr_addr(v_lhs_2937_);
v___x_2982_ = lean_usize_dec_eq(v___x_2980_, v___x_2981_);
if (v___x_2982_ == 0)
{
lean_object* v___x_2984_; 
lean_del_object(v___x_2957_);
lean_dec(v_snd_2948_);
if (v_isShared_2951_ == 0)
{
lean_ctor_set(v___x_2950_, 1, v_next_2960_);
lean_ctor_set(v___x_2950_, 0, v___x_2952_);
v___x_2984_ = v___x_2950_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v___x_2952_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v_next_2960_);
v___x_2984_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
v_a_2940_ = v___x_2984_;
goto _start;
}
}
else
{
lean_object* v___x_2987_; lean_object* v___x_2989_; 
lean_dec_ref(v_next_2960_);
lean_dec_ref(v_rootNew_2938_);
v___x_2987_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__0));
if (v_isShared_2951_ == 0)
{
lean_ctor_set(v___x_2950_, 0, v___x_2987_);
v___x_2989_ = v___x_2950_;
goto v_reusejp_2988_;
}
else
{
lean_object* v_reuseFailAlloc_2993_; 
v_reuseFailAlloc_2993_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2993_, 0, v___x_2987_);
lean_ctor_set(v_reuseFailAlloc_2993_, 1, v_snd_2948_);
v___x_2989_ = v_reuseFailAlloc_2993_;
goto v_reusejp_2988_;
}
v_reusejp_2988_:
{
lean_object* v___x_2991_; 
if (v_isShared_2958_ == 0)
{
lean_ctor_set(v___x_2957_, 0, v___x_2989_);
v___x_2991_ = v___x_2957_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v___x_2989_);
v___x_2991_ = v_reuseFailAlloc_2992_;
goto v_reusejp_2990_;
}
v_reusejp_2990_:
{
return v___x_2991_;
}
}
}
}
v_reusejp_2994_:
{
lean_object* v___x_2996_; 
lean_inc_ref(v___x_2995_);
lean_inc_ref(v_self_2959_);
v___x_2996_ = l_Lean_Meta_Grind_setENode___redArg(v_self_2959_, v___x_2995_, v___y_2941_);
if (lean_obj_tag(v___x_2996_) == 0)
{
lean_dec_ref_known(v___x_2996_, 1);
if (v_a_2939_ == 0)
{
lean_dec_ref(v___x_2995_);
lean_dec(v_ematchDiagSource_2975_);
lean_dec(v_sTerms_2973_);
lean_dec(v_mt_2972_);
lean_dec(v_generation_2971_);
lean_dec(v_idx_2970_);
lean_dec(v_size_2965_);
lean_dec(v_proof_x3f_2963_);
lean_dec(v_target_x3f_2962_);
lean_dec_ref(v_self_2959_);
goto v___jp_2979_;
}
else
{
lean_object* v___x_2997_; lean_object* v___x_2998_; uint8_t v___x_2999_; 
v___x_2997_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1));
v___x_2998_ = lean_unsigned_to_nat(3u);
v___x_2999_ = l_Lean_Expr_isAppOfArity(v_self_2959_, v___x_2997_, v___x_2998_);
if (v___x_2999_ == 0)
{
lean_dec_ref(v___x_2995_);
lean_dec(v_ematchDiagSource_2975_);
lean_dec(v_sTerms_2973_);
lean_dec(v_mt_2972_);
lean_dec(v_generation_2971_);
lean_dec(v_idx_2970_);
lean_dec(v_size_2965_);
lean_dec(v_proof_x3f_2963_);
lean_dec(v_target_x3f_2962_);
lean_dec_ref(v_self_2959_);
goto v___jp_2979_;
}
else
{
uint8_t v___x_3000_; 
v___x_3000_ = l_Lean_Meta_Grind_ENode_isCongrRoot(v___x_2995_);
lean_dec_ref(v___x_2995_);
if (v___x_3000_ == 0)
{
lean_object* v___x_3001_; lean_object* v_toGoalState_3002_; lean_object* v_enodeMap_3003_; lean_object* v_congrTable_3004_; lean_object* v___x_3005_; 
v___x_3001_ = lean_st_ref_get(v___y_2941_);
v_toGoalState_3002_ = lean_ctor_get(v___x_3001_, 0);
lean_inc_ref(v_toGoalState_3002_);
lean_dec(v___x_3001_);
v_enodeMap_3003_ = lean_ctor_get(v_toGoalState_3002_, 1);
lean_inc_ref(v_enodeMap_3003_);
v_congrTable_3004_ = lean_ctor_get(v_toGoalState_3002_, 4);
lean_inc_ref(v_congrTable_3004_);
lean_dec_ref(v_toGoalState_3002_);
lean_inc_ref(v_self_2959_);
v___x_3005_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v_enodeMap_3003_, v_congrTable_3004_, v_self_2959_);
lean_dec_ref(v_congrTable_3004_);
lean_dec_ref(v_enodeMap_3003_);
if (lean_obj_tag(v___x_3005_) == 0)
{
lean_dec(v_ematchDiagSource_2975_);
lean_dec(v_sTerms_2973_);
lean_dec(v_mt_2972_);
lean_dec(v_generation_2971_);
lean_dec(v_idx_2970_);
lean_dec(v_size_2965_);
lean_dec(v_proof_x3f_2963_);
lean_dec(v_target_x3f_2962_);
lean_dec_ref(v_self_2959_);
goto v___jp_2979_;
}
else
{
lean_object* v_val_3006_; lean_object* v_fst_3007_; lean_object* v___x_3008_; 
v_val_3006_ = lean_ctor_get(v___x_3005_, 0);
lean_inc(v_val_3006_);
lean_dec_ref_known(v___x_3005_, 1);
v_fst_3007_ = lean_ctor_get(v_val_3006_, 0);
lean_inc(v_fst_3007_);
lean_dec(v_val_3006_);
v___x_3008_ = l_Lean_Meta_Sym_isFalseExpr___redArg(v_fst_3007_, v___y_2942_);
if (lean_obj_tag(v___x_3008_) == 0)
{
lean_object* v_a_3009_; uint8_t v___x_3010_; 
v_a_3009_ = lean_ctor_get(v___x_3008_, 0);
lean_inc(v_a_3009_);
lean_dec_ref_known(v___x_3008_, 1);
v___x_3010_ = lean_unbox(v_a_3009_);
lean_dec(v_a_3009_);
if (v___x_3010_ == 0)
{
lean_object* v___x_3011_; lean_object* v_toGoalState_3012_; lean_object* v_mvarId_3013_; lean_object* v___x_3015_; uint8_t v_isShared_3016_; uint8_t v_isSharedCheck_3109_; 
v___x_3011_ = lean_st_ref_take(v___y_2941_);
v_toGoalState_3012_ = lean_ctor_get(v___x_3011_, 0);
v_mvarId_3013_ = lean_ctor_get(v___x_3011_, 1);
v_isSharedCheck_3109_ = !lean_is_exclusive(v___x_3011_);
if (v_isSharedCheck_3109_ == 0)
{
v___x_3015_ = v___x_3011_;
v_isShared_3016_ = v_isSharedCheck_3109_;
goto v_resetjp_3014_;
}
else
{
lean_inc(v_mvarId_3013_);
lean_inc(v_toGoalState_3012_);
lean_dec(v___x_3011_);
v___x_3015_ = lean_box(0);
v_isShared_3016_ = v_isSharedCheck_3109_;
goto v_resetjp_3014_;
}
v_resetjp_3014_:
{
lean_object* v_nextDeclIdx_3017_; lean_object* v_enodeMap_3018_; lean_object* v_exprs_3019_; lean_object* v_parents_3020_; lean_object* v_congrTable_3021_; lean_object* v_appMap_3022_; lean_object* v_indicesFound_3023_; lean_object* v_toProcess_3024_; lean_object* v_internalizing_3025_; uint8_t v_inconsistent_3026_; lean_object* v_nextIdx_3027_; lean_object* v_newRawFacts_3028_; lean_object* v_facts_3029_; lean_object* v_extThms_3030_; lean_object* v_numExtInstances_3031_; lean_object* v_ematch_3032_; lean_object* v_inj_3033_; lean_object* v_split_3034_; lean_object* v_clean_3035_; lean_object* v_sstates_3036_; lean_object* v_goalStack_3037_; uint64_t v_introBase_3038_; lean_object* v_numIntros_3039_; lean_object* v_relevance_3040_; lean_object* v___x_3042_; uint8_t v_isShared_3043_; uint8_t v_isSharedCheck_3108_; 
v_nextDeclIdx_3017_ = lean_ctor_get(v_toGoalState_3012_, 0);
v_enodeMap_3018_ = lean_ctor_get(v_toGoalState_3012_, 1);
v_exprs_3019_ = lean_ctor_get(v_toGoalState_3012_, 2);
v_parents_3020_ = lean_ctor_get(v_toGoalState_3012_, 3);
v_congrTable_3021_ = lean_ctor_get(v_toGoalState_3012_, 4);
v_appMap_3022_ = lean_ctor_get(v_toGoalState_3012_, 5);
v_indicesFound_3023_ = lean_ctor_get(v_toGoalState_3012_, 6);
v_toProcess_3024_ = lean_ctor_get(v_toGoalState_3012_, 7);
v_internalizing_3025_ = lean_ctor_get(v_toGoalState_3012_, 8);
v_inconsistent_3026_ = lean_ctor_get_uint8(v_toGoalState_3012_, sizeof(void*)*22 + 8);
v_nextIdx_3027_ = lean_ctor_get(v_toGoalState_3012_, 9);
v_newRawFacts_3028_ = lean_ctor_get(v_toGoalState_3012_, 10);
v_facts_3029_ = lean_ctor_get(v_toGoalState_3012_, 11);
v_extThms_3030_ = lean_ctor_get(v_toGoalState_3012_, 12);
v_numExtInstances_3031_ = lean_ctor_get(v_toGoalState_3012_, 13);
v_ematch_3032_ = lean_ctor_get(v_toGoalState_3012_, 14);
v_inj_3033_ = lean_ctor_get(v_toGoalState_3012_, 15);
v_split_3034_ = lean_ctor_get(v_toGoalState_3012_, 16);
v_clean_3035_ = lean_ctor_get(v_toGoalState_3012_, 17);
v_sstates_3036_ = lean_ctor_get(v_toGoalState_3012_, 18);
v_goalStack_3037_ = lean_ctor_get(v_toGoalState_3012_, 19);
v_introBase_3038_ = lean_ctor_get_uint64(v_toGoalState_3012_, sizeof(void*)*22);
v_numIntros_3039_ = lean_ctor_get(v_toGoalState_3012_, 20);
v_relevance_3040_ = lean_ctor_get(v_toGoalState_3012_, 21);
v_isSharedCheck_3108_ = !lean_is_exclusive(v_toGoalState_3012_);
if (v_isSharedCheck_3108_ == 0)
{
v___x_3042_ = v_toGoalState_3012_;
v_isShared_3043_ = v_isSharedCheck_3108_;
goto v_resetjp_3041_;
}
else
{
lean_inc(v_relevance_3040_);
lean_inc(v_numIntros_3039_);
lean_inc(v_goalStack_3037_);
lean_inc(v_sstates_3036_);
lean_inc(v_clean_3035_);
lean_inc(v_split_3034_);
lean_inc(v_inj_3033_);
lean_inc(v_ematch_3032_);
lean_inc(v_numExtInstances_3031_);
lean_inc(v_extThms_3030_);
lean_inc(v_facts_3029_);
lean_inc(v_newRawFacts_3028_);
lean_inc(v_nextIdx_3027_);
lean_inc(v_internalizing_3025_);
lean_inc(v_toProcess_3024_);
lean_inc(v_indicesFound_3023_);
lean_inc(v_appMap_3022_);
lean_inc(v_congrTable_3021_);
lean_inc(v_parents_3020_);
lean_inc(v_exprs_3019_);
lean_inc(v_enodeMap_3018_);
lean_inc(v_nextDeclIdx_3017_);
lean_dec(v_toGoalState_3012_);
v___x_3042_ = lean_box(0);
v_isShared_3043_ = v_isSharedCheck_3108_;
goto v_resetjp_3041_;
}
v_resetjp_3041_:
{
lean_object* v___x_3044_; lean_object* v___x_3045_; lean_object* v___x_3047_; 
v___x_3044_ = lean_box(0);
lean_inc_ref(v_self_2959_);
v___x_3045_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v_enodeMap_3018_, v_congrTable_3021_, v_self_2959_, v___x_3044_);
if (v_isShared_3043_ == 0)
{
lean_ctor_set(v___x_3042_, 4, v___x_3045_);
v___x_3047_ = v___x_3042_;
goto v_reusejp_3046_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v_nextDeclIdx_3017_);
lean_ctor_set(v_reuseFailAlloc_3107_, 1, v_enodeMap_3018_);
lean_ctor_set(v_reuseFailAlloc_3107_, 2, v_exprs_3019_);
lean_ctor_set(v_reuseFailAlloc_3107_, 3, v_parents_3020_);
lean_ctor_set(v_reuseFailAlloc_3107_, 4, v___x_3045_);
lean_ctor_set(v_reuseFailAlloc_3107_, 5, v_appMap_3022_);
lean_ctor_set(v_reuseFailAlloc_3107_, 6, v_indicesFound_3023_);
lean_ctor_set(v_reuseFailAlloc_3107_, 7, v_toProcess_3024_);
lean_ctor_set(v_reuseFailAlloc_3107_, 8, v_internalizing_3025_);
lean_ctor_set(v_reuseFailAlloc_3107_, 9, v_nextIdx_3027_);
lean_ctor_set(v_reuseFailAlloc_3107_, 10, v_newRawFacts_3028_);
lean_ctor_set(v_reuseFailAlloc_3107_, 11, v_facts_3029_);
lean_ctor_set(v_reuseFailAlloc_3107_, 12, v_extThms_3030_);
lean_ctor_set(v_reuseFailAlloc_3107_, 13, v_numExtInstances_3031_);
lean_ctor_set(v_reuseFailAlloc_3107_, 14, v_ematch_3032_);
lean_ctor_set(v_reuseFailAlloc_3107_, 15, v_inj_3033_);
lean_ctor_set(v_reuseFailAlloc_3107_, 16, v_split_3034_);
lean_ctor_set(v_reuseFailAlloc_3107_, 17, v_clean_3035_);
lean_ctor_set(v_reuseFailAlloc_3107_, 18, v_sstates_3036_);
lean_ctor_set(v_reuseFailAlloc_3107_, 19, v_goalStack_3037_);
lean_ctor_set(v_reuseFailAlloc_3107_, 20, v_numIntros_3039_);
lean_ctor_set(v_reuseFailAlloc_3107_, 21, v_relevance_3040_);
lean_ctor_set_uint8(v_reuseFailAlloc_3107_, sizeof(void*)*22 + 8, v_inconsistent_3026_);
lean_ctor_set_uint64(v_reuseFailAlloc_3107_, sizeof(void*)*22, v_introBase_3038_);
v___x_3047_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3046_;
}
v_reusejp_3046_:
{
lean_object* v___x_3049_; 
if (v_isShared_3016_ == 0)
{
lean_ctor_set(v___x_3015_, 0, v___x_3047_);
v___x_3049_ = v___x_3015_;
goto v_reusejp_3048_;
}
else
{
lean_object* v_reuseFailAlloc_3106_; 
v_reuseFailAlloc_3106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3106_, 0, v___x_3047_);
lean_ctor_set(v_reuseFailAlloc_3106_, 1, v_mvarId_3013_);
v___x_3049_ = v_reuseFailAlloc_3106_;
goto v_reusejp_3048_;
}
v_reusejp_3048_:
{
lean_object* v___x_3050_; lean_object* v___x_3051_; lean_object* v___x_3052_; 
v___x_3050_ = lean_st_ref_put(v___y_2941_, v___x_3049_);
lean_inc_ref(v_rootNew_2938_);
lean_inc_ref(v_next_2960_);
lean_inc_ref_n(v_self_2959_, 3);
v___x_3051_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v___x_3051_, 0, v_self_2959_);
lean_ctor_set(v___x_3051_, 1, v_next_2960_);
lean_ctor_set(v___x_3051_, 2, v_rootNew_2938_);
lean_ctor_set(v___x_3051_, 3, v_self_2959_);
lean_ctor_set(v___x_3051_, 4, v_target_x3f_2962_);
lean_ctor_set(v___x_3051_, 5, v_proof_x3f_2963_);
lean_ctor_set(v___x_3051_, 6, v_size_2965_);
lean_ctor_set(v___x_3051_, 7, v_idx_2970_);
lean_ctor_set(v___x_3051_, 8, v_generation_2971_);
lean_ctor_set(v___x_3051_, 9, v_mt_2972_);
lean_ctor_set(v___x_3051_, 10, v_sTerms_2973_);
lean_ctor_set(v___x_3051_, 11, v_ematchDiagSource_2975_);
lean_ctor_set_uint8(v___x_3051_, sizeof(void*)*12, v_flipped_2964_);
lean_ctor_set_uint8(v___x_3051_, sizeof(void*)*12 + 1, v_interpreted_2966_);
lean_ctor_set_uint8(v___x_3051_, sizeof(void*)*12 + 2, v_ctor_2967_);
lean_ctor_set_uint8(v___x_3051_, sizeof(void*)*12 + 3, v_hasLambdas_2968_);
lean_ctor_set_uint8(v___x_3051_, sizeof(void*)*12 + 4, v_heqProofs_2969_);
lean_ctor_set_uint8(v___x_3051_, sizeof(void*)*12 + 5, v_funCC_2974_);
v___x_3052_ = l_Lean_Meta_Grind_setENode___redArg(v_self_2959_, v___x_3051_, v___y_2941_);
if (lean_obj_tag(v___x_3052_) == 0)
{
lean_object* v___x_3053_; lean_object* v___x_3054_; 
lean_dec_ref_known(v___x_3052_, 1);
v___x_3053_ = lean_st_ref_get(v___y_2941_);
lean_inc(v_fst_3007_);
v___x_3054_ = l_Lean_Meta_Grind_Goal_getENode(v___x_3053_, v_fst_3007_, v___y_2943_, v___y_2944_, v___y_2945_, v___y_2946_);
lean_dec(v___x_3053_);
if (lean_obj_tag(v___x_3054_) == 0)
{
lean_object* v_a_3055_; lean_object* v_self_3056_; lean_object* v_next_3057_; lean_object* v_root_3058_; lean_object* v_target_x3f_3059_; lean_object* v_proof_x3f_3060_; uint8_t v_flipped_3061_; lean_object* v_size_3062_; uint8_t v_interpreted_3063_; uint8_t v_ctor_3064_; uint8_t v_hasLambdas_3065_; uint8_t v_heqProofs_3066_; lean_object* v_idx_3067_; lean_object* v_generation_3068_; lean_object* v_mt_3069_; lean_object* v_sTerms_3070_; uint8_t v_funCC_3071_; lean_object* v_ematchDiagSource_3072_; lean_object* v___x_3074_; uint8_t v_isShared_3075_; uint8_t v_isSharedCheck_3088_; 
v_a_3055_ = lean_ctor_get(v___x_3054_, 0);
lean_inc(v_a_3055_);
lean_dec_ref_known(v___x_3054_, 1);
v_self_3056_ = lean_ctor_get(v_a_3055_, 0);
v_next_3057_ = lean_ctor_get(v_a_3055_, 1);
v_root_3058_ = lean_ctor_get(v_a_3055_, 2);
v_target_x3f_3059_ = lean_ctor_get(v_a_3055_, 4);
v_proof_x3f_3060_ = lean_ctor_get(v_a_3055_, 5);
v_flipped_3061_ = lean_ctor_get_uint8(v_a_3055_, sizeof(void*)*12);
v_size_3062_ = lean_ctor_get(v_a_3055_, 6);
v_interpreted_3063_ = lean_ctor_get_uint8(v_a_3055_, sizeof(void*)*12 + 1);
v_ctor_3064_ = lean_ctor_get_uint8(v_a_3055_, sizeof(void*)*12 + 2);
v_hasLambdas_3065_ = lean_ctor_get_uint8(v_a_3055_, sizeof(void*)*12 + 3);
v_heqProofs_3066_ = lean_ctor_get_uint8(v_a_3055_, sizeof(void*)*12 + 4);
v_idx_3067_ = lean_ctor_get(v_a_3055_, 7);
v_generation_3068_ = lean_ctor_get(v_a_3055_, 8);
v_mt_3069_ = lean_ctor_get(v_a_3055_, 9);
v_sTerms_3070_ = lean_ctor_get(v_a_3055_, 10);
v_funCC_3071_ = lean_ctor_get_uint8(v_a_3055_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3072_ = lean_ctor_get(v_a_3055_, 11);
v_isSharedCheck_3088_ = !lean_is_exclusive(v_a_3055_);
if (v_isSharedCheck_3088_ == 0)
{
lean_object* v_unused_3089_; 
v_unused_3089_ = lean_ctor_get(v_a_3055_, 3);
lean_dec(v_unused_3089_);
v___x_3074_ = v_a_3055_;
v_isShared_3075_ = v_isSharedCheck_3088_;
goto v_resetjp_3073_;
}
else
{
lean_inc(v_ematchDiagSource_3072_);
lean_inc(v_sTerms_3070_);
lean_inc(v_mt_3069_);
lean_inc(v_generation_3068_);
lean_inc(v_idx_3067_);
lean_inc(v_size_3062_);
lean_inc(v_proof_x3f_3060_);
lean_inc(v_target_x3f_3059_);
lean_inc(v_root_3058_);
lean_inc(v_next_3057_);
lean_inc(v_self_3056_);
lean_dec(v_a_3055_);
v___x_3074_ = lean_box(0);
v_isShared_3075_ = v_isSharedCheck_3088_;
goto v_resetjp_3073_;
}
v_resetjp_3073_:
{
lean_object* v___x_3077_; 
if (v_isShared_3075_ == 0)
{
lean_ctor_set(v___x_3074_, 3, v_self_2959_);
v___x_3077_ = v___x_3074_;
goto v_reusejp_3076_;
}
else
{
lean_object* v_reuseFailAlloc_3087_; 
v_reuseFailAlloc_3087_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3087_, 0, v_self_3056_);
lean_ctor_set(v_reuseFailAlloc_3087_, 1, v_next_3057_);
lean_ctor_set(v_reuseFailAlloc_3087_, 2, v_root_3058_);
lean_ctor_set(v_reuseFailAlloc_3087_, 3, v_self_2959_);
lean_ctor_set(v_reuseFailAlloc_3087_, 4, v_target_x3f_3059_);
lean_ctor_set(v_reuseFailAlloc_3087_, 5, v_proof_x3f_3060_);
lean_ctor_set(v_reuseFailAlloc_3087_, 6, v_size_3062_);
lean_ctor_set(v_reuseFailAlloc_3087_, 7, v_idx_3067_);
lean_ctor_set(v_reuseFailAlloc_3087_, 8, v_generation_3068_);
lean_ctor_set(v_reuseFailAlloc_3087_, 9, v_mt_3069_);
lean_ctor_set(v_reuseFailAlloc_3087_, 10, v_sTerms_3070_);
lean_ctor_set(v_reuseFailAlloc_3087_, 11, v_ematchDiagSource_3072_);
lean_ctor_set_uint8(v_reuseFailAlloc_3087_, sizeof(void*)*12, v_flipped_3061_);
lean_ctor_set_uint8(v_reuseFailAlloc_3087_, sizeof(void*)*12 + 1, v_interpreted_3063_);
lean_ctor_set_uint8(v_reuseFailAlloc_3087_, sizeof(void*)*12 + 2, v_ctor_3064_);
lean_ctor_set_uint8(v_reuseFailAlloc_3087_, sizeof(void*)*12 + 3, v_hasLambdas_3065_);
lean_ctor_set_uint8(v_reuseFailAlloc_3087_, sizeof(void*)*12 + 4, v_heqProofs_3066_);
lean_ctor_set_uint8(v_reuseFailAlloc_3087_, sizeof(void*)*12 + 5, v_funCC_3071_);
v___x_3077_ = v_reuseFailAlloc_3087_;
goto v_reusejp_3076_;
}
v_reusejp_3076_:
{
lean_object* v___x_3078_; 
v___x_3078_ = l_Lean_Meta_Grind_setENode___redArg(v_fst_3007_, v___x_3077_, v___y_2941_);
if (lean_obj_tag(v___x_3078_) == 0)
{
lean_dec_ref_known(v___x_3078_, 1);
goto v___jp_2979_;
}
else
{
lean_object* v_a_3079_; lean_object* v___x_3081_; uint8_t v_isShared_3082_; uint8_t v_isSharedCheck_3086_; 
lean_dec_ref(v_next_2960_);
lean_del_object(v___x_2957_);
lean_del_object(v___x_2950_);
lean_dec(v_snd_2948_);
lean_dec_ref(v_rootNew_2938_);
v_a_3079_ = lean_ctor_get(v___x_3078_, 0);
v_isSharedCheck_3086_ = !lean_is_exclusive(v___x_3078_);
if (v_isSharedCheck_3086_ == 0)
{
v___x_3081_ = v___x_3078_;
v_isShared_3082_ = v_isSharedCheck_3086_;
goto v_resetjp_3080_;
}
else
{
lean_inc(v_a_3079_);
lean_dec(v___x_3078_);
v___x_3081_ = lean_box(0);
v_isShared_3082_ = v_isSharedCheck_3086_;
goto v_resetjp_3080_;
}
v_resetjp_3080_:
{
lean_object* v___x_3084_; 
if (v_isShared_3082_ == 0)
{
v___x_3084_ = v___x_3081_;
goto v_reusejp_3083_;
}
else
{
lean_object* v_reuseFailAlloc_3085_; 
v_reuseFailAlloc_3085_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3085_, 0, v_a_3079_);
v___x_3084_ = v_reuseFailAlloc_3085_;
goto v_reusejp_3083_;
}
v_reusejp_3083_:
{
return v___x_3084_;
}
}
}
}
}
}
else
{
lean_object* v_a_3090_; lean_object* v___x_3092_; uint8_t v_isShared_3093_; uint8_t v_isSharedCheck_3097_; 
lean_dec(v_fst_3007_);
lean_dec_ref(v_next_2960_);
lean_dec_ref(v_self_2959_);
lean_del_object(v___x_2957_);
lean_del_object(v___x_2950_);
lean_dec(v_snd_2948_);
lean_dec_ref(v_rootNew_2938_);
v_a_3090_ = lean_ctor_get(v___x_3054_, 0);
v_isSharedCheck_3097_ = !lean_is_exclusive(v___x_3054_);
if (v_isSharedCheck_3097_ == 0)
{
v___x_3092_ = v___x_3054_;
v_isShared_3093_ = v_isSharedCheck_3097_;
goto v_resetjp_3091_;
}
else
{
lean_inc(v_a_3090_);
lean_dec(v___x_3054_);
v___x_3092_ = lean_box(0);
v_isShared_3093_ = v_isSharedCheck_3097_;
goto v_resetjp_3091_;
}
v_resetjp_3091_:
{
lean_object* v___x_3095_; 
if (v_isShared_3093_ == 0)
{
v___x_3095_ = v___x_3092_;
goto v_reusejp_3094_;
}
else
{
lean_object* v_reuseFailAlloc_3096_; 
v_reuseFailAlloc_3096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3096_, 0, v_a_3090_);
v___x_3095_ = v_reuseFailAlloc_3096_;
goto v_reusejp_3094_;
}
v_reusejp_3094_:
{
return v___x_3095_;
}
}
}
}
else
{
lean_object* v_a_3098_; lean_object* v___x_3100_; uint8_t v_isShared_3101_; uint8_t v_isSharedCheck_3105_; 
lean_dec(v_fst_3007_);
lean_dec_ref(v_next_2960_);
lean_dec_ref(v_self_2959_);
lean_del_object(v___x_2957_);
lean_del_object(v___x_2950_);
lean_dec(v_snd_2948_);
lean_dec_ref(v_rootNew_2938_);
v_a_3098_ = lean_ctor_get(v___x_3052_, 0);
v_isSharedCheck_3105_ = !lean_is_exclusive(v___x_3052_);
if (v_isSharedCheck_3105_ == 0)
{
v___x_3100_ = v___x_3052_;
v_isShared_3101_ = v_isSharedCheck_3105_;
goto v_resetjp_3099_;
}
else
{
lean_inc(v_a_3098_);
lean_dec(v___x_3052_);
v___x_3100_ = lean_box(0);
v_isShared_3101_ = v_isSharedCheck_3105_;
goto v_resetjp_3099_;
}
v_resetjp_3099_:
{
lean_object* v___x_3103_; 
if (v_isShared_3101_ == 0)
{
v___x_3103_ = v___x_3100_;
goto v_reusejp_3102_;
}
else
{
lean_object* v_reuseFailAlloc_3104_; 
v_reuseFailAlloc_3104_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3104_, 0, v_a_3098_);
v___x_3103_ = v_reuseFailAlloc_3104_;
goto v_reusejp_3102_;
}
v_reusejp_3102_:
{
return v___x_3103_;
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
lean_dec(v_fst_3007_);
lean_dec(v_ematchDiagSource_2975_);
lean_dec(v_sTerms_2973_);
lean_dec(v_mt_2972_);
lean_dec(v_generation_2971_);
lean_dec(v_idx_2970_);
lean_dec(v_size_2965_);
lean_dec(v_proof_x3f_2963_);
lean_dec(v_target_x3f_2962_);
lean_dec_ref(v_self_2959_);
goto v___jp_2979_;
}
}
else
{
lean_object* v_a_3110_; lean_object* v___x_3112_; uint8_t v_isShared_3113_; uint8_t v_isSharedCheck_3117_; 
lean_dec(v_fst_3007_);
lean_dec(v_ematchDiagSource_2975_);
lean_dec(v_sTerms_2973_);
lean_dec(v_mt_2972_);
lean_dec(v_generation_2971_);
lean_dec(v_idx_2970_);
lean_dec(v_size_2965_);
lean_dec(v_proof_x3f_2963_);
lean_dec(v_target_x3f_2962_);
lean_dec_ref(v_next_2960_);
lean_dec_ref(v_self_2959_);
lean_del_object(v___x_2957_);
lean_del_object(v___x_2950_);
lean_dec(v_snd_2948_);
lean_dec_ref(v_rootNew_2938_);
v_a_3110_ = lean_ctor_get(v___x_3008_, 0);
v_isSharedCheck_3117_ = !lean_is_exclusive(v___x_3008_);
if (v_isSharedCheck_3117_ == 0)
{
v___x_3112_ = v___x_3008_;
v_isShared_3113_ = v_isSharedCheck_3117_;
goto v_resetjp_3111_;
}
else
{
lean_inc(v_a_3110_);
lean_dec(v___x_3008_);
v___x_3112_ = lean_box(0);
v_isShared_3113_ = v_isSharedCheck_3117_;
goto v_resetjp_3111_;
}
v_resetjp_3111_:
{
lean_object* v___x_3115_; 
if (v_isShared_3113_ == 0)
{
v___x_3115_ = v___x_3112_;
goto v_reusejp_3114_;
}
else
{
lean_object* v_reuseFailAlloc_3116_; 
v_reuseFailAlloc_3116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3116_, 0, v_a_3110_);
v___x_3115_ = v_reuseFailAlloc_3116_;
goto v_reusejp_3114_;
}
v_reusejp_3114_:
{
return v___x_3115_;
}
}
}
}
}
else
{
lean_dec(v_ematchDiagSource_2975_);
lean_dec(v_sTerms_2973_);
lean_dec(v_mt_2972_);
lean_dec(v_generation_2971_);
lean_dec(v_idx_2970_);
lean_dec(v_size_2965_);
lean_dec(v_proof_x3f_2963_);
lean_dec(v_target_x3f_2962_);
lean_dec_ref(v_self_2959_);
goto v___jp_2979_;
}
}
}
}
else
{
lean_object* v_a_3118_; lean_object* v___x_3120_; uint8_t v_isShared_3121_; uint8_t v_isSharedCheck_3125_; 
lean_dec_ref(v___x_2995_);
lean_dec(v_ematchDiagSource_2975_);
lean_dec(v_sTerms_2973_);
lean_dec(v_mt_2972_);
lean_dec(v_generation_2971_);
lean_dec(v_idx_2970_);
lean_dec(v_size_2965_);
lean_dec(v_proof_x3f_2963_);
lean_dec(v_target_x3f_2962_);
lean_dec_ref(v_next_2960_);
lean_dec_ref(v_self_2959_);
lean_del_object(v___x_2957_);
lean_del_object(v___x_2950_);
lean_dec(v_snd_2948_);
lean_dec_ref(v_rootNew_2938_);
v_a_3118_ = lean_ctor_get(v___x_2996_, 0);
v_isSharedCheck_3125_ = !lean_is_exclusive(v___x_2996_);
if (v_isSharedCheck_3125_ == 0)
{
v___x_3120_ = v___x_2996_;
v_isShared_3121_ = v_isSharedCheck_3125_;
goto v_resetjp_3119_;
}
else
{
lean_inc(v_a_3118_);
lean_dec(v___x_2996_);
v___x_3120_ = lean_box(0);
v_isShared_3121_ = v_isSharedCheck_3125_;
goto v_resetjp_3119_;
}
v_resetjp_3119_:
{
lean_object* v___x_3123_; 
if (v_isShared_3121_ == 0)
{
v___x_3123_ = v___x_3120_;
goto v_reusejp_3122_;
}
else
{
lean_object* v_reuseFailAlloc_3124_; 
v_reuseFailAlloc_3124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3124_, 0, v_a_3118_);
v___x_3123_ = v_reuseFailAlloc_3124_;
goto v_reusejp_3122_;
}
v_reusejp_3122_:
{
return v___x_3123_;
}
}
}
}
}
}
}
else
{
lean_object* v_a_3130_; lean_object* v___x_3132_; uint8_t v_isShared_3133_; uint8_t v_isSharedCheck_3137_; 
lean_del_object(v___x_2950_);
lean_dec(v_snd_2948_);
lean_dec_ref(v_rootNew_2938_);
v_a_3130_ = lean_ctor_get(v___x_2954_, 0);
v_isSharedCheck_3137_ = !lean_is_exclusive(v___x_2954_);
if (v_isSharedCheck_3137_ == 0)
{
v___x_3132_ = v___x_2954_;
v_isShared_3133_ = v_isSharedCheck_3137_;
goto v_resetjp_3131_;
}
else
{
lean_inc(v_a_3130_);
lean_dec(v___x_2954_);
v___x_3132_ = lean_box(0);
v_isShared_3133_ = v_isSharedCheck_3137_;
goto v_resetjp_3131_;
}
v_resetjp_3131_:
{
lean_object* v___x_3135_; 
if (v_isShared_3133_ == 0)
{
v___x_3135_ = v___x_3132_;
goto v_reusejp_3134_;
}
else
{
lean_object* v_reuseFailAlloc_3136_; 
v_reuseFailAlloc_3136_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3136_, 0, v_a_3130_);
v___x_3135_ = v_reuseFailAlloc_3136_;
goto v_reusejp_3134_;
}
v_reusejp_3134_:
{
return v___x_3135_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___boxed(lean_object* v_lhs_3140_, lean_object* v_rootNew_3141_, lean_object* v_a_3142_, lean_object* v_a_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_){
_start:
{
uint8_t v_a_27089__boxed_3151_; lean_object* v_res_3152_; 
v_a_27089__boxed_3151_ = lean_unbox(v_a_3142_);
v_res_3152_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_3140_, v_rootNew_3141_, v_a_27089__boxed_3151_, v_a_3143_, v___y_3144_, v___y_3145_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_);
lean_dec(v___y_3149_);
lean_dec_ref(v___y_3148_);
lean_dec(v___y_3147_);
lean_dec_ref(v___y_3146_);
lean_dec_ref(v___y_3145_);
lean_dec(v___y_3144_);
lean_dec_ref(v_lhs_3140_);
return v_res_3152_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(lean_object* v_lhs_3153_, lean_object* v_rootNew_3154_, lean_object* v_a_3155_, lean_object* v_a_3156_, lean_object* v_a_3157_, lean_object* v_a_3158_, lean_object* v_a_3159_, lean_object* v_a_3160_, lean_object* v_a_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_){
_start:
{
lean_object* v___x_3166_; 
v___x_3166_ = l_Lean_Meta_Sym_isFalseExpr___redArg(v_rootNew_3154_, v_a_3159_);
if (lean_obj_tag(v___x_3166_) == 0)
{
lean_object* v_a_3167_; lean_object* v___x_3168_; lean_object* v___x_3169_; uint8_t v___x_3170_; lean_object* v___x_3171_; 
v_a_3167_ = lean_ctor_get(v___x_3166_, 0);
lean_inc(v_a_3167_);
lean_dec_ref_known(v___x_3166_, 1);
v___x_3168_ = lean_box(0);
lean_inc_ref(v_lhs_3153_);
v___x_3169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3169_, 0, v___x_3168_);
lean_ctor_set(v___x_3169_, 1, v_lhs_3153_);
v___x_3170_ = lean_unbox(v_a_3167_);
lean_dec(v_a_3167_);
v___x_3171_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_3153_, v_rootNew_3154_, v___x_3170_, v___x_3169_, v_a_3155_, v_a_3159_, v_a_3161_, v_a_3162_, v_a_3163_, v_a_3164_);
lean_dec_ref(v_lhs_3153_);
if (lean_obj_tag(v___x_3171_) == 0)
{
lean_object* v_a_3172_; lean_object* v___x_3174_; uint8_t v_isShared_3175_; uint8_t v_isSharedCheck_3185_; 
v_a_3172_ = lean_ctor_get(v___x_3171_, 0);
v_isSharedCheck_3185_ = !lean_is_exclusive(v___x_3171_);
if (v_isSharedCheck_3185_ == 0)
{
v___x_3174_ = v___x_3171_;
v_isShared_3175_ = v_isSharedCheck_3185_;
goto v_resetjp_3173_;
}
else
{
lean_inc(v_a_3172_);
lean_dec(v___x_3171_);
v___x_3174_ = lean_box(0);
v_isShared_3175_ = v_isSharedCheck_3185_;
goto v_resetjp_3173_;
}
v_resetjp_3173_:
{
lean_object* v_fst_3176_; 
v_fst_3176_ = lean_ctor_get(v_a_3172_, 0);
lean_inc(v_fst_3176_);
lean_dec(v_a_3172_);
if (lean_obj_tag(v_fst_3176_) == 0)
{
lean_object* v___x_3177_; lean_object* v___x_3179_; 
v___x_3177_ = lean_box(0);
if (v_isShared_3175_ == 0)
{
lean_ctor_set(v___x_3174_, 0, v___x_3177_);
v___x_3179_ = v___x_3174_;
goto v_reusejp_3178_;
}
else
{
lean_object* v_reuseFailAlloc_3180_; 
v_reuseFailAlloc_3180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3180_, 0, v___x_3177_);
v___x_3179_ = v_reuseFailAlloc_3180_;
goto v_reusejp_3178_;
}
v_reusejp_3178_:
{
return v___x_3179_;
}
}
else
{
lean_object* v_val_3181_; lean_object* v___x_3183_; 
v_val_3181_ = lean_ctor_get(v_fst_3176_, 0);
lean_inc(v_val_3181_);
lean_dec_ref_known(v_fst_3176_, 1);
if (v_isShared_3175_ == 0)
{
lean_ctor_set(v___x_3174_, 0, v_val_3181_);
v___x_3183_ = v___x_3174_;
goto v_reusejp_3182_;
}
else
{
lean_object* v_reuseFailAlloc_3184_; 
v_reuseFailAlloc_3184_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3184_, 0, v_val_3181_);
v___x_3183_ = v_reuseFailAlloc_3184_;
goto v_reusejp_3182_;
}
v_reusejp_3182_:
{
return v___x_3183_;
}
}
}
}
else
{
lean_object* v_a_3186_; lean_object* v___x_3188_; uint8_t v_isShared_3189_; uint8_t v_isSharedCheck_3193_; 
v_a_3186_ = lean_ctor_get(v___x_3171_, 0);
v_isSharedCheck_3193_ = !lean_is_exclusive(v___x_3171_);
if (v_isSharedCheck_3193_ == 0)
{
v___x_3188_ = v___x_3171_;
v_isShared_3189_ = v_isSharedCheck_3193_;
goto v_resetjp_3187_;
}
else
{
lean_inc(v_a_3186_);
lean_dec(v___x_3171_);
v___x_3188_ = lean_box(0);
v_isShared_3189_ = v_isSharedCheck_3193_;
goto v_resetjp_3187_;
}
v_resetjp_3187_:
{
lean_object* v___x_3191_; 
if (v_isShared_3189_ == 0)
{
v___x_3191_ = v___x_3188_;
goto v_reusejp_3190_;
}
else
{
lean_object* v_reuseFailAlloc_3192_; 
v_reuseFailAlloc_3192_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3192_, 0, v_a_3186_);
v___x_3191_ = v_reuseFailAlloc_3192_;
goto v_reusejp_3190_;
}
v_reusejp_3190_:
{
return v___x_3191_;
}
}
}
}
else
{
lean_object* v_a_3194_; lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3201_; 
lean_dec_ref(v_rootNew_3154_);
lean_dec_ref(v_lhs_3153_);
v_a_3194_ = lean_ctor_get(v___x_3166_, 0);
v_isSharedCheck_3201_ = !lean_is_exclusive(v___x_3166_);
if (v_isSharedCheck_3201_ == 0)
{
v___x_3196_ = v___x_3166_;
v_isShared_3197_ = v_isSharedCheck_3201_;
goto v_resetjp_3195_;
}
else
{
lean_inc(v_a_3194_);
lean_dec(v___x_3166_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3201_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
lean_object* v___x_3199_; 
if (v_isShared_3197_ == 0)
{
v___x_3199_ = v___x_3196_;
goto v_reusejp_3198_;
}
else
{
lean_object* v_reuseFailAlloc_3200_; 
v_reuseFailAlloc_3200_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3200_, 0, v_a_3194_);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots___boxed(lean_object* v_lhs_3202_, lean_object* v_rootNew_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_, lean_object* v_a_3206_, lean_object* v_a_3207_, lean_object* v_a_3208_, lean_object* v_a_3209_, lean_object* v_a_3210_, lean_object* v_a_3211_, lean_object* v_a_3212_, lean_object* v_a_3213_, lean_object* v_a_3214_){
_start:
{
lean_object* v_res_3215_; 
v_res_3215_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(v_lhs_3202_, v_rootNew_3203_, v_a_3204_, v_a_3205_, v_a_3206_, v_a_3207_, v_a_3208_, v_a_3209_, v_a_3210_, v_a_3211_, v_a_3212_, v_a_3213_);
lean_dec(v_a_3213_);
lean_dec_ref(v_a_3212_);
lean_dec(v_a_3211_);
lean_dec_ref(v_a_3210_);
lean_dec(v_a_3209_);
lean_dec_ref(v_a_3208_);
lean_dec(v_a_3207_);
lean_dec_ref(v_a_3206_);
lean_dec(v_a_3205_);
lean_dec(v_a_3204_);
return v_res_3215_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0(lean_object* v___x_3216_, lean_object* v_00_u03b2_3217_, lean_object* v_x_3218_, lean_object* v_x_3219_){
_start:
{
lean_object* v___x_3220_; 
v___x_3220_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___redArg(v___x_3216_, v_x_3218_, v_x_3219_);
return v___x_3220_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0___boxed(lean_object* v___x_3221_, lean_object* v_00_u03b2_3222_, lean_object* v_x_3223_, lean_object* v_x_3224_){
_start:
{
lean_object* v_res_3225_; 
v_res_3225_ = l_Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0(v___x_3221_, v_00_u03b2_3222_, v_x_3223_, v_x_3224_);
lean_dec_ref(v_x_3223_);
lean_dec_ref(v___x_3221_);
return v_res_3225_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1(lean_object* v___x_3226_, lean_object* v_00_u03b2_3227_, lean_object* v_x_3228_, lean_object* v_x_3229_, lean_object* v_x_3230_){
_start:
{
lean_object* v___x_3231_; 
v___x_3231_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___redArg(v___x_3226_, v_x_3228_, v_x_3229_, v_x_3230_);
return v___x_3231_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1___boxed(lean_object* v___x_3232_, lean_object* v_00_u03b2_3233_, lean_object* v_x_3234_, lean_object* v_x_3235_, lean_object* v_x_3236_){
_start:
{
lean_object* v_res_3237_; 
v_res_3237_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1(v___x_3232_, v_00_u03b2_3233_, v_x_3234_, v_x_3235_, v_x_3236_);
lean_dec_ref(v___x_3232_);
return v_res_3237_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2(lean_object* v_lhs_3238_, lean_object* v_rootNew_3239_, uint8_t v_a_3240_, lean_object* v_inst_3241_, lean_object* v_a_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_){
_start:
{
lean_object* v___x_3254_; 
v___x_3254_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg(v_lhs_3238_, v_rootNew_3239_, v_a_3240_, v_a_3242_, v___y_3243_, v___y_3247_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_);
return v___x_3254_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___boxed(lean_object* v_lhs_3255_, lean_object* v_rootNew_3256_, lean_object* v_a_3257_, lean_object* v_inst_3258_, lean_object* v_a_3259_, lean_object* v___y_3260_, lean_object* v___y_3261_, lean_object* v___y_3262_, lean_object* v___y_3263_, lean_object* v___y_3264_, lean_object* v___y_3265_, lean_object* v___y_3266_, lean_object* v___y_3267_, lean_object* v___y_3268_, lean_object* v___y_3269_, lean_object* v___y_3270_){
_start:
{
uint8_t v_a_27474__boxed_3271_; lean_object* v_res_3272_; 
v_a_27474__boxed_3271_ = lean_unbox(v_a_3257_);
v_res_3272_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2(v_lhs_3255_, v_rootNew_3256_, v_a_27474__boxed_3271_, v_inst_3258_, v_a_3259_, v___y_3260_, v___y_3261_, v___y_3262_, v___y_3263_, v___y_3264_, v___y_3265_, v___y_3266_, v___y_3267_, v___y_3268_, v___y_3269_);
lean_dec(v___y_3269_);
lean_dec_ref(v___y_3268_);
lean_dec(v___y_3267_);
lean_dec_ref(v___y_3266_);
lean_dec(v___y_3265_);
lean_dec_ref(v___y_3264_);
lean_dec(v___y_3263_);
lean_dec_ref(v___y_3262_);
lean_dec(v___y_3261_);
lean_dec(v___y_3260_);
lean_dec_ref(v_lhs_3255_);
return v_res_3272_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0(lean_object* v___x_3273_, lean_object* v_00_u03b2_3274_, lean_object* v_x_3275_, size_t v_x_3276_, lean_object* v_x_3277_){
_start:
{
lean_object* v___x_3278_; 
lean_inc_ref(v_x_3275_);
v___x_3278_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___redArg(v___x_3273_, v_x_3275_, v_x_3276_, v_x_3277_);
return v___x_3278_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0___boxed(lean_object* v___x_3279_, lean_object* v_00_u03b2_3280_, lean_object* v_x_3281_, lean_object* v_x_3282_, lean_object* v_x_3283_){
_start:
{
size_t v_x_27517__boxed_3284_; lean_object* v_res_3285_; 
v_x_27517__boxed_3284_ = lean_unbox_usize(v_x_3282_);
lean_dec(v_x_3282_);
v_res_3285_ = l_Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0(v___x_3279_, v_00_u03b2_3280_, v_x_3281_, v_x_27517__boxed_3284_, v_x_3283_);
lean_dec_ref(v_x_3281_);
lean_dec_ref(v___x_3279_);
return v_res_3285_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2(lean_object* v___x_3286_, lean_object* v_00_u03b2_3287_, lean_object* v_x_3288_, size_t v_x_3289_, size_t v_x_3290_, lean_object* v_x_3291_, lean_object* v_x_3292_){
_start:
{
lean_object* v___x_3293_; 
v___x_3293_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___redArg(v___x_3286_, v_x_3288_, v_x_3289_, v_x_3290_, v_x_3291_, v_x_3292_);
return v___x_3293_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2___boxed(lean_object* v___x_3294_, lean_object* v_00_u03b2_3295_, lean_object* v_x_3296_, lean_object* v_x_3297_, lean_object* v_x_3298_, lean_object* v_x_3299_, lean_object* v_x_3300_){
_start:
{
size_t v_x_27531__boxed_3301_; size_t v_x_27532__boxed_3302_; lean_object* v_res_3303_; 
v_x_27531__boxed_3301_ = lean_unbox_usize(v_x_3297_);
lean_dec(v_x_3297_);
v_x_27532__boxed_3302_ = lean_unbox_usize(v_x_3298_);
lean_dec(v_x_3298_);
v_res_3303_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2(v___x_3294_, v_00_u03b2_3295_, v_x_3296_, v_x_27531__boxed_3301_, v_x_27532__boxed_3302_, v_x_3299_, v_x_3300_);
lean_dec_ref(v___x_3294_);
return v_res_3303_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1(lean_object* v___x_3304_, lean_object* v_00_u03b2_3305_, lean_object* v_keys_3306_, lean_object* v_vals_3307_, lean_object* v_heq_3308_, lean_object* v_i_3309_, lean_object* v_k_3310_){
_start:
{
lean_object* v___x_3311_; 
v___x_3311_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___redArg(v___x_3304_, v_keys_3306_, v_vals_3307_, v_i_3309_, v_k_3310_);
return v___x_3311_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1___boxed(lean_object* v___x_3312_, lean_object* v_00_u03b2_3313_, lean_object* v_keys_3314_, lean_object* v_vals_3315_, lean_object* v_heq_3316_, lean_object* v_i_3317_, lean_object* v_k_3318_){
_start:
{
lean_object* v_res_3319_; 
v_res_3319_ = l_Lean_PersistentHashMap_findEntryAtAux___at___00Lean_PersistentHashMap_findEntryAux___at___00Lean_PersistentHashMap_findEntry_x3f___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__0_spec__0_spec__1(v___x_3312_, v_00_u03b2_3313_, v_keys_3314_, v_vals_3315_, v_heq_3316_, v_i_3317_, v_k_3318_);
lean_dec_ref(v_vals_3315_);
lean_dec_ref(v_keys_3314_);
lean_dec_ref(v___x_3312_);
return v_res_3319_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4(lean_object* v___x_3320_, lean_object* v_00_u03b2_3321_, lean_object* v_n_3322_, lean_object* v_k_3323_, lean_object* v_v_3324_){
_start:
{
lean_object* v___x_3325_; 
v___x_3325_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___redArg(v___x_3320_, v_n_3322_, v_k_3323_, v_v_3324_);
return v___x_3325_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4___boxed(lean_object* v___x_3326_, lean_object* v_00_u03b2_3327_, lean_object* v_n_3328_, lean_object* v_k_3329_, lean_object* v_v_3330_){
_start:
{
lean_object* v_res_3331_; 
v_res_3331_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4(v___x_3326_, v_00_u03b2_3327_, v_n_3328_, v_k_3329_, v_v_3330_);
lean_dec_ref(v___x_3326_);
return v_res_3331_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5(lean_object* v___x_3332_, lean_object* v_00_u03b2_3333_, size_t v_depth_3334_, lean_object* v_keys_3335_, lean_object* v_vals_3336_, lean_object* v_heq_3337_, lean_object* v_i_3338_, lean_object* v_entries_3339_){
_start:
{
lean_object* v___x_3340_; 
v___x_3340_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___redArg(v___x_3332_, v_depth_3334_, v_keys_3335_, v_vals_3336_, v_i_3338_, v_entries_3339_);
return v___x_3340_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5___boxed(lean_object* v___x_3341_, lean_object* v_00_u03b2_3342_, lean_object* v_depth_3343_, lean_object* v_keys_3344_, lean_object* v_vals_3345_, lean_object* v_heq_3346_, lean_object* v_i_3347_, lean_object* v_entries_3348_){
_start:
{
size_t v_depth_boxed_3349_; lean_object* v_res_3350_; 
v_depth_boxed_3349_ = lean_unbox_usize(v_depth_3343_);
lean_dec(v_depth_3343_);
v_res_3350_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__5(v___x_3341_, v_00_u03b2_3342_, v_depth_boxed_3349_, v_keys_3344_, v_vals_3345_, v_heq_3346_, v_i_3347_, v_entries_3348_);
lean_dec_ref(v_vals_3345_);
lean_dec_ref(v_keys_3344_);
lean_dec_ref(v___x_3341_);
return v_res_3350_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6(lean_object* v___x_3351_, lean_object* v_00_u03b2_3352_, lean_object* v_x_3353_, lean_object* v_x_3354_, lean_object* v_x_3355_, lean_object* v_x_3356_){
_start:
{
lean_object* v___x_3357_; 
v___x_3357_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___redArg(v___x_3351_, v_x_3353_, v_x_3354_, v_x_3355_, v_x_3356_);
return v___x_3357_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v___x_3358_, lean_object* v_00_u03b2_3359_, lean_object* v_x_3360_, lean_object* v_x_3361_, lean_object* v_x_3362_, lean_object* v_x_3363_){
_start:
{
lean_object* v_res_3364_; 
v_res_3364_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__1_spec__2_spec__4_spec__6(v___x_3358_, v_00_u03b2_3359_, v_x_3360_, v_x_3361_, v_x_3362_, v_x_3363_);
lean_dec_ref(v___x_3358_);
return v_res_3364_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(lean_object* v_as_x27_3365_, lean_object* v_b_3366_, lean_object* v___y_3367_, lean_object* v___y_3368_, lean_object* v___y_3369_, lean_object* v___y_3370_, lean_object* v___y_3371_, lean_object* v___y_3372_, lean_object* v___y_3373_, lean_object* v___y_3374_, lean_object* v___y_3375_, lean_object* v___y_3376_){
_start:
{
if (lean_obj_tag(v_as_x27_3365_) == 0)
{
lean_object* v___x_3378_; 
v___x_3378_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3378_, 0, v_b_3366_);
return v___x_3378_;
}
else
{
lean_object* v_head_3379_; lean_object* v_tail_3380_; lean_object* v___x_3381_; lean_object* v___x_3382_; 
v_head_3379_ = lean_ctor_get(v_as_x27_3365_, 0);
v_tail_3380_ = lean_ctor_get(v_as_x27_3365_, 1);
v___x_3381_ = lean_box(0);
lean_inc(v_head_3379_);
v___x_3382_ = l_Lean_Meta_Grind_propagateUp(v_head_3379_, v___y_3367_, v___y_3368_, v___y_3369_, v___y_3370_, v___y_3371_, v___y_3372_, v___y_3373_, v___y_3374_, v___y_3375_, v___y_3376_);
if (lean_obj_tag(v___x_3382_) == 0)
{
lean_dec_ref_known(v___x_3382_, 1);
v_as_x27_3365_ = v_tail_3380_;
v_b_3366_ = v___x_3381_;
goto _start;
}
else
{
return v___x_3382_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg___boxed(lean_object* v_as_x27_3384_, lean_object* v_b_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_){
_start:
{
lean_object* v_res_3397_; 
v_res_3397_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v_as_x27_3384_, v_b_3385_, v___y_3386_, v___y_3387_, v___y_3388_, v___y_3389_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_);
lean_dec(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec(v___y_3393_);
lean_dec_ref(v___y_3392_);
lean_dec(v___y_3391_);
lean_dec_ref(v___y_3390_);
lean_dec(v___y_3389_);
lean_dec_ref(v___y_3388_);
lean_dec(v___y_3387_);
lean_dec(v___y_3386_);
lean_dec(v_as_x27_3384_);
return v_res_3397_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(lean_object* v_as_x27_3398_, lean_object* v_b_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_, lean_object* v___y_3403_, lean_object* v___y_3404_, lean_object* v___y_3405_, lean_object* v___y_3406_, lean_object* v___y_3407_, lean_object* v___y_3408_, lean_object* v___y_3409_){
_start:
{
if (lean_obj_tag(v_as_x27_3398_) == 0)
{
lean_object* v___x_3411_; 
v___x_3411_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3411_, 0, v_b_3399_);
return v___x_3411_;
}
else
{
lean_object* v_head_3412_; lean_object* v_tail_3413_; lean_object* v___x_3414_; lean_object* v___x_3415_; 
v_head_3412_ = lean_ctor_get(v_as_x27_3398_, 0);
v_tail_3413_ = lean_ctor_get(v_as_x27_3398_, 1);
v___x_3414_ = lean_box(0);
lean_inc(v_head_3412_);
v___x_3415_ = l_Lean_Meta_Grind_propagateDown(v_head_3412_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_, v___y_3408_, v___y_3409_);
if (lean_obj_tag(v___x_3415_) == 0)
{
lean_dec_ref_known(v___x_3415_, 1);
v_as_x27_3398_ = v_tail_3413_;
v_b_3399_ = v___x_3414_;
goto _start;
}
else
{
return v___x_3415_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg___boxed(lean_object* v_as_x27_3417_, lean_object* v_b_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_, lean_object* v___y_3422_, lean_object* v___y_3423_, lean_object* v___y_3424_, lean_object* v___y_3425_, lean_object* v___y_3426_, lean_object* v___y_3427_, lean_object* v___y_3428_, lean_object* v___y_3429_){
_start:
{
lean_object* v_res_3430_; 
v_res_3430_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v_as_x27_3417_, v_b_3418_, v___y_3419_, v___y_3420_, v___y_3421_, v___y_3422_, v___y_3423_, v___y_3424_, v___y_3425_, v___y_3426_, v___y_3427_, v___y_3428_);
lean_dec(v___y_3428_);
lean_dec_ref(v___y_3427_);
lean_dec(v___y_3426_);
lean_dec_ref(v___y_3425_);
lean_dec(v___y_3424_);
lean_dec_ref(v___y_3423_);
lean_dec(v___y_3422_);
lean_dec_ref(v___y_3421_);
lean_dec(v___y_3420_);
lean_dec(v___y_3419_);
lean_dec(v_as_x27_3417_);
return v_res_3430_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1(void){
_start:
{
lean_object* v_cls_3434_; lean_object* v___x_3435_; lean_object* v___x_3436_; 
v_cls_3434_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_3435_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_3436_ = l_Lean_Name_append(v___x_3435_, v_cls_3434_);
return v___x_3436_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3(void){
_start:
{
lean_object* v___x_3438_; lean_object* v___x_3439_; 
v___x_3438_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__2));
v___x_3439_ = l_Lean_stringToMessageData(v___x_3438_);
return v___x_3439_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5(void){
_start:
{
lean_object* v___x_3441_; lean_object* v___x_3442_; 
v___x_3441_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__4));
v___x_3442_ = l_Lean_stringToMessageData(v___x_3441_);
return v___x_3442_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7(void){
_start:
{
lean_object* v___x_3444_; lean_object* v___x_3445_; 
v___x_3444_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__6));
v___x_3445_ = l_Lean_stringToMessageData(v___x_3444_);
return v___x_3445_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9(void){
_start:
{
lean_object* v___x_3447_; lean_object* v___x_3448_; 
v___x_3447_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__8));
v___x_3448_ = l_Lean_stringToMessageData(v___x_3447_);
return v___x_3448_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(lean_object* v_proof_3449_, uint8_t v_isHEq_3450_, lean_object* v_lhs_3451_, lean_object* v_rhs_3452_, lean_object* v_lhsNode_3453_, lean_object* v_rhsNode_3454_, lean_object* v_lhsRoot_3455_, lean_object* v_rhsRoot_3456_, uint8_t v_flipped_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_, lean_object* v_a_3460_, lean_object* v_a_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_){
_start:
{
lean_object* v___y_3470_; lean_object* v___y_3471_; lean_object* v___y_3472_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3477_; lean_object* v___y_3478_; lean_object* v___y_3479_; lean_object* v___y_3480_; lean_object* v___y_3481_; lean_object* v___y_3482_; lean_object* v___y_3483_; lean_object* v___y_3484_; lean_object* v___y_3485_; lean_object* v___y_3522_; uint8_t v___y_3523_; lean_object* v___y_3524_; lean_object* v___y_3525_; lean_object* v___y_3526_; lean_object* v___y_3527_; lean_object* v___y_3528_; lean_object* v___y_3529_; lean_object* v___y_3530_; lean_object* v___y_3531_; lean_object* v___y_3532_; lean_object* v___y_3533_; lean_object* v___y_3534_; lean_object* v___y_3535_; lean_object* v___y_3536_; lean_object* v___y_3537_; lean_object* v___y_3538_; lean_object* v___y_3539_; lean_object* v___y_3540_; lean_object* v___y_3541_; lean_object* v___y_3542_; uint8_t v___y_3543_; lean_object* v___y_3544_; lean_object* v___y_3545_; uint8_t v___y_3546_; lean_object* v___y_3547_; lean_object* v___y_3548_; lean_object* v___y_3549_; lean_object* v___y_3550_; uint8_t v___y_3551_; lean_object* v___y_3552_; lean_object* v___y_3553_; uint8_t v___y_3554_; lean_object* v___y_3555_; lean_object* v___y_3556_; lean_object* v___y_3557_; uint8_t v___y_3558_; lean_object* v___y_3588_; lean_object* v___y_3589_; lean_object* v___y_3590_; uint8_t v___y_3591_; lean_object* v___y_3592_; lean_object* v___y_3593_; lean_object* v___y_3594_; lean_object* v___y_3595_; lean_object* v___y_3596_; lean_object* v___y_3597_; lean_object* v___y_3598_; lean_object* v___y_3599_; lean_object* v___y_3600_; lean_object* v___y_3601_; lean_object* v___y_3602_; lean_object* v___y_3603_; lean_object* v___y_3604_; lean_object* v___y_3605_; lean_object* v___y_3606_; lean_object* v___y_3607_; lean_object* v___y_3608_; lean_object* v___y_3609_; uint8_t v___y_3610_; uint8_t v___y_3640_; lean_object* v___y_3641_; lean_object* v___y_3642_; lean_object* v___y_3643_; lean_object* v___y_3644_; uint8_t v___y_3645_; lean_object* v___y_3646_; lean_object* v___y_3647_; lean_object* v___y_3648_; lean_object* v___y_3649_; lean_object* v___y_3650_; lean_object* v___y_3651_; lean_object* v___y_3652_; lean_object* v___y_3653_; lean_object* v___y_3654_; lean_object* v___y_3655_; lean_object* v___y_3656_; lean_object* v___y_3657_; lean_object* v___y_3658_; lean_object* v___y_3659_; lean_object* v___y_3660_; lean_object* v___y_3661_; lean_object* v_toCold_3715_; lean_object* v_options_3716_; lean_object* v_inheritedTraceOptions_3717_; uint8_t v_hasTrace_3718_; lean_object* v_cls_3719_; lean_object* v___y_3721_; lean_object* v___y_3722_; lean_object* v___y_3723_; lean_object* v___y_3724_; lean_object* v_fns_u2082_3725_; lean_object* v___y_3726_; lean_object* v___y_3727_; lean_object* v___y_3728_; lean_object* v___y_3729_; lean_object* v___y_3730_; lean_object* v___y_3731_; lean_object* v___y_3732_; lean_object* v___y_3733_; lean_object* v___y_3734_; lean_object* v___y_3735_; lean_object* v___y_3809_; lean_object* v___y_3810_; lean_object* v___y_3811_; lean_object* v_fns_u2081_3812_; lean_object* v___y_3813_; lean_object* v___y_3814_; lean_object* v___y_3815_; lean_object* v___y_3816_; lean_object* v___y_3817_; lean_object* v___y_3818_; lean_object* v___y_3819_; lean_object* v___y_3820_; lean_object* v___y_3821_; lean_object* v___y_3822_; lean_object* v___y_3839_; lean_object* v___y_3840_; lean_object* v___y_3841_; lean_object* v___y_3842_; lean_object* v___y_3843_; lean_object* v___y_3844_; lean_object* v___y_3845_; lean_object* v___y_3846_; lean_object* v___y_3847_; lean_object* v___y_3848_; 
v_toCold_3715_ = lean_ctor_get(v_a_3466_, 0);
v_options_3716_ = lean_ctor_get(v_toCold_3715_, 2);
v_inheritedTraceOptions_3717_ = lean_ctor_get(v_toCold_3715_, 11);
v_hasTrace_3718_ = lean_ctor_get_uint8(v_options_3716_, sizeof(void*)*1);
v_cls_3719_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
if (v_hasTrace_3718_ == 0)
{
v___y_3839_ = v_a_3458_;
v___y_3840_ = v_a_3459_;
v___y_3841_ = v_a_3460_;
v___y_3842_ = v_a_3461_;
v___y_3843_ = v_a_3462_;
v___y_3844_ = v_a_3463_;
v___y_3845_ = v_a_3464_;
v___y_3846_ = v_a_3465_;
v___y_3847_ = v_a_3466_;
v___y_3848_ = v_a_3467_;
goto v___jp_3838_;
}
else
{
lean_object* v___x_3919_; uint8_t v___x_3920_; 
v___x_3919_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_3920_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3717_, v_options_3716_, v___x_3919_);
if (v___x_3920_ == 0)
{
v___y_3839_ = v_a_3458_;
v___y_3840_ = v_a_3459_;
v___y_3841_ = v_a_3460_;
v___y_3842_ = v_a_3461_;
v___y_3843_ = v_a_3462_;
v___y_3844_ = v_a_3463_;
v___y_3845_ = v_a_3464_;
v___y_3846_ = v_a_3465_;
v___y_3847_ = v_a_3466_;
v___y_3848_ = v_a_3467_;
goto v___jp_3838_;
}
else
{
lean_object* v___x_3921_; 
v___x_3921_ = l_Lean_Meta_Grind_updateLastTag(v_a_3458_, v_a_3459_, v_a_3460_, v_a_3461_, v_a_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_);
if (lean_obj_tag(v___x_3921_) == 0)
{
lean_object* v___x_3922_; 
lean_dec_ref_known(v___x_3921_, 1);
lean_inc_ref(v_lhs_3451_);
v___x_3922_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_3451_, v_a_3458_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_);
if (lean_obj_tag(v___x_3922_) == 0)
{
lean_object* v_a_3923_; lean_object* v___x_3924_; 
v_a_3923_ = lean_ctor_get(v___x_3922_, 0);
lean_inc(v_a_3923_);
lean_dec_ref_known(v___x_3922_, 1);
lean_inc_ref(v_rhs_3452_);
v___x_3924_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_rhs_3452_, v_a_3458_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_);
if (lean_obj_tag(v___x_3924_) == 0)
{
lean_object* v_a_3925_; lean_object* v___x_3926_; lean_object* v___x_3927_; lean_object* v___x_3928_; lean_object* v___x_3929_; lean_object* v___x_3930_; lean_object* v___x_3931_; 
v_a_3925_ = lean_ctor_get(v___x_3924_, 0);
lean_inc(v_a_3925_);
lean_dec_ref_known(v___x_3924_, 1);
v___x_3926_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__7);
v___x_3927_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3927_, 0, v___x_3926_);
lean_ctor_set(v___x_3927_, 1, v_a_3923_);
v___x_3928_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__9);
v___x_3929_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3929_, 0, v___x_3927_);
lean_ctor_set(v___x_3929_, 1, v___x_3928_);
v___x_3930_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3930_, 0, v___x_3929_);
lean_ctor_set(v___x_3930_, 1, v_a_3925_);
v___x_3931_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_3719_, v___x_3930_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_);
if (lean_obj_tag(v___x_3931_) == 0)
{
lean_dec_ref_known(v___x_3931_, 1);
v___y_3839_ = v_a_3458_;
v___y_3840_ = v_a_3459_;
v___y_3841_ = v_a_3460_;
v___y_3842_ = v_a_3461_;
v___y_3843_ = v_a_3462_;
v___y_3844_ = v_a_3463_;
v___y_3845_ = v_a_3464_;
v___y_3846_ = v_a_3465_;
v___y_3847_ = v_a_3466_;
v___y_3848_ = v_a_3467_;
goto v___jp_3838_;
}
else
{
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhsNode_3453_);
lean_dec_ref(v_rhs_3452_);
lean_dec_ref(v_lhs_3451_);
lean_dec_ref(v_proof_3449_);
return v___x_3931_;
}
}
else
{
lean_object* v_a_3932_; lean_object* v___x_3934_; uint8_t v_isShared_3935_; uint8_t v_isSharedCheck_3939_; 
lean_dec(v_a_3923_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhsNode_3453_);
lean_dec_ref(v_rhs_3452_);
lean_dec_ref(v_lhs_3451_);
lean_dec_ref(v_proof_3449_);
v_a_3932_ = lean_ctor_get(v___x_3924_, 0);
v_isSharedCheck_3939_ = !lean_is_exclusive(v___x_3924_);
if (v_isSharedCheck_3939_ == 0)
{
v___x_3934_ = v___x_3924_;
v_isShared_3935_ = v_isSharedCheck_3939_;
goto v_resetjp_3933_;
}
else
{
lean_inc(v_a_3932_);
lean_dec(v___x_3924_);
v___x_3934_ = lean_box(0);
v_isShared_3935_ = v_isSharedCheck_3939_;
goto v_resetjp_3933_;
}
v_resetjp_3933_:
{
lean_object* v___x_3937_; 
if (v_isShared_3935_ == 0)
{
v___x_3937_ = v___x_3934_;
goto v_reusejp_3936_;
}
else
{
lean_object* v_reuseFailAlloc_3938_; 
v_reuseFailAlloc_3938_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3938_, 0, v_a_3932_);
v___x_3937_ = v_reuseFailAlloc_3938_;
goto v_reusejp_3936_;
}
v_reusejp_3936_:
{
return v___x_3937_;
}
}
}
}
else
{
lean_object* v_a_3940_; lean_object* v___x_3942_; uint8_t v_isShared_3943_; uint8_t v_isSharedCheck_3947_; 
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhsNode_3453_);
lean_dec_ref(v_rhs_3452_);
lean_dec_ref(v_lhs_3451_);
lean_dec_ref(v_proof_3449_);
v_a_3940_ = lean_ctor_get(v___x_3922_, 0);
v_isSharedCheck_3947_ = !lean_is_exclusive(v___x_3922_);
if (v_isSharedCheck_3947_ == 0)
{
v___x_3942_ = v___x_3922_;
v_isShared_3943_ = v_isSharedCheck_3947_;
goto v_resetjp_3941_;
}
else
{
lean_inc(v_a_3940_);
lean_dec(v___x_3922_);
v___x_3942_ = lean_box(0);
v_isShared_3943_ = v_isSharedCheck_3947_;
goto v_resetjp_3941_;
}
v_resetjp_3941_:
{
lean_object* v___x_3945_; 
if (v_isShared_3943_ == 0)
{
v___x_3945_ = v___x_3942_;
goto v_reusejp_3944_;
}
else
{
lean_object* v_reuseFailAlloc_3946_; 
v_reuseFailAlloc_3946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3946_, 0, v_a_3940_);
v___x_3945_ = v_reuseFailAlloc_3946_;
goto v_reusejp_3944_;
}
v_reusejp_3944_:
{
return v___x_3945_;
}
}
}
}
else
{
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhsNode_3453_);
lean_dec_ref(v_rhs_3452_);
lean_dec_ref(v_lhs_3451_);
lean_dec_ref(v_proof_3449_);
return v___x_3921_;
}
}
}
v___jp_3469_:
{
lean_object* v___x_3486_; 
v___x_3486_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_3476_);
if (lean_obj_tag(v___x_3486_) == 0)
{
lean_object* v_a_3487_; lean_object* v___x_3489_; uint8_t v_isShared_3490_; uint8_t v_isSharedCheck_3512_; 
v_a_3487_ = lean_ctor_get(v___x_3486_, 0);
v_isSharedCheck_3512_ = !lean_is_exclusive(v___x_3486_);
if (v_isSharedCheck_3512_ == 0)
{
v___x_3489_ = v___x_3486_;
v_isShared_3490_ = v_isSharedCheck_3512_;
goto v_resetjp_3488_;
}
else
{
lean_inc(v_a_3487_);
lean_dec(v___x_3486_);
v___x_3489_ = lean_box(0);
v_isShared_3490_ = v_isSharedCheck_3512_;
goto v_resetjp_3488_;
}
v_resetjp_3488_:
{
uint8_t v___x_3491_; 
v___x_3491_ = lean_unbox(v_a_3487_);
lean_dec(v_a_3487_);
if (v___x_3491_ == 0)
{
lean_object* v___x_3492_; lean_object* v___x_3493_; lean_object* v___x_3494_; 
lean_del_object(v___x_3489_);
v___x_3492_ = l_Lean_Meta_Grind_ParentSet_elems(v___y_3470_);
lean_dec_ref(v___y_3470_);
v___x_3493_ = lean_box(0);
v___x_3494_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v___x_3492_, v___x_3493_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_);
lean_dec(v___x_3492_);
if (lean_obj_tag(v___x_3494_) == 0)
{
lean_object* v___x_3495_; 
lean_dec_ref_known(v___x_3494_, 1);
v___x_3495_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v___y_3472_, v___x_3493_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_);
if (lean_obj_tag(v___x_3495_) == 0)
{
lean_object* v___x_3496_; 
lean_dec_ref_known(v___x_3495_, 1);
v___x_3496_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_propagateUnitConstFuns(v___y_3471_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_);
lean_dec_ref(v___y_3475_);
lean_dec_ref(v___y_3471_);
if (lean_obj_tag(v___x_3496_) == 0)
{
lean_object* v___x_3497_; 
lean_dec_ref_known(v___x_3496_, 1);
v___x_3497_ = l_Lean_Meta_Grind_PendingSolverPropagations_propagate(v___y_3474_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_);
if (lean_obj_tag(v___x_3497_) == 0)
{
lean_object* v___x_3499_; uint8_t v_isShared_3500_; uint8_t v_isSharedCheck_3506_; 
v_isSharedCheck_3506_ = !lean_is_exclusive(v___x_3497_);
if (v_isSharedCheck_3506_ == 0)
{
lean_object* v_unused_3507_; 
v_unused_3507_ = lean_ctor_get(v___x_3497_, 0);
lean_dec(v_unused_3507_);
v___x_3499_ = v___x_3497_;
v_isShared_3500_ = v_isSharedCheck_3506_;
goto v_resetjp_3498_;
}
else
{
lean_dec(v___x_3497_);
v___x_3499_ = lean_box(0);
v_isShared_3500_ = v_isSharedCheck_3506_;
goto v_resetjp_3498_;
}
v_resetjp_3498_:
{
uint8_t v___x_3501_; 
v___x_3501_ = l_Lean_Expr_isTrue(v___y_3473_);
lean_dec_ref(v___y_3473_);
if (v___x_3501_ == 0)
{
lean_object* v___x_3503_; 
lean_dec(v___y_3472_);
if (v_isShared_3500_ == 0)
{
lean_ctor_set(v___x_3499_, 0, v___x_3493_);
v___x_3503_ = v___x_3499_;
goto v_reusejp_3502_;
}
else
{
lean_object* v_reuseFailAlloc_3504_; 
v_reuseFailAlloc_3504_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3504_, 0, v___x_3493_);
v___x_3503_ = v_reuseFailAlloc_3504_;
goto v_reusejp_3502_;
}
v_reusejp_3502_:
{
return v___x_3503_;
}
}
else
{
lean_object* v___x_3505_; 
lean_del_object(v___x_3499_);
v___x_3505_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_checkDelayedThmInsts(v___y_3472_, v___y_3476_, v___y_3477_, v___y_3478_, v___y_3479_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_, v___y_3484_, v___y_3485_);
lean_dec(v___y_3472_);
return v___x_3505_;
}
}
}
else
{
lean_dec_ref(v___y_3473_);
lean_dec(v___y_3472_);
return v___x_3497_;
}
}
else
{
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
lean_dec(v___y_3472_);
return v___x_3496_;
}
}
else
{
lean_dec_ref(v___y_3475_);
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
lean_dec(v___y_3472_);
lean_dec_ref(v___y_3471_);
return v___x_3495_;
}
}
else
{
lean_dec_ref(v___y_3475_);
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
lean_dec(v___y_3472_);
lean_dec_ref(v___y_3471_);
return v___x_3494_;
}
}
else
{
lean_object* v___x_3508_; lean_object* v___x_3510_; 
lean_dec_ref(v___y_3475_);
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
lean_dec(v___y_3472_);
lean_dec_ref(v___y_3471_);
lean_dec_ref(v___y_3470_);
v___x_3508_ = lean_box(0);
if (v_isShared_3490_ == 0)
{
lean_ctor_set(v___x_3489_, 0, v___x_3508_);
v___x_3510_ = v___x_3489_;
goto v_reusejp_3509_;
}
else
{
lean_object* v_reuseFailAlloc_3511_; 
v_reuseFailAlloc_3511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3511_, 0, v___x_3508_);
v___x_3510_ = v_reuseFailAlloc_3511_;
goto v_reusejp_3509_;
}
v_reusejp_3509_:
{
return v___x_3510_;
}
}
}
}
else
{
lean_object* v_a_3513_; lean_object* v___x_3515_; uint8_t v_isShared_3516_; uint8_t v_isSharedCheck_3520_; 
lean_dec_ref(v___y_3475_);
lean_dec(v___y_3474_);
lean_dec_ref(v___y_3473_);
lean_dec(v___y_3472_);
lean_dec_ref(v___y_3471_);
lean_dec_ref(v___y_3470_);
v_a_3513_ = lean_ctor_get(v___x_3486_, 0);
v_isSharedCheck_3520_ = !lean_is_exclusive(v___x_3486_);
if (v_isSharedCheck_3520_ == 0)
{
v___x_3515_ = v___x_3486_;
v_isShared_3516_ = v_isSharedCheck_3520_;
goto v_resetjp_3514_;
}
else
{
lean_inc(v_a_3513_);
lean_dec(v___x_3486_);
v___x_3515_ = lean_box(0);
v_isShared_3516_ = v_isSharedCheck_3520_;
goto v_resetjp_3514_;
}
v_resetjp_3514_:
{
lean_object* v___x_3518_; 
if (v_isShared_3516_ == 0)
{
v___x_3518_ = v___x_3515_;
goto v_reusejp_3517_;
}
else
{
lean_object* v_reuseFailAlloc_3519_; 
v_reuseFailAlloc_3519_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3519_, 0, v_a_3513_);
v___x_3518_ = v_reuseFailAlloc_3519_;
goto v_reusejp_3517_;
}
v_reusejp_3517_:
{
return v___x_3518_;
}
}
}
}
v___jp_3521_:
{
lean_object* v___x_3559_; lean_object* v___x_3560_; 
lean_inc_ref(v___y_3557_);
v___x_3559_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v___x_3559_, 0, v___y_3557_);
lean_ctor_set(v___x_3559_, 1, v___y_3550_);
lean_ctor_set(v___x_3559_, 2, v___y_3540_);
lean_ctor_set(v___x_3559_, 3, v___y_3529_);
lean_ctor_set(v___x_3559_, 4, v___y_3539_);
lean_ctor_set(v___x_3559_, 5, v___y_3528_);
lean_ctor_set(v___x_3559_, 6, v___y_3552_);
lean_ctor_set(v___x_3559_, 7, v___y_3541_);
lean_ctor_set(v___x_3559_, 8, v___y_3544_);
lean_ctor_set(v___x_3559_, 9, v___y_3525_);
lean_ctor_set(v___x_3559_, 10, v___y_3547_);
lean_ctor_set(v___x_3559_, 11, v___y_3555_);
lean_ctor_set_uint8(v___x_3559_, sizeof(void*)*12, v___y_3543_);
lean_ctor_set_uint8(v___x_3559_, sizeof(void*)*12 + 1, v___y_3523_);
lean_ctor_set_uint8(v___x_3559_, sizeof(void*)*12 + 2, v___y_3546_);
lean_ctor_set_uint8(v___x_3559_, sizeof(void*)*12 + 3, v___y_3558_);
lean_ctor_set_uint8(v___x_3559_, sizeof(void*)*12 + 4, v___y_3551_);
lean_ctor_set_uint8(v___x_3559_, sizeof(void*)*12 + 5, v___y_3554_);
lean_inc_ref(v___y_3524_);
v___x_3560_ = l_Lean_Meta_Grind_setENode___redArg(v___y_3524_, v___x_3559_, v___y_3522_);
if (lean_obj_tag(v___x_3560_) == 0)
{
lean_object* v___x_3561_; 
lean_dec_ref_known(v___x_3560_, 1);
lean_inc_ref(v___y_3536_);
v___x_3561_ = l_Lean_Meta_Grind_propagateBeta(v___y_3536_, v___y_3545_, v___y_3522_, v___y_3530_, v___y_3553_, v___y_3548_, v___y_3527_, v___y_3542_, v___y_3537_, v___y_3534_, v___y_3526_, v___y_3556_);
if (lean_obj_tag(v___x_3561_) == 0)
{
lean_object* v___x_3562_; 
lean_dec_ref_known(v___x_3561_, 1);
lean_inc_ref(v___y_3549_);
v___x_3562_ = l_Lean_Meta_Grind_propagateBeta(v___y_3549_, v___y_3531_, v___y_3522_, v___y_3530_, v___y_3553_, v___y_3548_, v___y_3527_, v___y_3542_, v___y_3537_, v___y_3534_, v___y_3526_, v___y_3556_);
if (lean_obj_tag(v___x_3562_) == 0)
{
lean_object* v___x_3563_; 
lean_dec_ref_known(v___x_3562_, 1);
v___x_3563_ = l_Lean_Meta_Grind_Solvers_mergeTerms___redArg(v___y_3538_, v_lhsRoot_3455_, v___y_3551_, v___y_3522_, v___y_3537_, v___y_3534_, v___y_3526_, v___y_3556_);
if (lean_obj_tag(v___x_3563_) == 0)
{
lean_object* v_a_3564_; lean_object* v___x_3565_; 
v_a_3564_ = lean_ctor_get(v___x_3563_, 0);
lean_inc(v_a_3564_);
lean_dec_ref_known(v___x_3563_, 1);
v___x_3565_ = l_Lean_Meta_Grind_resetParentsOf___redArg(v___y_3532_, v___y_3522_);
lean_dec_ref(v___y_3532_);
if (lean_obj_tag(v___x_3565_) == 0)
{
lean_object* v___x_3566_; 
lean_dec_ref_known(v___x_3565_, 1);
lean_inc_ref(v___y_3524_);
v___x_3566_ = l_Lean_Meta_Grind_copyParentsTo(v___y_3533_, v___y_3524_, v___y_3522_, v___y_3530_, v___y_3553_, v___y_3548_, v___y_3527_, v___y_3542_, v___y_3537_, v___y_3534_, v___y_3526_, v___y_3556_);
if (lean_obj_tag(v___x_3566_) == 0)
{
lean_object* v___x_3567_; 
lean_dec_ref_known(v___x_3566_, 1);
v___x_3567_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_3522_);
if (lean_obj_tag(v___x_3567_) == 0)
{
lean_object* v_a_3568_; uint8_t v___x_3569_; 
v_a_3568_ = lean_ctor_get(v___x_3567_, 0);
lean_inc(v_a_3568_);
lean_dec_ref_known(v___x_3567_, 1);
v___x_3569_ = lean_unbox(v_a_3568_);
lean_dec(v_a_3568_);
if (v___x_3569_ == 0)
{
lean_object* v___x_3570_; 
v___x_3570_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_updateMT(v___y_3557_, v___y_3522_, v___y_3530_, v___y_3553_, v___y_3548_, v___y_3527_, v___y_3542_, v___y_3537_, v___y_3534_, v___y_3526_, v___y_3556_);
lean_dec_ref(v___y_3557_);
if (lean_obj_tag(v___x_3570_) == 0)
{
lean_dec_ref_known(v___x_3570_, 1);
v___y_3470_ = v___y_3533_;
v___y_3471_ = v___y_3536_;
v___y_3472_ = v___y_3535_;
v___y_3473_ = v___y_3524_;
v___y_3474_ = v_a_3564_;
v___y_3475_ = v___y_3549_;
v___y_3476_ = v___y_3522_;
v___y_3477_ = v___y_3530_;
v___y_3478_ = v___y_3553_;
v___y_3479_ = v___y_3548_;
v___y_3480_ = v___y_3527_;
v___y_3481_ = v___y_3542_;
v___y_3482_ = v___y_3537_;
v___y_3483_ = v___y_3534_;
v___y_3484_ = v___y_3526_;
v___y_3485_ = v___y_3556_;
goto v___jp_3469_;
}
else
{
lean_dec(v_a_3564_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3524_);
return v___x_3570_;
}
}
else
{
lean_dec_ref(v___y_3557_);
v___y_3470_ = v___y_3533_;
v___y_3471_ = v___y_3536_;
v___y_3472_ = v___y_3535_;
v___y_3473_ = v___y_3524_;
v___y_3474_ = v_a_3564_;
v___y_3475_ = v___y_3549_;
v___y_3476_ = v___y_3522_;
v___y_3477_ = v___y_3530_;
v___y_3478_ = v___y_3553_;
v___y_3479_ = v___y_3548_;
v___y_3480_ = v___y_3527_;
v___y_3481_ = v___y_3542_;
v___y_3482_ = v___y_3537_;
v___y_3483_ = v___y_3534_;
v___y_3484_ = v___y_3526_;
v___y_3485_ = v___y_3556_;
goto v___jp_3469_;
}
}
else
{
lean_object* v_a_3571_; lean_object* v___x_3573_; uint8_t v_isShared_3574_; uint8_t v_isSharedCheck_3578_; 
lean_dec(v_a_3564_);
lean_dec_ref(v___y_3557_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3524_);
v_a_3571_ = lean_ctor_get(v___x_3567_, 0);
v_isSharedCheck_3578_ = !lean_is_exclusive(v___x_3567_);
if (v_isSharedCheck_3578_ == 0)
{
v___x_3573_ = v___x_3567_;
v_isShared_3574_ = v_isSharedCheck_3578_;
goto v_resetjp_3572_;
}
else
{
lean_inc(v_a_3571_);
lean_dec(v___x_3567_);
v___x_3573_ = lean_box(0);
v_isShared_3574_ = v_isSharedCheck_3578_;
goto v_resetjp_3572_;
}
v_resetjp_3572_:
{
lean_object* v___x_3576_; 
if (v_isShared_3574_ == 0)
{
v___x_3576_ = v___x_3573_;
goto v_reusejp_3575_;
}
else
{
lean_object* v_reuseFailAlloc_3577_; 
v_reuseFailAlloc_3577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3577_, 0, v_a_3571_);
v___x_3576_ = v_reuseFailAlloc_3577_;
goto v_reusejp_3575_;
}
v_reusejp_3575_:
{
return v___x_3576_;
}
}
}
}
else
{
lean_dec(v_a_3564_);
lean_dec_ref(v___y_3557_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3524_);
return v___x_3566_;
}
}
else
{
lean_dec(v_a_3564_);
lean_dec_ref(v___y_3557_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3524_);
return v___x_3565_;
}
}
else
{
lean_object* v_a_3579_; lean_object* v___x_3581_; uint8_t v_isShared_3582_; uint8_t v_isSharedCheck_3586_; 
lean_dec_ref(v___y_3557_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec_ref(v___y_3524_);
v_a_3579_ = lean_ctor_get(v___x_3563_, 0);
v_isSharedCheck_3586_ = !lean_is_exclusive(v___x_3563_);
if (v_isSharedCheck_3586_ == 0)
{
v___x_3581_ = v___x_3563_;
v_isShared_3582_ = v_isSharedCheck_3586_;
goto v_resetjp_3580_;
}
else
{
lean_inc(v_a_3579_);
lean_dec(v___x_3563_);
v___x_3581_ = lean_box(0);
v_isShared_3582_ = v_isSharedCheck_3586_;
goto v_resetjp_3580_;
}
v_resetjp_3580_:
{
lean_object* v___x_3584_; 
if (v_isShared_3582_ == 0)
{
v___x_3584_ = v___x_3581_;
goto v_reusejp_3583_;
}
else
{
lean_object* v_reuseFailAlloc_3585_; 
v_reuseFailAlloc_3585_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3585_, 0, v_a_3579_);
v___x_3584_ = v_reuseFailAlloc_3585_;
goto v_reusejp_3583_;
}
v_reusejp_3583_:
{
return v___x_3584_;
}
}
}
}
else
{
lean_dec_ref(v___y_3557_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v___y_3538_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec_ref(v___y_3524_);
lean_dec_ref(v_lhsRoot_3455_);
return v___x_3562_;
}
}
else
{
lean_dec_ref(v___y_3557_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v___y_3538_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec_ref(v___y_3531_);
lean_dec_ref(v___y_3524_);
lean_dec_ref(v_lhsRoot_3455_);
return v___x_3561_;
}
}
else
{
lean_dec_ref(v___y_3557_);
lean_dec_ref(v___y_3549_);
lean_dec_ref(v___y_3545_);
lean_dec_ref(v___y_3538_);
lean_dec_ref(v___y_3536_);
lean_dec(v___y_3535_);
lean_dec_ref(v___y_3533_);
lean_dec_ref(v___y_3532_);
lean_dec_ref(v___y_3531_);
lean_dec_ref(v___y_3524_);
lean_dec_ref(v_lhsRoot_3455_);
return v___x_3560_;
}
}
v___jp_3587_:
{
lean_object* v___x_3611_; lean_object* v___x_3612_; 
v___x_3611_ = lean_st_ref_get(v___y_3588_);
v___x_3612_ = l_Lean_Meta_Grind_Goal_getENode(v___x_3611_, v___y_3605_, v___y_3606_, v___y_3602_, v___y_3592_, v___y_3608_);
lean_dec(v___x_3611_);
if (lean_obj_tag(v___x_3612_) == 0)
{
lean_object* v_a_3613_; lean_object* v_self_3614_; lean_object* v_root_3615_; lean_object* v_congr_3616_; lean_object* v_target_x3f_3617_; lean_object* v_proof_x3f_3618_; uint8_t v_flipped_3619_; lean_object* v_size_3620_; uint8_t v_interpreted_3621_; uint8_t v_ctor_3622_; uint8_t v_hasLambdas_3623_; lean_object* v_idx_3624_; lean_object* v_generation_3625_; lean_object* v_mt_3626_; lean_object* v_sTerms_3627_; uint8_t v_funCC_3628_; lean_object* v_ematchDiagSource_3629_; lean_object* v___x_3630_; 
v_a_3613_ = lean_ctor_get(v___x_3612_, 0);
lean_inc(v_a_3613_);
lean_dec_ref_known(v___x_3612_, 1);
v_self_3614_ = lean_ctor_get(v_a_3613_, 0);
lean_inc_ref(v_self_3614_);
v_root_3615_ = lean_ctor_get(v_a_3613_, 2);
lean_inc_ref(v_root_3615_);
v_congr_3616_ = lean_ctor_get(v_a_3613_, 3);
lean_inc_ref(v_congr_3616_);
v_target_x3f_3617_ = lean_ctor_get(v_a_3613_, 4);
lean_inc(v_target_x3f_3617_);
v_proof_x3f_3618_ = lean_ctor_get(v_a_3613_, 5);
lean_inc(v_proof_x3f_3618_);
v_flipped_3619_ = lean_ctor_get_uint8(v_a_3613_, sizeof(void*)*12);
v_size_3620_ = lean_ctor_get(v_a_3613_, 6);
v_interpreted_3621_ = lean_ctor_get_uint8(v_a_3613_, sizeof(void*)*12 + 1);
v_ctor_3622_ = lean_ctor_get_uint8(v_a_3613_, sizeof(void*)*12 + 2);
v_hasLambdas_3623_ = lean_ctor_get_uint8(v_a_3613_, sizeof(void*)*12 + 3);
v_idx_3624_ = lean_ctor_get(v_a_3613_, 7);
lean_inc(v_idx_3624_);
v_generation_3625_ = lean_ctor_get(v_a_3613_, 8);
lean_inc(v_generation_3625_);
v_mt_3626_ = lean_ctor_get(v_a_3613_, 9);
lean_inc(v_mt_3626_);
v_sTerms_3627_ = lean_ctor_get(v_a_3613_, 10);
lean_inc(v_sTerms_3627_);
v_funCC_3628_ = lean_ctor_get_uint8(v_a_3613_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3629_ = lean_ctor_get(v_a_3613_, 11);
lean_inc(v_ematchDiagSource_3629_);
v___x_3630_ = lean_nat_add(v_size_3620_, v___y_3609_);
lean_dec(v___y_3609_);
if (v_hasLambdas_3623_ == 0)
{
v___y_3522_ = v___y_3588_;
v___y_3523_ = v_interpreted_3621_;
v___y_3524_ = v___y_3590_;
v___y_3525_ = v_mt_3626_;
v___y_3526_ = v___y_3592_;
v___y_3527_ = v___y_3593_;
v___y_3528_ = v_proof_x3f_3618_;
v___y_3529_ = v_congr_3616_;
v___y_3530_ = v___y_3595_;
v___y_3531_ = v___y_3597_;
v___y_3532_ = v___y_3598_;
v___y_3533_ = v___y_3601_;
v___y_3534_ = v___y_3602_;
v___y_3535_ = v___y_3604_;
v___y_3536_ = v___y_3603_;
v___y_3537_ = v___y_3606_;
v___y_3538_ = v_a_3613_;
v___y_3539_ = v_target_x3f_3617_;
v___y_3540_ = v_root_3615_;
v___y_3541_ = v_idx_3624_;
v___y_3542_ = v___y_3589_;
v___y_3543_ = v_flipped_3619_;
v___y_3544_ = v_generation_3625_;
v___y_3545_ = v___y_3594_;
v___y_3546_ = v_ctor_3622_;
v___y_3547_ = v_sTerms_3627_;
v___y_3548_ = v___y_3596_;
v___y_3549_ = v___y_3599_;
v___y_3550_ = v___y_3600_;
v___y_3551_ = v___y_3610_;
v___y_3552_ = v___x_3630_;
v___y_3553_ = v___y_3607_;
v___y_3554_ = v_funCC_3628_;
v___y_3555_ = v_ematchDiagSource_3629_;
v___y_3556_ = v___y_3608_;
v___y_3557_ = v_self_3614_;
v___y_3558_ = v___y_3591_;
goto v___jp_3521_;
}
else
{
v___y_3522_ = v___y_3588_;
v___y_3523_ = v_interpreted_3621_;
v___y_3524_ = v___y_3590_;
v___y_3525_ = v_mt_3626_;
v___y_3526_ = v___y_3592_;
v___y_3527_ = v___y_3593_;
v___y_3528_ = v_proof_x3f_3618_;
v___y_3529_ = v_congr_3616_;
v___y_3530_ = v___y_3595_;
v___y_3531_ = v___y_3597_;
v___y_3532_ = v___y_3598_;
v___y_3533_ = v___y_3601_;
v___y_3534_ = v___y_3602_;
v___y_3535_ = v___y_3604_;
v___y_3536_ = v___y_3603_;
v___y_3537_ = v___y_3606_;
v___y_3538_ = v_a_3613_;
v___y_3539_ = v_target_x3f_3617_;
v___y_3540_ = v_root_3615_;
v___y_3541_ = v_idx_3624_;
v___y_3542_ = v___y_3589_;
v___y_3543_ = v_flipped_3619_;
v___y_3544_ = v_generation_3625_;
v___y_3545_ = v___y_3594_;
v___y_3546_ = v_ctor_3622_;
v___y_3547_ = v_sTerms_3627_;
v___y_3548_ = v___y_3596_;
v___y_3549_ = v___y_3599_;
v___y_3550_ = v___y_3600_;
v___y_3551_ = v___y_3610_;
v___y_3552_ = v___x_3630_;
v___y_3553_ = v___y_3607_;
v___y_3554_ = v_funCC_3628_;
v___y_3555_ = v_ematchDiagSource_3629_;
v___y_3556_ = v___y_3608_;
v___y_3557_ = v_self_3614_;
v___y_3558_ = v_hasLambdas_3623_;
goto v___jp_3521_;
}
}
else
{
lean_object* v_a_3631_; lean_object* v___x_3633_; uint8_t v_isShared_3634_; uint8_t v_isSharedCheck_3638_; 
lean_dec(v___y_3609_);
lean_dec(v___y_3604_);
lean_dec_ref(v___y_3603_);
lean_dec_ref(v___y_3601_);
lean_dec_ref(v___y_3600_);
lean_dec_ref(v___y_3599_);
lean_dec_ref(v___y_3598_);
lean_dec_ref(v___y_3597_);
lean_dec_ref(v___y_3594_);
lean_dec_ref(v___y_3590_);
lean_dec_ref(v_lhsRoot_3455_);
v_a_3631_ = lean_ctor_get(v___x_3612_, 0);
v_isSharedCheck_3638_ = !lean_is_exclusive(v___x_3612_);
if (v_isSharedCheck_3638_ == 0)
{
v___x_3633_ = v___x_3612_;
v_isShared_3634_ = v_isSharedCheck_3638_;
goto v_resetjp_3632_;
}
else
{
lean_inc(v_a_3631_);
lean_dec(v___x_3612_);
v___x_3633_ = lean_box(0);
v_isShared_3634_ = v_isSharedCheck_3638_;
goto v_resetjp_3632_;
}
v_resetjp_3632_:
{
lean_object* v___x_3636_; 
if (v_isShared_3634_ == 0)
{
v___x_3636_ = v___x_3633_;
goto v_reusejp_3635_;
}
else
{
lean_object* v_reuseFailAlloc_3637_; 
v_reuseFailAlloc_3637_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3637_, 0, v_a_3631_);
v___x_3636_ = v_reuseFailAlloc_3637_;
goto v_reusejp_3635_;
}
v_reusejp_3635_:
{
return v___x_3636_;
}
}
}
}
v___jp_3639_:
{
lean_object* v___x_3662_; 
v___x_3662_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_reinsertParents(v___y_3642_, v___y_3652_, v___y_3653_, v___y_3654_, v___y_3655_, v___y_3656_, v___y_3657_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
if (lean_obj_tag(v___x_3662_) == 0)
{
uint8_t v___x_3663_; lean_object* v___x_3664_; lean_object* v___x_3665_; lean_object* v___x_3666_; lean_object* v___x_3667_; 
lean_dec_ref_known(v___x_3662_, 1);
v___x_3663_ = 0;
v___x_3664_ = lean_st_ref_get(v___y_3652_);
v___x_3665_ = l_Lean_Meta_Grind_Goal_getEqc(v___x_3664_, v_lhs_3451_, v___x_3663_);
lean_dec(v___x_3664_);
v___x_3666_ = lean_st_ref_get(v___y_3652_);
lean_inc_ref(v___y_3650_);
v___x_3667_ = l_Lean_Meta_Grind_Goal_getENode(v___x_3666_, v___y_3650_, v___y_3658_, v___y_3659_, v___y_3660_, v___y_3661_);
lean_dec(v___x_3666_);
if (lean_obj_tag(v___x_3667_) == 0)
{
lean_object* v_a_3668_; lean_object* v_self_3669_; lean_object* v_root_3670_; lean_object* v_congr_3671_; lean_object* v_target_x3f_3672_; lean_object* v_proof_x3f_3673_; uint8_t v_flipped_3674_; lean_object* v_size_3675_; uint8_t v_interpreted_3676_; uint8_t v_ctor_3677_; uint8_t v_hasLambdas_3678_; uint8_t v_heqProofs_3679_; lean_object* v_idx_3680_; lean_object* v_generation_3681_; lean_object* v_mt_3682_; lean_object* v_sTerms_3683_; uint8_t v_funCC_3684_; lean_object* v_ematchDiagSource_3685_; lean_object* v_self_3686_; lean_object* v_next_3687_; uint8_t v_heqProofs_3688_; lean_object* v___x_3690_; uint8_t v_isShared_3691_; uint8_t v_isSharedCheck_3696_; 
v_a_3668_ = lean_ctor_get(v___x_3667_, 0);
lean_inc(v_a_3668_);
lean_dec_ref_known(v___x_3667_, 1);
v_self_3669_ = lean_ctor_get(v_a_3668_, 0);
lean_inc_ref(v_self_3669_);
v_root_3670_ = lean_ctor_get(v_a_3668_, 2);
lean_inc_ref(v_root_3670_);
v_congr_3671_ = lean_ctor_get(v_a_3668_, 3);
lean_inc_ref(v_congr_3671_);
v_target_x3f_3672_ = lean_ctor_get(v_a_3668_, 4);
lean_inc(v_target_x3f_3672_);
v_proof_x3f_3673_ = lean_ctor_get(v_a_3668_, 5);
lean_inc(v_proof_x3f_3673_);
v_flipped_3674_ = lean_ctor_get_uint8(v_a_3668_, sizeof(void*)*12);
v_size_3675_ = lean_ctor_get(v_a_3668_, 6);
lean_inc(v_size_3675_);
v_interpreted_3676_ = lean_ctor_get_uint8(v_a_3668_, sizeof(void*)*12 + 1);
v_ctor_3677_ = lean_ctor_get_uint8(v_a_3668_, sizeof(void*)*12 + 2);
v_hasLambdas_3678_ = lean_ctor_get_uint8(v_a_3668_, sizeof(void*)*12 + 3);
v_heqProofs_3679_ = lean_ctor_get_uint8(v_a_3668_, sizeof(void*)*12 + 4);
v_idx_3680_ = lean_ctor_get(v_a_3668_, 7);
lean_inc(v_idx_3680_);
v_generation_3681_ = lean_ctor_get(v_a_3668_, 8);
lean_inc(v_generation_3681_);
v_mt_3682_ = lean_ctor_get(v_a_3668_, 9);
lean_inc(v_mt_3682_);
v_sTerms_3683_ = lean_ctor_get(v_a_3668_, 10);
lean_inc(v_sTerms_3683_);
v_funCC_3684_ = lean_ctor_get_uint8(v_a_3668_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3685_ = lean_ctor_get(v_a_3668_, 11);
lean_inc(v_ematchDiagSource_3685_);
lean_dec(v_a_3668_);
v_self_3686_ = lean_ctor_get(v_rhsRoot_3456_, 0);
v_next_3687_ = lean_ctor_get(v_rhsRoot_3456_, 1);
v_heqProofs_3688_ = lean_ctor_get_uint8(v_rhsRoot_3456_, sizeof(void*)*12 + 4);
v_isSharedCheck_3696_ = !lean_is_exclusive(v_rhsRoot_3456_);
if (v_isSharedCheck_3696_ == 0)
{
lean_object* v_unused_3697_; lean_object* v_unused_3698_; lean_object* v_unused_3699_; lean_object* v_unused_3700_; lean_object* v_unused_3701_; lean_object* v_unused_3702_; lean_object* v_unused_3703_; lean_object* v_unused_3704_; lean_object* v_unused_3705_; lean_object* v_unused_3706_; 
v_unused_3697_ = lean_ctor_get(v_rhsRoot_3456_, 11);
lean_dec(v_unused_3697_);
v_unused_3698_ = lean_ctor_get(v_rhsRoot_3456_, 10);
lean_dec(v_unused_3698_);
v_unused_3699_ = lean_ctor_get(v_rhsRoot_3456_, 9);
lean_dec(v_unused_3699_);
v_unused_3700_ = lean_ctor_get(v_rhsRoot_3456_, 8);
lean_dec(v_unused_3700_);
v_unused_3701_ = lean_ctor_get(v_rhsRoot_3456_, 7);
lean_dec(v_unused_3701_);
v_unused_3702_ = lean_ctor_get(v_rhsRoot_3456_, 6);
lean_dec(v_unused_3702_);
v_unused_3703_ = lean_ctor_get(v_rhsRoot_3456_, 5);
lean_dec(v_unused_3703_);
v_unused_3704_ = lean_ctor_get(v_rhsRoot_3456_, 4);
lean_dec(v_unused_3704_);
v_unused_3705_ = lean_ctor_get(v_rhsRoot_3456_, 3);
lean_dec(v_unused_3705_);
v_unused_3706_ = lean_ctor_get(v_rhsRoot_3456_, 2);
lean_dec(v_unused_3706_);
v___x_3690_ = v_rhsRoot_3456_;
v_isShared_3691_ = v_isSharedCheck_3696_;
goto v_resetjp_3689_;
}
else
{
lean_inc(v_next_3687_);
lean_inc(v_self_3686_);
lean_dec(v_rhsRoot_3456_);
v___x_3690_ = lean_box(0);
v_isShared_3691_ = v_isSharedCheck_3696_;
goto v_resetjp_3689_;
}
v_resetjp_3689_:
{
lean_object* v___x_3693_; 
if (v_isShared_3691_ == 0)
{
lean_ctor_set(v___x_3690_, 11, v_ematchDiagSource_3685_);
lean_ctor_set(v___x_3690_, 10, v_sTerms_3683_);
lean_ctor_set(v___x_3690_, 9, v_mt_3682_);
lean_ctor_set(v___x_3690_, 8, v_generation_3681_);
lean_ctor_set(v___x_3690_, 7, v_idx_3680_);
lean_ctor_set(v___x_3690_, 6, v_size_3675_);
lean_ctor_set(v___x_3690_, 5, v_proof_x3f_3673_);
lean_ctor_set(v___x_3690_, 4, v_target_x3f_3672_);
lean_ctor_set(v___x_3690_, 3, v_congr_3671_);
lean_ctor_set(v___x_3690_, 2, v_root_3670_);
lean_ctor_set(v___x_3690_, 0, v_self_3669_);
v___x_3693_ = v___x_3690_;
goto v_reusejp_3692_;
}
else
{
lean_object* v_reuseFailAlloc_3695_; 
v_reuseFailAlloc_3695_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3695_, 0, v_self_3669_);
lean_ctor_set(v_reuseFailAlloc_3695_, 1, v_next_3687_);
lean_ctor_set(v_reuseFailAlloc_3695_, 2, v_root_3670_);
lean_ctor_set(v_reuseFailAlloc_3695_, 3, v_congr_3671_);
lean_ctor_set(v_reuseFailAlloc_3695_, 4, v_target_x3f_3672_);
lean_ctor_set(v_reuseFailAlloc_3695_, 5, v_proof_x3f_3673_);
lean_ctor_set(v_reuseFailAlloc_3695_, 6, v_size_3675_);
lean_ctor_set(v_reuseFailAlloc_3695_, 7, v_idx_3680_);
lean_ctor_set(v_reuseFailAlloc_3695_, 8, v_generation_3681_);
lean_ctor_set(v_reuseFailAlloc_3695_, 9, v_mt_3682_);
lean_ctor_set(v_reuseFailAlloc_3695_, 10, v_sTerms_3683_);
lean_ctor_set(v_reuseFailAlloc_3695_, 11, v_ematchDiagSource_3685_);
v___x_3693_ = v_reuseFailAlloc_3695_;
goto v_reusejp_3692_;
}
v_reusejp_3692_:
{
lean_object* v___x_3694_; 
lean_ctor_set_uint8(v___x_3693_, sizeof(void*)*12, v_flipped_3674_);
lean_ctor_set_uint8(v___x_3693_, sizeof(void*)*12 + 1, v_interpreted_3676_);
lean_ctor_set_uint8(v___x_3693_, sizeof(void*)*12 + 2, v_ctor_3677_);
lean_ctor_set_uint8(v___x_3693_, sizeof(void*)*12 + 3, v_hasLambdas_3678_);
lean_ctor_set_uint8(v___x_3693_, sizeof(void*)*12 + 4, v_heqProofs_3679_);
lean_ctor_set_uint8(v___x_3693_, sizeof(void*)*12 + 5, v_funCC_3684_);
v___x_3694_ = l_Lean_Meta_Grind_setENode___redArg(v___y_3646_, v___x_3693_, v___y_3652_);
if (lean_obj_tag(v___x_3694_) == 0)
{
lean_dec_ref_known(v___x_3694_, 1);
if (v_isHEq_3450_ == 0)
{
if (v_heqProofs_3688_ == 0)
{
v___y_3588_ = v___y_3652_;
v___y_3589_ = v___y_3657_;
v___y_3590_ = v___y_3644_;
v___y_3591_ = v___y_3645_;
v___y_3592_ = v___y_3660_;
v___y_3593_ = v___y_3656_;
v___y_3594_ = v___y_3647_;
v___y_3595_ = v___y_3653_;
v___y_3596_ = v___y_3655_;
v___y_3597_ = v___y_3648_;
v___y_3598_ = v___y_3650_;
v___y_3599_ = v___y_3651_;
v___y_3600_ = v___y_3641_;
v___y_3601_ = v___y_3642_;
v___y_3602_ = v___y_3659_;
v___y_3603_ = v___y_3643_;
v___y_3604_ = v___x_3665_;
v___y_3605_ = v_self_3686_;
v___y_3606_ = v___y_3658_;
v___y_3607_ = v___y_3654_;
v___y_3608_ = v___y_3661_;
v___y_3609_ = v___y_3649_;
v___y_3610_ = v___y_3640_;
goto v___jp_3587_;
}
else
{
v___y_3588_ = v___y_3652_;
v___y_3589_ = v___y_3657_;
v___y_3590_ = v___y_3644_;
v___y_3591_ = v___y_3645_;
v___y_3592_ = v___y_3660_;
v___y_3593_ = v___y_3656_;
v___y_3594_ = v___y_3647_;
v___y_3595_ = v___y_3653_;
v___y_3596_ = v___y_3655_;
v___y_3597_ = v___y_3648_;
v___y_3598_ = v___y_3650_;
v___y_3599_ = v___y_3651_;
v___y_3600_ = v___y_3641_;
v___y_3601_ = v___y_3642_;
v___y_3602_ = v___y_3659_;
v___y_3603_ = v___y_3643_;
v___y_3604_ = v___x_3665_;
v___y_3605_ = v_self_3686_;
v___y_3606_ = v___y_3658_;
v___y_3607_ = v___y_3654_;
v___y_3608_ = v___y_3661_;
v___y_3609_ = v___y_3649_;
v___y_3610_ = v_heqProofs_3688_;
goto v___jp_3587_;
}
}
else
{
v___y_3588_ = v___y_3652_;
v___y_3589_ = v___y_3657_;
v___y_3590_ = v___y_3644_;
v___y_3591_ = v___y_3645_;
v___y_3592_ = v___y_3660_;
v___y_3593_ = v___y_3656_;
v___y_3594_ = v___y_3647_;
v___y_3595_ = v___y_3653_;
v___y_3596_ = v___y_3655_;
v___y_3597_ = v___y_3648_;
v___y_3598_ = v___y_3650_;
v___y_3599_ = v___y_3651_;
v___y_3600_ = v___y_3641_;
v___y_3601_ = v___y_3642_;
v___y_3602_ = v___y_3659_;
v___y_3603_ = v___y_3643_;
v___y_3604_ = v___x_3665_;
v___y_3605_ = v_self_3686_;
v___y_3606_ = v___y_3658_;
v___y_3607_ = v___y_3654_;
v___y_3608_ = v___y_3661_;
v___y_3609_ = v___y_3649_;
v___y_3610_ = v_isHEq_3450_;
goto v___jp_3587_;
}
}
else
{
lean_dec_ref(v_self_3686_);
lean_dec(v___x_3665_);
lean_dec_ref(v___y_3651_);
lean_dec_ref(v___y_3650_);
lean_dec(v___y_3649_);
lean_dec_ref(v___y_3648_);
lean_dec_ref(v___y_3647_);
lean_dec_ref(v___y_3644_);
lean_dec_ref(v___y_3643_);
lean_dec_ref(v___y_3642_);
lean_dec_ref(v___y_3641_);
lean_dec_ref(v_lhsRoot_3455_);
return v___x_3694_;
}
}
}
}
else
{
lean_object* v_a_3707_; lean_object* v___x_3709_; uint8_t v_isShared_3710_; uint8_t v_isSharedCheck_3714_; 
lean_dec(v___x_3665_);
lean_dec_ref(v___y_3651_);
lean_dec_ref(v___y_3650_);
lean_dec(v___y_3649_);
lean_dec_ref(v___y_3648_);
lean_dec_ref(v___y_3647_);
lean_dec_ref(v___y_3646_);
lean_dec_ref(v___y_3644_);
lean_dec_ref(v___y_3643_);
lean_dec_ref(v___y_3642_);
lean_dec_ref(v___y_3641_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
v_a_3707_ = lean_ctor_get(v___x_3667_, 0);
v_isSharedCheck_3714_ = !lean_is_exclusive(v___x_3667_);
if (v_isSharedCheck_3714_ == 0)
{
v___x_3709_ = v___x_3667_;
v_isShared_3710_ = v_isSharedCheck_3714_;
goto v_resetjp_3708_;
}
else
{
lean_inc(v_a_3707_);
lean_dec(v___x_3667_);
v___x_3709_ = lean_box(0);
v_isShared_3710_ = v_isSharedCheck_3714_;
goto v_resetjp_3708_;
}
v_resetjp_3708_:
{
lean_object* v___x_3712_; 
if (v_isShared_3710_ == 0)
{
v___x_3712_ = v___x_3709_;
goto v_reusejp_3711_;
}
else
{
lean_object* v_reuseFailAlloc_3713_; 
v_reuseFailAlloc_3713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3713_, 0, v_a_3707_);
v___x_3712_ = v_reuseFailAlloc_3713_;
goto v_reusejp_3711_;
}
v_reusejp_3711_:
{
return v___x_3712_;
}
}
}
}
else
{
lean_dec_ref(v___y_3651_);
lean_dec_ref(v___y_3650_);
lean_dec(v___y_3649_);
lean_dec_ref(v___y_3648_);
lean_dec_ref(v___y_3647_);
lean_dec_ref(v___y_3646_);
lean_dec_ref(v___y_3644_);
lean_dec_ref(v___y_3643_);
lean_dec_ref(v___y_3642_);
lean_dec_ref(v___y_3641_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_lhs_3451_);
return v___x_3662_;
}
}
v___jp_3720_:
{
lean_object* v_self_3736_; lean_object* v_next_3737_; lean_object* v_size_3738_; uint8_t v_hasLambdas_3739_; uint8_t v_heqProofs_3740_; lean_object* v___x_3741_; 
v_self_3736_ = lean_ctor_get(v_lhsRoot_3455_, 0);
v_next_3737_ = lean_ctor_get(v_lhsRoot_3455_, 1);
v_size_3738_ = lean_ctor_get(v_lhsRoot_3455_, 6);
v_hasLambdas_3739_ = lean_ctor_get_uint8(v_lhsRoot_3455_, sizeof(void*)*12 + 3);
v_heqProofs_3740_ = lean_ctor_get_uint8(v_lhsRoot_3455_, sizeof(void*)*12 + 4);
v___x_3741_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents(v_self_3736_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_);
if (lean_obj_tag(v___x_3741_) == 0)
{
lean_object* v_a_3742_; lean_object* v_root_3743_; lean_object* v___x_3744_; 
v_a_3742_ = lean_ctor_get(v___x_3741_, 0);
lean_inc(v_a_3742_);
lean_dec_ref_known(v___x_3741_, 1);
v_root_3743_ = lean_ctor_get(v_rhsNode_3454_, 2);
lean_inc_ref_n(v_root_3743_, 2);
lean_dec_ref(v_rhsNode_3454_);
lean_inc_ref(v_lhs_3451_);
v___x_3744_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots(v_lhs_3451_, v_root_3743_, v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_);
if (lean_obj_tag(v___x_3744_) == 0)
{
lean_object* v_toCold_3745_; lean_object* v_options_3746_; uint8_t v_hasTrace_3747_; 
lean_dec_ref_known(v___x_3744_, 1);
v_toCold_3745_ = lean_ctor_get(v___y_3734_, 0);
v_options_3746_ = lean_ctor_get(v_toCold_3745_, 2);
v_hasTrace_3747_ = lean_ctor_get_uint8(v_options_3746_, sizeof(void*)*1);
if (v_hasTrace_3747_ == 0)
{
lean_inc_ref(v_self_3736_);
lean_inc(v_size_3738_);
lean_inc_ref(v_next_3737_);
v___y_3640_ = v_heqProofs_3740_;
v___y_3641_ = v_next_3737_;
v___y_3642_ = v_a_3742_;
v___y_3643_ = v___y_3721_;
v___y_3644_ = v_root_3743_;
v___y_3645_ = v_hasLambdas_3739_;
v___y_3646_ = v___y_3722_;
v___y_3647_ = v___y_3723_;
v___y_3648_ = v_fns_u2082_3725_;
v___y_3649_ = v_size_3738_;
v___y_3650_ = v_self_3736_;
v___y_3651_ = v___y_3724_;
v___y_3652_ = v___y_3726_;
v___y_3653_ = v___y_3727_;
v___y_3654_ = v___y_3728_;
v___y_3655_ = v___y_3729_;
v___y_3656_ = v___y_3730_;
v___y_3657_ = v___y_3731_;
v___y_3658_ = v___y_3732_;
v___y_3659_ = v___y_3733_;
v___y_3660_ = v___y_3734_;
v___y_3661_ = v___y_3735_;
goto v___jp_3639_;
}
else
{
lean_object* v_inheritedTraceOptions_3748_; lean_object* v___x_3749_; uint8_t v___x_3750_; 
v_inheritedTraceOptions_3748_ = lean_ctor_get(v_toCold_3745_, 11);
v___x_3749_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_3750_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3748_, v_options_3746_, v___x_3749_);
if (v___x_3750_ == 0)
{
lean_inc_ref(v_self_3736_);
lean_inc(v_size_3738_);
lean_inc_ref(v_next_3737_);
v___y_3640_ = v_heqProofs_3740_;
v___y_3641_ = v_next_3737_;
v___y_3642_ = v_a_3742_;
v___y_3643_ = v___y_3721_;
v___y_3644_ = v_root_3743_;
v___y_3645_ = v_hasLambdas_3739_;
v___y_3646_ = v___y_3722_;
v___y_3647_ = v___y_3723_;
v___y_3648_ = v_fns_u2082_3725_;
v___y_3649_ = v_size_3738_;
v___y_3650_ = v_self_3736_;
v___y_3651_ = v___y_3724_;
v___y_3652_ = v___y_3726_;
v___y_3653_ = v___y_3727_;
v___y_3654_ = v___y_3728_;
v___y_3655_ = v___y_3729_;
v___y_3656_ = v___y_3730_;
v___y_3657_ = v___y_3731_;
v___y_3658_ = v___y_3732_;
v___y_3659_ = v___y_3733_;
v___y_3660_ = v___y_3734_;
v___y_3661_ = v___y_3735_;
goto v___jp_3639_;
}
else
{
lean_object* v___x_3751_; 
v___x_3751_ = l_Lean_Meta_Grind_updateLastTag(v___y_3726_, v___y_3727_, v___y_3728_, v___y_3729_, v___y_3730_, v___y_3731_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_);
if (lean_obj_tag(v___x_3751_) == 0)
{
lean_object* v___x_3752_; 
lean_dec_ref_known(v___x_3751_, 1);
lean_inc_ref(v_lhs_3451_);
v___x_3752_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_3451_, v___y_3726_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_);
if (lean_obj_tag(v___x_3752_) == 0)
{
lean_object* v_a_3753_; lean_object* v___x_3754_; 
v_a_3753_ = lean_ctor_get(v___x_3752_, 0);
lean_inc(v_a_3753_);
lean_dec_ref_known(v___x_3752_, 1);
lean_inc_ref(v_root_3743_);
v___x_3754_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_root_3743_, v___y_3726_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_);
if (lean_obj_tag(v___x_3754_) == 0)
{
lean_object* v_a_3755_; lean_object* v___x_3756_; lean_object* v___x_3757_; 
v_a_3755_ = lean_ctor_get(v___x_3754_, 0);
lean_inc(v_a_3755_);
lean_dec_ref_known(v___x_3754_, 1);
v___x_3756_ = lean_st_ref_get(v___y_3726_);
lean_inc_ref(v_lhs_3451_);
v___x_3757_ = l_Lean_Meta_Grind_Goal_getRoot(v___x_3756_, v_lhs_3451_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_);
lean_dec(v___x_3756_);
if (lean_obj_tag(v___x_3757_) == 0)
{
lean_object* v_a_3758_; lean_object* v___x_3759_; 
v_a_3758_ = lean_ctor_get(v___x_3757_, 0);
lean_inc(v_a_3758_);
lean_dec_ref_known(v___x_3757_, 1);
v___x_3759_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_a_3758_, v___y_3726_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_);
if (lean_obj_tag(v___x_3759_) == 0)
{
lean_object* v_a_3760_; lean_object* v___x_3761_; lean_object* v___x_3762_; lean_object* v___x_3763_; lean_object* v___x_3764_; lean_object* v___x_3765_; lean_object* v___x_3766_; lean_object* v___x_3767_; 
v_a_3760_ = lean_ctor_get(v___x_3759_, 0);
lean_inc(v_a_3760_);
lean_dec_ref_known(v___x_3759_, 1);
v___x_3761_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__3);
v___x_3762_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3762_, 0, v_a_3753_);
lean_ctor_set(v___x_3762_, 1, v___x_3761_);
v___x_3763_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3763_, 0, v___x_3762_);
lean_ctor_set(v___x_3763_, 1, v_a_3755_);
v___x_3764_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__5);
v___x_3765_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3765_, 0, v___x_3763_);
lean_ctor_set(v___x_3765_, 1, v___x_3764_);
v___x_3766_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_3766_, 0, v___x_3765_);
lean_ctor_set(v___x_3766_, 1, v_a_3760_);
v___x_3767_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v_cls_3719_, v___x_3766_, v___y_3732_, v___y_3733_, v___y_3734_, v___y_3735_);
if (lean_obj_tag(v___x_3767_) == 0)
{
lean_dec_ref_known(v___x_3767_, 1);
lean_inc_ref(v_self_3736_);
lean_inc(v_size_3738_);
lean_inc_ref(v_next_3737_);
v___y_3640_ = v_heqProofs_3740_;
v___y_3641_ = v_next_3737_;
v___y_3642_ = v_a_3742_;
v___y_3643_ = v___y_3721_;
v___y_3644_ = v_root_3743_;
v___y_3645_ = v_hasLambdas_3739_;
v___y_3646_ = v___y_3722_;
v___y_3647_ = v___y_3723_;
v___y_3648_ = v_fns_u2082_3725_;
v___y_3649_ = v_size_3738_;
v___y_3650_ = v_self_3736_;
v___y_3651_ = v___y_3724_;
v___y_3652_ = v___y_3726_;
v___y_3653_ = v___y_3727_;
v___y_3654_ = v___y_3728_;
v___y_3655_ = v___y_3729_;
v___y_3656_ = v___y_3730_;
v___y_3657_ = v___y_3731_;
v___y_3658_ = v___y_3732_;
v___y_3659_ = v___y_3733_;
v___y_3660_ = v___y_3734_;
v___y_3661_ = v___y_3735_;
goto v___jp_3639_;
}
else
{
lean_dec_ref(v_root_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_fns_u2082_3725_);
lean_dec_ref(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_lhs_3451_);
return v___x_3767_;
}
}
else
{
lean_object* v_a_3768_; lean_object* v___x_3770_; uint8_t v_isShared_3771_; uint8_t v_isSharedCheck_3775_; 
lean_dec(v_a_3755_);
lean_dec(v_a_3753_);
lean_dec_ref(v_root_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_fns_u2082_3725_);
lean_dec_ref(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_lhs_3451_);
v_a_3768_ = lean_ctor_get(v___x_3759_, 0);
v_isSharedCheck_3775_ = !lean_is_exclusive(v___x_3759_);
if (v_isSharedCheck_3775_ == 0)
{
v___x_3770_ = v___x_3759_;
v_isShared_3771_ = v_isSharedCheck_3775_;
goto v_resetjp_3769_;
}
else
{
lean_inc(v_a_3768_);
lean_dec(v___x_3759_);
v___x_3770_ = lean_box(0);
v_isShared_3771_ = v_isSharedCheck_3775_;
goto v_resetjp_3769_;
}
v_resetjp_3769_:
{
lean_object* v___x_3773_; 
if (v_isShared_3771_ == 0)
{
v___x_3773_ = v___x_3770_;
goto v_reusejp_3772_;
}
else
{
lean_object* v_reuseFailAlloc_3774_; 
v_reuseFailAlloc_3774_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3774_, 0, v_a_3768_);
v___x_3773_ = v_reuseFailAlloc_3774_;
goto v_reusejp_3772_;
}
v_reusejp_3772_:
{
return v___x_3773_;
}
}
}
}
else
{
lean_object* v_a_3776_; lean_object* v___x_3778_; uint8_t v_isShared_3779_; uint8_t v_isSharedCheck_3783_; 
lean_dec(v_a_3755_);
lean_dec(v_a_3753_);
lean_dec_ref(v_root_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_fns_u2082_3725_);
lean_dec_ref(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_lhs_3451_);
v_a_3776_ = lean_ctor_get(v___x_3757_, 0);
v_isSharedCheck_3783_ = !lean_is_exclusive(v___x_3757_);
if (v_isSharedCheck_3783_ == 0)
{
v___x_3778_ = v___x_3757_;
v_isShared_3779_ = v_isSharedCheck_3783_;
goto v_resetjp_3777_;
}
else
{
lean_inc(v_a_3776_);
lean_dec(v___x_3757_);
v___x_3778_ = lean_box(0);
v_isShared_3779_ = v_isSharedCheck_3783_;
goto v_resetjp_3777_;
}
v_resetjp_3777_:
{
lean_object* v___x_3781_; 
if (v_isShared_3779_ == 0)
{
v___x_3781_ = v___x_3778_;
goto v_reusejp_3780_;
}
else
{
lean_object* v_reuseFailAlloc_3782_; 
v_reuseFailAlloc_3782_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3782_, 0, v_a_3776_);
v___x_3781_ = v_reuseFailAlloc_3782_;
goto v_reusejp_3780_;
}
v_reusejp_3780_:
{
return v___x_3781_;
}
}
}
}
else
{
lean_object* v_a_3784_; lean_object* v___x_3786_; uint8_t v_isShared_3787_; uint8_t v_isSharedCheck_3791_; 
lean_dec(v_a_3753_);
lean_dec_ref(v_root_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_fns_u2082_3725_);
lean_dec_ref(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_lhs_3451_);
v_a_3784_ = lean_ctor_get(v___x_3754_, 0);
v_isSharedCheck_3791_ = !lean_is_exclusive(v___x_3754_);
if (v_isSharedCheck_3791_ == 0)
{
v___x_3786_ = v___x_3754_;
v_isShared_3787_ = v_isSharedCheck_3791_;
goto v_resetjp_3785_;
}
else
{
lean_inc(v_a_3784_);
lean_dec(v___x_3754_);
v___x_3786_ = lean_box(0);
v_isShared_3787_ = v_isSharedCheck_3791_;
goto v_resetjp_3785_;
}
v_resetjp_3785_:
{
lean_object* v___x_3789_; 
if (v_isShared_3787_ == 0)
{
v___x_3789_ = v___x_3786_;
goto v_reusejp_3788_;
}
else
{
lean_object* v_reuseFailAlloc_3790_; 
v_reuseFailAlloc_3790_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3790_, 0, v_a_3784_);
v___x_3789_ = v_reuseFailAlloc_3790_;
goto v_reusejp_3788_;
}
v_reusejp_3788_:
{
return v___x_3789_;
}
}
}
}
else
{
lean_object* v_a_3792_; lean_object* v___x_3794_; uint8_t v_isShared_3795_; uint8_t v_isSharedCheck_3799_; 
lean_dec_ref(v_root_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_fns_u2082_3725_);
lean_dec_ref(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_lhs_3451_);
v_a_3792_ = lean_ctor_get(v___x_3752_, 0);
v_isSharedCheck_3799_ = !lean_is_exclusive(v___x_3752_);
if (v_isSharedCheck_3799_ == 0)
{
v___x_3794_ = v___x_3752_;
v_isShared_3795_ = v_isSharedCheck_3799_;
goto v_resetjp_3793_;
}
else
{
lean_inc(v_a_3792_);
lean_dec(v___x_3752_);
v___x_3794_ = lean_box(0);
v_isShared_3795_ = v_isSharedCheck_3799_;
goto v_resetjp_3793_;
}
v_resetjp_3793_:
{
lean_object* v___x_3797_; 
if (v_isShared_3795_ == 0)
{
v___x_3797_ = v___x_3794_;
goto v_reusejp_3796_;
}
else
{
lean_object* v_reuseFailAlloc_3798_; 
v_reuseFailAlloc_3798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3798_, 0, v_a_3792_);
v___x_3797_ = v_reuseFailAlloc_3798_;
goto v_reusejp_3796_;
}
v_reusejp_3796_:
{
return v___x_3797_;
}
}
}
}
else
{
lean_dec_ref(v_root_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_fns_u2082_3725_);
lean_dec_ref(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_lhs_3451_);
return v___x_3751_;
}
}
}
}
else
{
lean_dec_ref(v_root_3743_);
lean_dec(v_a_3742_);
lean_dec_ref(v_fns_u2082_3725_);
lean_dec_ref(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_lhs_3451_);
return v___x_3744_;
}
}
else
{
lean_object* v_a_3800_; lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3807_; 
lean_dec_ref(v_fns_u2082_3725_);
lean_dec_ref(v___y_3724_);
lean_dec_ref(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec_ref(v___y_3721_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhs_3451_);
v_a_3800_ = lean_ctor_get(v___x_3741_, 0);
v_isSharedCheck_3807_ = !lean_is_exclusive(v___x_3741_);
if (v_isSharedCheck_3807_ == 0)
{
v___x_3802_ = v___x_3741_;
v_isShared_3803_ = v_isSharedCheck_3807_;
goto v_resetjp_3801_;
}
else
{
lean_inc(v_a_3800_);
lean_dec(v___x_3741_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3807_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
lean_object* v___x_3805_; 
if (v_isShared_3803_ == 0)
{
v___x_3805_ = v___x_3802_;
goto v_reusejp_3804_;
}
else
{
lean_object* v_reuseFailAlloc_3806_; 
v_reuseFailAlloc_3806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3806_, 0, v_a_3800_);
v___x_3805_ = v_reuseFailAlloc_3806_;
goto v_reusejp_3804_;
}
v_reusejp_3804_:
{
return v___x_3805_;
}
}
}
}
v___jp_3808_:
{
lean_object* v___x_3823_; lean_object* v___x_3824_; uint8_t v___x_3825_; 
v___x_3823_ = lean_array_get_size(v___y_3811_);
v___x_3824_ = lean_unsigned_to_nat(0u);
v___x_3825_ = lean_nat_dec_eq(v___x_3823_, v___x_3824_);
if (v___x_3825_ == 0)
{
lean_object* v_self_3826_; lean_object* v___x_3827_; 
v_self_3826_ = lean_ctor_get(v_lhsRoot_3455_, 0);
lean_inc_ref(v_self_3826_);
v___x_3827_ = l_Lean_Meta_Grind_getFnRoots(v_self_3826_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_, v___y_3821_, v___y_3822_);
if (lean_obj_tag(v___x_3827_) == 0)
{
lean_object* v_a_3828_; 
v_a_3828_ = lean_ctor_get(v___x_3827_, 0);
lean_inc(v_a_3828_);
lean_dec_ref_known(v___x_3827_, 1);
v___y_3721_ = v___y_3809_;
v___y_3722_ = v___y_3810_;
v___y_3723_ = v_fns_u2081_3812_;
v___y_3724_ = v___y_3811_;
v_fns_u2082_3725_ = v_a_3828_;
v___y_3726_ = v___y_3813_;
v___y_3727_ = v___y_3814_;
v___y_3728_ = v___y_3815_;
v___y_3729_ = v___y_3816_;
v___y_3730_ = v___y_3817_;
v___y_3731_ = v___y_3818_;
v___y_3732_ = v___y_3819_;
v___y_3733_ = v___y_3820_;
v___y_3734_ = v___y_3821_;
v___y_3735_ = v___y_3822_;
goto v___jp_3720_;
}
else
{
lean_object* v_a_3829_; lean_object* v___x_3831_; uint8_t v_isShared_3832_; uint8_t v_isSharedCheck_3836_; 
lean_dec_ref(v_fns_u2081_3812_);
lean_dec_ref(v___y_3811_);
lean_dec_ref(v___y_3810_);
lean_dec_ref(v___y_3809_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhs_3451_);
v_a_3829_ = lean_ctor_get(v___x_3827_, 0);
v_isSharedCheck_3836_ = !lean_is_exclusive(v___x_3827_);
if (v_isSharedCheck_3836_ == 0)
{
v___x_3831_ = v___x_3827_;
v_isShared_3832_ = v_isSharedCheck_3836_;
goto v_resetjp_3830_;
}
else
{
lean_inc(v_a_3829_);
lean_dec(v___x_3827_);
v___x_3831_ = lean_box(0);
v_isShared_3832_ = v_isSharedCheck_3836_;
goto v_resetjp_3830_;
}
v_resetjp_3830_:
{
lean_object* v___x_3834_; 
if (v_isShared_3832_ == 0)
{
v___x_3834_ = v___x_3831_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3835_; 
v_reuseFailAlloc_3835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3835_, 0, v_a_3829_);
v___x_3834_ = v_reuseFailAlloc_3835_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
return v___x_3834_;
}
}
}
}
else
{
lean_object* v___x_3837_; 
v___x_3837_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
v___y_3721_ = v___y_3809_;
v___y_3722_ = v___y_3810_;
v___y_3723_ = v_fns_u2081_3812_;
v___y_3724_ = v___y_3811_;
v_fns_u2082_3725_ = v___x_3837_;
v___y_3726_ = v___y_3813_;
v___y_3727_ = v___y_3814_;
v___y_3728_ = v___y_3815_;
v___y_3729_ = v___y_3816_;
v___y_3730_ = v___y_3817_;
v___y_3731_ = v___y_3818_;
v___y_3732_ = v___y_3819_;
v___y_3733_ = v___y_3820_;
v___y_3734_ = v___y_3821_;
v___y_3735_ = v___y_3822_;
goto v___jp_3720_;
}
}
v___jp_3838_:
{
lean_object* v___x_3849_; 
lean_inc_ref(v_lhs_3451_);
v___x_3849_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_invertTrans___redArg(v_lhs_3451_, v___y_3839_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
if (lean_obj_tag(v___x_3849_) == 0)
{
lean_object* v___x_3851_; uint8_t v_isShared_3852_; uint8_t v_isSharedCheck_3917_; 
v_isSharedCheck_3917_ = !lean_is_exclusive(v___x_3849_);
if (v_isSharedCheck_3917_ == 0)
{
lean_object* v_unused_3918_; 
v_unused_3918_ = lean_ctor_get(v___x_3849_, 0);
lean_dec(v_unused_3918_);
v___x_3851_ = v___x_3849_;
v_isShared_3852_ = v_isSharedCheck_3917_;
goto v_resetjp_3850_;
}
else
{
lean_dec(v___x_3849_);
v___x_3851_ = lean_box(0);
v_isShared_3852_ = v_isSharedCheck_3917_;
goto v_resetjp_3850_;
}
v_resetjp_3850_:
{
lean_object* v_self_3853_; lean_object* v_next_3854_; lean_object* v_root_3855_; lean_object* v_congr_3856_; lean_object* v_size_3857_; uint8_t v_interpreted_3858_; uint8_t v_ctor_3859_; uint8_t v_hasLambdas_3860_; uint8_t v_heqProofs_3861_; lean_object* v_idx_3862_; lean_object* v_generation_3863_; lean_object* v_mt_3864_; lean_object* v_sTerms_3865_; uint8_t v_funCC_3866_; lean_object* v_ematchDiagSource_3867_; lean_object* v___x_3869_; uint8_t v_isShared_3870_; uint8_t v_isSharedCheck_3914_; 
v_self_3853_ = lean_ctor_get(v_lhsNode_3453_, 0);
v_next_3854_ = lean_ctor_get(v_lhsNode_3453_, 1);
v_root_3855_ = lean_ctor_get(v_lhsNode_3453_, 2);
v_congr_3856_ = lean_ctor_get(v_lhsNode_3453_, 3);
v_size_3857_ = lean_ctor_get(v_lhsNode_3453_, 6);
v_interpreted_3858_ = lean_ctor_get_uint8(v_lhsNode_3453_, sizeof(void*)*12 + 1);
v_ctor_3859_ = lean_ctor_get_uint8(v_lhsNode_3453_, sizeof(void*)*12 + 2);
v_hasLambdas_3860_ = lean_ctor_get_uint8(v_lhsNode_3453_, sizeof(void*)*12 + 3);
v_heqProofs_3861_ = lean_ctor_get_uint8(v_lhsNode_3453_, sizeof(void*)*12 + 4);
v_idx_3862_ = lean_ctor_get(v_lhsNode_3453_, 7);
v_generation_3863_ = lean_ctor_get(v_lhsNode_3453_, 8);
v_mt_3864_ = lean_ctor_get(v_lhsNode_3453_, 9);
v_sTerms_3865_ = lean_ctor_get(v_lhsNode_3453_, 10);
v_funCC_3866_ = lean_ctor_get_uint8(v_lhsNode_3453_, sizeof(void*)*12 + 5);
v_ematchDiagSource_3867_ = lean_ctor_get(v_lhsNode_3453_, 11);
v_isSharedCheck_3914_ = !lean_is_exclusive(v_lhsNode_3453_);
if (v_isSharedCheck_3914_ == 0)
{
lean_object* v_unused_3915_; lean_object* v_unused_3916_; 
v_unused_3915_ = lean_ctor_get(v_lhsNode_3453_, 5);
lean_dec(v_unused_3915_);
v_unused_3916_ = lean_ctor_get(v_lhsNode_3453_, 4);
lean_dec(v_unused_3916_);
v___x_3869_ = v_lhsNode_3453_;
v_isShared_3870_ = v_isSharedCheck_3914_;
goto v_resetjp_3868_;
}
else
{
lean_inc(v_ematchDiagSource_3867_);
lean_inc(v_sTerms_3865_);
lean_inc(v_mt_3864_);
lean_inc(v_generation_3863_);
lean_inc(v_idx_3862_);
lean_inc(v_size_3857_);
lean_inc(v_congr_3856_);
lean_inc(v_root_3855_);
lean_inc(v_next_3854_);
lean_inc(v_self_3853_);
lean_dec(v_lhsNode_3453_);
v___x_3869_ = lean_box(0);
v_isShared_3870_ = v_isSharedCheck_3914_;
goto v_resetjp_3868_;
}
v_resetjp_3868_:
{
lean_object* v___x_3872_; 
if (v_isShared_3852_ == 0)
{
lean_ctor_set_tag(v___x_3851_, 1);
lean_ctor_set(v___x_3851_, 0, v_rhs_3452_);
v___x_3872_ = v___x_3851_;
goto v_reusejp_3871_;
}
else
{
lean_object* v_reuseFailAlloc_3913_; 
v_reuseFailAlloc_3913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3913_, 0, v_rhs_3452_);
v___x_3872_ = v_reuseFailAlloc_3913_;
goto v_reusejp_3871_;
}
v_reusejp_3871_:
{
lean_object* v___x_3873_; lean_object* v___x_3875_; 
v___x_3873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3873_, 0, v_proof_3449_);
lean_inc_ref(v_root_3855_);
if (v_isShared_3870_ == 0)
{
lean_ctor_set(v___x_3869_, 5, v___x_3873_);
lean_ctor_set(v___x_3869_, 4, v___x_3872_);
v___x_3875_ = v___x_3869_;
goto v_reusejp_3874_;
}
else
{
lean_object* v_reuseFailAlloc_3912_; 
v_reuseFailAlloc_3912_ = lean_alloc_ctor(0, 12, 6);
lean_ctor_set(v_reuseFailAlloc_3912_, 0, v_self_3853_);
lean_ctor_set(v_reuseFailAlloc_3912_, 1, v_next_3854_);
lean_ctor_set(v_reuseFailAlloc_3912_, 2, v_root_3855_);
lean_ctor_set(v_reuseFailAlloc_3912_, 3, v_congr_3856_);
lean_ctor_set(v_reuseFailAlloc_3912_, 4, v___x_3872_);
lean_ctor_set(v_reuseFailAlloc_3912_, 5, v___x_3873_);
lean_ctor_set(v_reuseFailAlloc_3912_, 6, v_size_3857_);
lean_ctor_set(v_reuseFailAlloc_3912_, 7, v_idx_3862_);
lean_ctor_set(v_reuseFailAlloc_3912_, 8, v_generation_3863_);
lean_ctor_set(v_reuseFailAlloc_3912_, 9, v_mt_3864_);
lean_ctor_set(v_reuseFailAlloc_3912_, 10, v_sTerms_3865_);
lean_ctor_set(v_reuseFailAlloc_3912_, 11, v_ematchDiagSource_3867_);
lean_ctor_set_uint8(v_reuseFailAlloc_3912_, sizeof(void*)*12 + 1, v_interpreted_3858_);
lean_ctor_set_uint8(v_reuseFailAlloc_3912_, sizeof(void*)*12 + 2, v_ctor_3859_);
lean_ctor_set_uint8(v_reuseFailAlloc_3912_, sizeof(void*)*12 + 3, v_hasLambdas_3860_);
lean_ctor_set_uint8(v_reuseFailAlloc_3912_, sizeof(void*)*12 + 4, v_heqProofs_3861_);
lean_ctor_set_uint8(v_reuseFailAlloc_3912_, sizeof(void*)*12 + 5, v_funCC_3866_);
v___x_3875_ = v_reuseFailAlloc_3912_;
goto v_reusejp_3874_;
}
v_reusejp_3874_:
{
lean_object* v___x_3876_; 
lean_ctor_set_uint8(v___x_3875_, sizeof(void*)*12, v_flipped_3457_);
lean_inc_ref(v_lhs_3451_);
v___x_3876_ = l_Lean_Meta_Grind_setENode___redArg(v_lhs_3451_, v___x_3875_, v___y_3839_);
if (lean_obj_tag(v___x_3876_) == 0)
{
lean_object* v___x_3877_; 
lean_dec_ref_known(v___x_3876_, 1);
v___x_3877_ = l_Lean_Meta_Grind_getEqcLambdas(v_lhsRoot_3455_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
if (lean_obj_tag(v___x_3877_) == 0)
{
lean_object* v_a_3878_; lean_object* v___x_3879_; 
v_a_3878_ = lean_ctor_get(v___x_3877_, 0);
lean_inc(v_a_3878_);
lean_dec_ref_known(v___x_3877_, 1);
v___x_3879_ = l_Lean_Meta_Grind_getEqcLambdas(v_rhsRoot_3456_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
if (lean_obj_tag(v___x_3879_) == 0)
{
lean_object* v_a_3880_; lean_object* v___x_3881_; lean_object* v___x_3882_; uint8_t v___x_3883_; 
v_a_3880_ = lean_ctor_get(v___x_3879_, 0);
lean_inc(v_a_3880_);
lean_dec_ref_known(v___x_3879_, 1);
v___x_3881_ = lean_array_get_size(v_a_3878_);
v___x_3882_ = lean_unsigned_to_nat(0u);
v___x_3883_ = lean_nat_dec_eq(v___x_3881_, v___x_3882_);
if (v___x_3883_ == 0)
{
lean_object* v_self_3884_; lean_object* v___x_3885_; 
v_self_3884_ = lean_ctor_get(v_rhsRoot_3456_, 0);
lean_inc_ref(v_self_3884_);
v___x_3885_ = l_Lean_Meta_Grind_getFnRoots(v_self_3884_, v___y_3839_, v___y_3840_, v___y_3841_, v___y_3842_, v___y_3843_, v___y_3844_, v___y_3845_, v___y_3846_, v___y_3847_, v___y_3848_);
if (lean_obj_tag(v___x_3885_) == 0)
{
lean_object* v_a_3886_; 
v_a_3886_ = lean_ctor_get(v___x_3885_, 0);
lean_inc(v_a_3886_);
lean_dec_ref_known(v___x_3885_, 1);
v___y_3809_ = v_a_3878_;
v___y_3810_ = v_root_3855_;
v___y_3811_ = v_a_3880_;
v_fns_u2081_3812_ = v_a_3886_;
v___y_3813_ = v___y_3839_;
v___y_3814_ = v___y_3840_;
v___y_3815_ = v___y_3841_;
v___y_3816_ = v___y_3842_;
v___y_3817_ = v___y_3843_;
v___y_3818_ = v___y_3844_;
v___y_3819_ = v___y_3845_;
v___y_3820_ = v___y_3846_;
v___y_3821_ = v___y_3847_;
v___y_3822_ = v___y_3848_;
goto v___jp_3808_;
}
else
{
lean_object* v_a_3887_; lean_object* v___x_3889_; uint8_t v_isShared_3890_; uint8_t v_isSharedCheck_3894_; 
lean_dec(v_a_3880_);
lean_dec(v_a_3878_);
lean_dec_ref(v_root_3855_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhs_3451_);
v_a_3887_ = lean_ctor_get(v___x_3885_, 0);
v_isSharedCheck_3894_ = !lean_is_exclusive(v___x_3885_);
if (v_isSharedCheck_3894_ == 0)
{
v___x_3889_ = v___x_3885_;
v_isShared_3890_ = v_isSharedCheck_3894_;
goto v_resetjp_3888_;
}
else
{
lean_inc(v_a_3887_);
lean_dec(v___x_3885_);
v___x_3889_ = lean_box(0);
v_isShared_3890_ = v_isSharedCheck_3894_;
goto v_resetjp_3888_;
}
v_resetjp_3888_:
{
lean_object* v___x_3892_; 
if (v_isShared_3890_ == 0)
{
v___x_3892_ = v___x_3889_;
goto v_reusejp_3891_;
}
else
{
lean_object* v_reuseFailAlloc_3893_; 
v_reuseFailAlloc_3893_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3893_, 0, v_a_3887_);
v___x_3892_ = v_reuseFailAlloc_3893_;
goto v_reusejp_3891_;
}
v_reusejp_3891_:
{
return v___x_3892_;
}
}
}
}
else
{
lean_object* v___x_3895_; 
v___x_3895_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00Lean_Meta_Grind_propagateBeta_spec__1_spec__1___redArg___closed__0));
v___y_3809_ = v_a_3878_;
v___y_3810_ = v_root_3855_;
v___y_3811_ = v_a_3880_;
v_fns_u2081_3812_ = v___x_3895_;
v___y_3813_ = v___y_3839_;
v___y_3814_ = v___y_3840_;
v___y_3815_ = v___y_3841_;
v___y_3816_ = v___y_3842_;
v___y_3817_ = v___y_3843_;
v___y_3818_ = v___y_3844_;
v___y_3819_ = v___y_3845_;
v___y_3820_ = v___y_3846_;
v___y_3821_ = v___y_3847_;
v___y_3822_ = v___y_3848_;
goto v___jp_3808_;
}
}
else
{
lean_object* v_a_3896_; lean_object* v___x_3898_; uint8_t v_isShared_3899_; uint8_t v_isSharedCheck_3903_; 
lean_dec(v_a_3878_);
lean_dec_ref(v_root_3855_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhs_3451_);
v_a_3896_ = lean_ctor_get(v___x_3879_, 0);
v_isSharedCheck_3903_ = !lean_is_exclusive(v___x_3879_);
if (v_isSharedCheck_3903_ == 0)
{
v___x_3898_ = v___x_3879_;
v_isShared_3899_ = v_isSharedCheck_3903_;
goto v_resetjp_3897_;
}
else
{
lean_inc(v_a_3896_);
lean_dec(v___x_3879_);
v___x_3898_ = lean_box(0);
v_isShared_3899_ = v_isSharedCheck_3903_;
goto v_resetjp_3897_;
}
v_resetjp_3897_:
{
lean_object* v___x_3901_; 
if (v_isShared_3899_ == 0)
{
v___x_3901_ = v___x_3898_;
goto v_reusejp_3900_;
}
else
{
lean_object* v_reuseFailAlloc_3902_; 
v_reuseFailAlloc_3902_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3902_, 0, v_a_3896_);
v___x_3901_ = v_reuseFailAlloc_3902_;
goto v_reusejp_3900_;
}
v_reusejp_3900_:
{
return v___x_3901_;
}
}
}
}
else
{
lean_object* v_a_3904_; lean_object* v___x_3906_; uint8_t v_isShared_3907_; uint8_t v_isSharedCheck_3911_; 
lean_dec_ref(v_root_3855_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhs_3451_);
v_a_3904_ = lean_ctor_get(v___x_3877_, 0);
v_isSharedCheck_3911_ = !lean_is_exclusive(v___x_3877_);
if (v_isSharedCheck_3911_ == 0)
{
v___x_3906_ = v___x_3877_;
v_isShared_3907_ = v_isSharedCheck_3911_;
goto v_resetjp_3905_;
}
else
{
lean_inc(v_a_3904_);
lean_dec(v___x_3877_);
v___x_3906_ = lean_box(0);
v_isShared_3907_ = v_isSharedCheck_3911_;
goto v_resetjp_3905_;
}
v_resetjp_3905_:
{
lean_object* v___x_3909_; 
if (v_isShared_3907_ == 0)
{
v___x_3909_ = v___x_3906_;
goto v_reusejp_3908_;
}
else
{
lean_object* v_reuseFailAlloc_3910_; 
v_reuseFailAlloc_3910_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3910_, 0, v_a_3904_);
v___x_3909_ = v_reuseFailAlloc_3910_;
goto v_reusejp_3908_;
}
v_reusejp_3908_:
{
return v___x_3909_;
}
}
}
}
else
{
lean_dec_ref(v_root_3855_);
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhs_3451_);
return v___x_3876_;
}
}
}
}
}
}
else
{
lean_dec_ref(v_rhsRoot_3456_);
lean_dec_ref(v_lhsRoot_3455_);
lean_dec_ref(v_rhsNode_3454_);
lean_dec_ref(v_lhsNode_3453_);
lean_dec_ref(v_rhs_3452_);
lean_dec_ref(v_lhs_3451_);
lean_dec_ref(v_proof_3449_);
return v___x_3849_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___boxed(lean_object** _args){
lean_object* v_proof_3948_ = _args[0];
lean_object* v_isHEq_3949_ = _args[1];
lean_object* v_lhs_3950_ = _args[2];
lean_object* v_rhs_3951_ = _args[3];
lean_object* v_lhsNode_3952_ = _args[4];
lean_object* v_rhsNode_3953_ = _args[5];
lean_object* v_lhsRoot_3954_ = _args[6];
lean_object* v_rhsRoot_3955_ = _args[7];
lean_object* v_flipped_3956_ = _args[8];
lean_object* v_a_3957_ = _args[9];
lean_object* v_a_3958_ = _args[10];
lean_object* v_a_3959_ = _args[11];
lean_object* v_a_3960_ = _args[12];
lean_object* v_a_3961_ = _args[13];
lean_object* v_a_3962_ = _args[14];
lean_object* v_a_3963_ = _args[15];
lean_object* v_a_3964_ = _args[16];
lean_object* v_a_3965_ = _args[17];
lean_object* v_a_3966_ = _args[18];
lean_object* v_a_3967_ = _args[19];
_start:
{
uint8_t v_isHEq_boxed_3968_; uint8_t v_flipped_boxed_3969_; lean_object* v_res_3970_; 
v_isHEq_boxed_3968_ = lean_unbox(v_isHEq_3949_);
v_flipped_boxed_3969_ = lean_unbox(v_flipped_3956_);
v_res_3970_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_3948_, v_isHEq_boxed_3968_, v_lhs_3950_, v_rhs_3951_, v_lhsNode_3952_, v_rhsNode_3953_, v_lhsRoot_3954_, v_rhsRoot_3955_, v_flipped_boxed_3969_, v_a_3957_, v_a_3958_, v_a_3959_, v_a_3960_, v_a_3961_, v_a_3962_, v_a_3963_, v_a_3964_, v_a_3965_, v_a_3966_);
lean_dec(v_a_3966_);
lean_dec_ref(v_a_3965_);
lean_dec(v_a_3964_);
lean_dec_ref(v_a_3963_);
lean_dec(v_a_3962_);
lean_dec_ref(v_a_3961_);
lean_dec(v_a_3960_);
lean_dec_ref(v_a_3959_);
lean_dec(v_a_3958_);
lean_dec(v_a_3957_);
return v_res_3970_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0(lean_object* v_as_3971_, lean_object* v_as_x27_3972_, lean_object* v_b_3973_, lean_object* v_a_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_, lean_object* v___y_3979_, lean_object* v___y_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_){
_start:
{
lean_object* v___x_3986_; 
v___x_3986_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___redArg(v_as_x27_3972_, v_b_3973_, v___y_3975_, v___y_3976_, v___y_3977_, v___y_3978_, v___y_3979_, v___y_3980_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
return v___x_3986_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0___boxed(lean_object* v_as_3987_, lean_object* v_as_x27_3988_, lean_object* v_b_3989_, lean_object* v_a_3990_, lean_object* v___y_3991_, lean_object* v___y_3992_, lean_object* v___y_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_, lean_object* v___y_3999_, lean_object* v___y_4000_, lean_object* v___y_4001_){
_start:
{
lean_object* v_res_4002_; 
v_res_4002_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__0(v_as_3987_, v_as_x27_3988_, v_b_3989_, v_a_3990_, v___y_3991_, v___y_3992_, v___y_3993_, v___y_3994_, v___y_3995_, v___y_3996_, v___y_3997_, v___y_3998_, v___y_3999_, v___y_4000_);
lean_dec(v___y_4000_);
lean_dec_ref(v___y_3999_);
lean_dec(v___y_3998_);
lean_dec_ref(v___y_3997_);
lean_dec(v___y_3996_);
lean_dec_ref(v___y_3995_);
lean_dec(v___y_3994_);
lean_dec_ref(v___y_3993_);
lean_dec(v___y_3992_);
lean_dec(v___y_3991_);
lean_dec(v_as_x27_3988_);
lean_dec(v_as_3987_);
return v_res_4002_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1(lean_object* v_as_4003_, lean_object* v_as_x27_4004_, lean_object* v_b_4005_, lean_object* v_a_4006_, lean_object* v___y_4007_, lean_object* v___y_4008_, lean_object* v___y_4009_, lean_object* v___y_4010_, lean_object* v___y_4011_, lean_object* v___y_4012_, lean_object* v___y_4013_, lean_object* v___y_4014_, lean_object* v___y_4015_, lean_object* v___y_4016_){
_start:
{
lean_object* v___x_4018_; 
v___x_4018_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___redArg(v_as_x27_4004_, v_b_4005_, v___y_4007_, v___y_4008_, v___y_4009_, v___y_4010_, v___y_4011_, v___y_4012_, v___y_4013_, v___y_4014_, v___y_4015_, v___y_4016_);
return v___x_4018_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1___boxed(lean_object* v_as_4019_, lean_object* v_as_x27_4020_, lean_object* v_b_4021_, lean_object* v_a_4022_, lean_object* v___y_4023_, lean_object* v___y_4024_, lean_object* v___y_4025_, lean_object* v___y_4026_, lean_object* v___y_4027_, lean_object* v___y_4028_, lean_object* v___y_4029_, lean_object* v___y_4030_, lean_object* v___y_4031_, lean_object* v___y_4032_, lean_object* v___y_4033_){
_start:
{
lean_object* v_res_4034_; 
v_res_4034_ = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go_spec__1(v_as_4019_, v_as_x27_4020_, v_b_4021_, v_a_4022_, v___y_4023_, v___y_4024_, v___y_4025_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_, v___y_4030_, v___y_4031_, v___y_4032_);
lean_dec(v___y_4032_);
lean_dec_ref(v___y_4031_);
lean_dec(v___y_4030_);
lean_dec_ref(v___y_4029_);
lean_dec(v___y_4028_);
lean_dec_ref(v___y_4027_);
lean_dec(v___y_4026_);
lean_dec_ref(v___y_4025_);
lean_dec(v___y_4024_);
lean_dec(v___y_4023_);
lean_dec(v_as_x27_4020_);
lean_dec(v_as_4019_);
return v_res_4034_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1(void){
_start:
{
lean_object* v___x_4036_; lean_object* v___x_4037_; 
v___x_4036_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__0));
v___x_4037_ = l_Lean_stringToMessageData(v___x_4036_);
return v___x_4037_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4(void){
_start:
{
lean_object* v___x_4042_; lean_object* v___x_4043_; lean_object* v___x_4044_; 
v___x_4042_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3));
v___x_4043_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_4044_ = l_Lean_Name_append(v___x_4043_, v___x_4042_);
return v___x_4044_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6(void){
_start:
{
lean_object* v___x_4046_; lean_object* v___x_4047_; 
v___x_4046_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__5));
v___x_4047_ = l_Lean_stringToMessageData(v___x_4046_);
return v___x_4047_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8(void){
_start:
{
lean_object* v___x_4049_; lean_object* v___x_4050_; 
v___x_4049_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__7));
v___x_4050_ = l_Lean_stringToMessageData(v___x_4049_);
return v___x_4050_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(lean_object* v_lhs_4051_, lean_object* v_rhs_4052_, lean_object* v_proof_4053_, uint8_t v_isHEq_4054_, lean_object* v_a_4055_, lean_object* v_a_4056_, lean_object* v_a_4057_, lean_object* v_a_4058_, lean_object* v_a_4059_, lean_object* v_a_4060_, lean_object* v_a_4061_, lean_object* v_a_4062_, lean_object* v_a_4063_, lean_object* v_a_4064_){
_start:
{
lean_object* v___x_4069_; lean_object* v___x_4070_; 
v___x_4069_ = lean_st_ref_get(v_a_4055_);
lean_inc_ref(v_lhs_4051_);
v___x_4070_ = l_Lean_Meta_Grind_Goal_getENode(v___x_4069_, v_lhs_4051_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
lean_dec(v___x_4069_);
if (lean_obj_tag(v___x_4070_) == 0)
{
lean_object* v_a_4071_; lean_object* v___x_4072_; lean_object* v___x_4073_; 
v_a_4071_ = lean_ctor_get(v___x_4070_, 0);
lean_inc(v_a_4071_);
lean_dec_ref_known(v___x_4070_, 1);
v___x_4072_ = lean_st_ref_get(v_a_4055_);
lean_inc_ref(v_rhs_4052_);
v___x_4073_ = l_Lean_Meta_Grind_Goal_getENode(v___x_4072_, v_rhs_4052_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
lean_dec(v___x_4072_);
if (lean_obj_tag(v___x_4073_) == 0)
{
lean_object* v_a_4074_; lean_object* v_root_4075_; lean_object* v_root_4076_; size_t v___x_4077_; size_t v___x_4078_; uint8_t v___x_4079_; 
v_a_4074_ = lean_ctor_get(v___x_4073_, 0);
lean_inc(v_a_4074_);
lean_dec_ref_known(v___x_4073_, 1);
v_root_4075_ = lean_ctor_get(v_a_4071_, 2);
v_root_4076_ = lean_ctor_get(v_a_4074_, 2);
v___x_4077_ = lean_ptr_addr(v_root_4075_);
v___x_4078_ = lean_ptr_addr(v_root_4076_);
v___x_4079_ = lean_usize_dec_eq(v___x_4077_, v___x_4078_);
if (v___x_4079_ == 0)
{
lean_object* v_toCold_4080_; lean_object* v_options_4081_; lean_object* v_inheritedTraceOptions_4082_; uint8_t v_hasTrace_4083_; uint8_t v___x_4084_; lean_object* v___y_4086_; lean_object* v___y_4087_; lean_object* v___y_4088_; lean_object* v___y_4089_; lean_object* v___y_4090_; lean_object* v___y_4091_; lean_object* v___y_4092_; lean_object* v___y_4093_; lean_object* v___y_4094_; lean_object* v___y_4095_; uint8_t v___y_4122_; lean_object* v___y_4123_; lean_object* v___y_4124_; lean_object* v___y_4125_; lean_object* v___y_4126_; lean_object* v___y_4127_; lean_object* v___y_4128_; lean_object* v___y_4129_; lean_object* v___y_4130_; lean_object* v___y_4131_; lean_object* v___y_4132_; lean_object* v___y_4133_; lean_object* v___y_4134_; uint8_t v___y_4150_; lean_object* v___y_4151_; lean_object* v___y_4152_; lean_object* v___y_4153_; lean_object* v___y_4154_; lean_object* v___y_4155_; lean_object* v___y_4156_; lean_object* v___y_4157_; lean_object* v___y_4158_; lean_object* v___y_4159_; lean_object* v___y_4160_; lean_object* v___y_4161_; lean_object* v___y_4162_; uint8_t v___y_4180_; uint8_t v___y_4181_; lean_object* v___y_4182_; lean_object* v___y_4183_; lean_object* v___y_4184_; lean_object* v___y_4185_; lean_object* v___y_4186_; lean_object* v___y_4187_; lean_object* v___y_4188_; lean_object* v___y_4189_; lean_object* v___y_4190_; lean_object* v___y_4191_; lean_object* v___y_4192_; lean_object* v___y_4193_; lean_object* v___y_4196_; lean_object* v___y_4197_; lean_object* v___y_4198_; lean_object* v___y_4199_; lean_object* v___y_4200_; lean_object* v___y_4201_; lean_object* v___y_4202_; lean_object* v___y_4203_; uint8_t v___y_4204_; lean_object* v___y_4205_; uint8_t v___y_4206_; lean_object* v___y_4207_; lean_object* v___y_4208_; lean_object* v___y_4209_; lean_object* v___y_4212_; lean_object* v___y_4213_; lean_object* v___y_4214_; lean_object* v___y_4215_; lean_object* v___y_4216_; lean_object* v___y_4217_; lean_object* v___y_4218_; lean_object* v___y_4219_; uint8_t v___y_4220_; lean_object* v___y_4221_; uint8_t v___y_4222_; lean_object* v___y_4223_; lean_object* v___y_4224_; lean_object* v___y_4225_; lean_object* v___y_4228_; lean_object* v___y_4229_; lean_object* v___y_4230_; lean_object* v___y_4231_; lean_object* v___y_4232_; lean_object* v___y_4233_; lean_object* v___y_4234_; lean_object* v___y_4235_; lean_object* v_size_4236_; uint8_t v_interpreted_4237_; uint8_t v_ctor_4238_; uint8_t v___y_4239_; lean_object* v___y_4240_; uint8_t v___y_4241_; lean_object* v___y_4242_; lean_object* v___y_4243_; lean_object* v___y_4244_; lean_object* v___y_4248_; lean_object* v___y_4249_; lean_object* v___y_4250_; lean_object* v___y_4251_; lean_object* v___y_4252_; lean_object* v___y_4253_; lean_object* v___y_4254_; uint8_t v_ctor_4255_; lean_object* v___y_4256_; uint8_t v___y_4257_; lean_object* v___y_4258_; uint8_t v___y_4259_; lean_object* v___y_4260_; lean_object* v___y_4261_; lean_object* v___y_4262_; lean_object* v___y_4270_; lean_object* v___y_4271_; uint8_t v_valueInconsistency_4272_; uint8_t v_trueEqFalse_4273_; lean_object* v___y_4274_; lean_object* v___y_4275_; lean_object* v___y_4276_; lean_object* v___y_4277_; lean_object* v___y_4278_; lean_object* v___y_4279_; lean_object* v___y_4280_; lean_object* v___y_4281_; lean_object* v___y_4282_; lean_object* v___y_4283_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4291_; lean_object* v___y_4292_; lean_object* v___y_4293_; lean_object* v___y_4294_; lean_object* v___y_4295_; lean_object* v___y_4296_; lean_object* v___y_4297_; lean_object* v___y_4298_; lean_object* v___y_4299_; lean_object* v___y_4300_; lean_object* v___y_4303_; lean_object* v___y_4304_; lean_object* v___y_4305_; lean_object* v___y_4306_; lean_object* v___y_4307_; lean_object* v___y_4308_; lean_object* v___y_4309_; lean_object* v___y_4310_; lean_object* v___y_4311_; lean_object* v___y_4312_; lean_object* v___y_4313_; lean_object* v___y_4314_; lean_object* v___y_4315_; lean_object* v___y_4316_; lean_object* v___y_4329_; lean_object* v___y_4330_; lean_object* v___y_4331_; lean_object* v___y_4332_; lean_object* v___y_4333_; lean_object* v___y_4334_; lean_object* v___y_4335_; lean_object* v___y_4336_; lean_object* v___y_4337_; lean_object* v___y_4338_; 
v_toCold_4080_ = lean_ctor_get(v_a_4063_, 0);
v_options_4081_ = lean_ctor_get(v_toCold_4080_, 2);
v_inheritedTraceOptions_4082_ = lean_ctor_get(v_toCold_4080_, 11);
v_hasTrace_4083_ = lean_ctor_get_uint8(v_options_4081_, sizeof(void*)*1);
v___x_4084_ = 1;
if (v_hasTrace_4083_ == 0)
{
v___y_4329_ = v_a_4055_;
v___y_4330_ = v_a_4056_;
v___y_4331_ = v_a_4057_;
v___y_4332_ = v_a_4058_;
v___y_4333_ = v_a_4059_;
v___y_4334_ = v_a_4060_;
v___y_4335_ = v_a_4061_;
v___y_4336_ = v_a_4062_;
v___y_4337_ = v_a_4063_;
v___y_4338_ = v_a_4064_;
goto v___jp_4328_;
}
else
{
lean_object* v___x_4372_; lean_object* v_____do__lift_4374_; lean_object* v___y_4375_; lean_object* v___y_4376_; lean_object* v___y_4377_; lean_object* v___y_4378_; lean_object* v___y_4379_; lean_object* v___y_4380_; lean_object* v___y_4381_; lean_object* v___y_4382_; lean_object* v___y_4383_; lean_object* v___y_4384_; lean_object* v___x_4387_; uint8_t v___x_4388_; 
v___x_4372_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__3));
v___x_4387_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__4);
v___x_4388_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4082_, v_options_4081_, v___x_4387_);
if (v___x_4388_ == 0)
{
v___y_4329_ = v_a_4055_;
v___y_4330_ = v_a_4056_;
v___y_4331_ = v_a_4057_;
v___y_4332_ = v_a_4058_;
v___y_4333_ = v_a_4059_;
v___y_4334_ = v_a_4060_;
v___y_4335_ = v_a_4061_;
v___y_4336_ = v_a_4062_;
v___y_4337_ = v_a_4063_;
v___y_4338_ = v_a_4064_;
goto v___jp_4328_;
}
else
{
lean_object* v___x_4389_; 
v___x_4389_ = l_Lean_Meta_Grind_updateLastTag(v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
if (lean_obj_tag(v___x_4389_) == 0)
{
lean_dec_ref_known(v___x_4389_, 1);
if (v_isHEq_4054_ == 0)
{
lean_object* v___x_4390_; 
lean_inc_ref(v_rhs_4052_);
lean_inc_ref(v_lhs_4051_);
v___x_4390_ = l_Lean_Meta_mkEq(v_lhs_4051_, v_rhs_4052_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
if (lean_obj_tag(v___x_4390_) == 0)
{
lean_object* v_a_4391_; 
v_a_4391_ = lean_ctor_get(v___x_4390_, 0);
lean_inc(v_a_4391_);
lean_dec_ref_known(v___x_4390_, 1);
v_____do__lift_4374_ = v_a_4391_;
v___y_4375_ = v_a_4055_;
v___y_4376_ = v_a_4056_;
v___y_4377_ = v_a_4057_;
v___y_4378_ = v_a_4058_;
v___y_4379_ = v_a_4059_;
v___y_4380_ = v_a_4060_;
v___y_4381_ = v_a_4061_;
v___y_4382_ = v_a_4062_;
v___y_4383_ = v_a_4063_;
v___y_4384_ = v_a_4064_;
goto v___jp_4373_;
}
else
{
lean_object* v_a_4392_; lean_object* v___x_4394_; uint8_t v_isShared_4395_; uint8_t v_isSharedCheck_4399_; 
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
v_a_4392_ = lean_ctor_get(v___x_4390_, 0);
v_isSharedCheck_4399_ = !lean_is_exclusive(v___x_4390_);
if (v_isSharedCheck_4399_ == 0)
{
v___x_4394_ = v___x_4390_;
v_isShared_4395_ = v_isSharedCheck_4399_;
goto v_resetjp_4393_;
}
else
{
lean_inc(v_a_4392_);
lean_dec(v___x_4390_);
v___x_4394_ = lean_box(0);
v_isShared_4395_ = v_isSharedCheck_4399_;
goto v_resetjp_4393_;
}
v_resetjp_4393_:
{
lean_object* v___x_4397_; 
if (v_isShared_4395_ == 0)
{
v___x_4397_ = v___x_4394_;
goto v_reusejp_4396_;
}
else
{
lean_object* v_reuseFailAlloc_4398_; 
v_reuseFailAlloc_4398_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4398_, 0, v_a_4392_);
v___x_4397_ = v_reuseFailAlloc_4398_;
goto v_reusejp_4396_;
}
v_reusejp_4396_:
{
return v___x_4397_;
}
}
}
}
else
{
lean_object* v___x_4400_; 
lean_inc_ref(v_rhs_4052_);
lean_inc_ref(v_lhs_4051_);
v___x_4400_ = l_Lean_Meta_mkHEq(v_lhs_4051_, v_rhs_4052_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
if (lean_obj_tag(v___x_4400_) == 0)
{
lean_object* v_a_4401_; 
v_a_4401_ = lean_ctor_get(v___x_4400_, 0);
lean_inc(v_a_4401_);
lean_dec_ref_known(v___x_4400_, 1);
v_____do__lift_4374_ = v_a_4401_;
v___y_4375_ = v_a_4055_;
v___y_4376_ = v_a_4056_;
v___y_4377_ = v_a_4057_;
v___y_4378_ = v_a_4058_;
v___y_4379_ = v_a_4059_;
v___y_4380_ = v_a_4060_;
v___y_4381_ = v_a_4061_;
v___y_4382_ = v_a_4062_;
v___y_4383_ = v_a_4063_;
v___y_4384_ = v_a_4064_;
goto v___jp_4373_;
}
else
{
lean_object* v_a_4402_; lean_object* v___x_4404_; uint8_t v_isShared_4405_; uint8_t v_isSharedCheck_4409_; 
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
v_a_4402_ = lean_ctor_get(v___x_4400_, 0);
v_isSharedCheck_4409_ = !lean_is_exclusive(v___x_4400_);
if (v_isSharedCheck_4409_ == 0)
{
v___x_4404_ = v___x_4400_;
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
else
{
lean_inc(v_a_4402_);
lean_dec(v___x_4400_);
v___x_4404_ = lean_box(0);
v_isShared_4405_ = v_isSharedCheck_4409_;
goto v_resetjp_4403_;
}
v_resetjp_4403_:
{
lean_object* v___x_4407_; 
if (v_isShared_4405_ == 0)
{
v___x_4407_ = v___x_4404_;
goto v_reusejp_4406_;
}
else
{
lean_object* v_reuseFailAlloc_4408_; 
v_reuseFailAlloc_4408_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4408_, 0, v_a_4402_);
v___x_4407_ = v_reuseFailAlloc_4408_;
goto v_reusejp_4406_;
}
v_reusejp_4406_:
{
return v___x_4407_;
}
}
}
}
}
else
{
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
return v___x_4389_;
}
}
v___jp_4373_:
{
lean_object* v___x_4385_; lean_object* v___x_4386_; 
v___x_4385_ = l_Lean_MessageData_ofExpr(v_____do__lift_4374_);
v___x_4386_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_4372_, v___x_4385_, v___y_4381_, v___y_4382_, v___y_4383_, v___y_4384_);
if (lean_obj_tag(v___x_4386_) == 0)
{
lean_dec_ref_known(v___x_4386_, 1);
v___y_4329_ = v___y_4375_;
v___y_4330_ = v___y_4376_;
v___y_4331_ = v___y_4377_;
v___y_4332_ = v___y_4378_;
v___y_4333_ = v___y_4379_;
v___y_4334_ = v___y_4380_;
v___y_4335_ = v___y_4381_;
v___y_4336_ = v___y_4382_;
v___y_4337_ = v___y_4383_;
v___y_4338_ = v___y_4384_;
goto v___jp_4328_;
}
else
{
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
return v___x_4386_;
}
}
}
v___jp_4085_:
{
lean_object* v_toCold_4096_; lean_object* v_options_4097_; uint8_t v_hasTrace_4098_; 
v_toCold_4096_ = lean_ctor_get(v___y_4094_, 0);
v_options_4097_ = lean_ctor_get(v_toCold_4096_, 2);
v_hasTrace_4098_ = lean_ctor_get_uint8(v_options_4097_, sizeof(void*)*1);
if (v_hasTrace_4098_ == 0)
{
lean_object* v___x_4099_; 
v___x_4099_ = l_Lean_Meta_Grind_checkInvariants(v___x_4079_, v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_);
return v___x_4099_;
}
else
{
lean_object* v_inheritedTraceOptions_4100_; lean_object* v___x_4101_; lean_object* v___x_4102_; uint8_t v___x_4103_; 
v_inheritedTraceOptions_4100_ = lean_ctor_get(v_toCold_4096_, 11);
v___x_4101_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_4102_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_4103_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4100_, v_options_4097_, v___x_4102_);
if (v___x_4103_ == 0)
{
lean_object* v___x_4104_; 
v___x_4104_ = l_Lean_Meta_Grind_checkInvariants(v___x_4079_, v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_);
return v___x_4104_;
}
else
{
lean_object* v___x_4105_; 
v___x_4105_ = l_Lean_Meta_Grind_updateLastTag(v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_);
if (lean_obj_tag(v___x_4105_) == 0)
{
lean_object* v___x_4106_; lean_object* v___x_4107_; 
lean_dec_ref_known(v___x_4105_, 1);
v___x_4106_ = lean_st_ref_get(v___y_4086_);
v___x_4107_ = l_Lean_Meta_Grind_Goal_ppState(v___x_4106_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_);
lean_dec(v___x_4106_);
if (lean_obj_tag(v___x_4107_) == 0)
{
lean_object* v_a_4108_; lean_object* v___x_4109_; lean_object* v___x_4110_; lean_object* v___x_4111_; 
v_a_4108_ = lean_ctor_get(v___x_4107_, 0);
lean_inc(v_a_4108_);
lean_dec_ref_known(v___x_4107_, 1);
v___x_4109_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__1);
v___x_4110_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4110_, 0, v___x_4109_);
lean_ctor_set(v___x_4110_, 1, v_a_4108_);
v___x_4111_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_4101_, v___x_4110_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_);
if (lean_obj_tag(v___x_4111_) == 0)
{
lean_object* v___x_4112_; 
lean_dec_ref_known(v___x_4111_, 1);
v___x_4112_ = l_Lean_Meta_Grind_checkInvariants(v___x_4079_, v___y_4086_, v___y_4087_, v___y_4088_, v___y_4089_, v___y_4090_, v___y_4091_, v___y_4092_, v___y_4093_, v___y_4094_, v___y_4095_);
return v___x_4112_;
}
else
{
return v___x_4111_;
}
}
else
{
lean_object* v_a_4113_; lean_object* v___x_4115_; uint8_t v_isShared_4116_; uint8_t v_isSharedCheck_4120_; 
v_a_4113_ = lean_ctor_get(v___x_4107_, 0);
v_isSharedCheck_4120_ = !lean_is_exclusive(v___x_4107_);
if (v_isSharedCheck_4120_ == 0)
{
v___x_4115_ = v___x_4107_;
v_isShared_4116_ = v_isSharedCheck_4120_;
goto v_resetjp_4114_;
}
else
{
lean_inc(v_a_4113_);
lean_dec(v___x_4107_);
v___x_4115_ = lean_box(0);
v_isShared_4116_ = v_isSharedCheck_4120_;
goto v_resetjp_4114_;
}
v_resetjp_4114_:
{
lean_object* v___x_4118_; 
if (v_isShared_4116_ == 0)
{
v___x_4118_ = v___x_4115_;
goto v_reusejp_4117_;
}
else
{
lean_object* v_reuseFailAlloc_4119_; 
v_reuseFailAlloc_4119_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4119_, 0, v_a_4113_);
v___x_4118_ = v_reuseFailAlloc_4119_;
goto v_reusejp_4117_;
}
v_reusejp_4117_:
{
return v___x_4118_;
}
}
}
}
else
{
return v___x_4105_;
}
}
}
}
v___jp_4121_:
{
lean_object* v___x_4135_; 
v___x_4135_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_4125_);
if (lean_obj_tag(v___x_4135_) == 0)
{
lean_object* v_a_4136_; uint8_t v___x_4137_; 
v_a_4136_ = lean_ctor_get(v___x_4135_, 0);
lean_inc(v_a_4136_);
lean_dec_ref_known(v___x_4135_, 1);
v___x_4137_ = lean_unbox(v_a_4136_);
lean_dec(v_a_4136_);
if (v___x_4137_ == 0)
{
if (v___y_4122_ == 0)
{
lean_dec_ref(v___y_4124_);
lean_dec_ref(v___y_4123_);
v___y_4086_ = v___y_4125_;
v___y_4087_ = v___y_4126_;
v___y_4088_ = v___y_4127_;
v___y_4089_ = v___y_4128_;
v___y_4090_ = v___y_4129_;
v___y_4091_ = v___y_4130_;
v___y_4092_ = v___y_4131_;
v___y_4093_ = v___y_4132_;
v___y_4094_ = v___y_4133_;
v___y_4095_ = v___y_4134_;
goto v___jp_4085_;
}
else
{
lean_object* v_self_4138_; lean_object* v_self_4139_; lean_object* v___x_4140_; 
v_self_4138_ = lean_ctor_get(v___y_4123_, 0);
lean_inc_ref(v_self_4138_);
lean_dec_ref(v___y_4123_);
v_self_4139_ = lean_ctor_get(v___y_4124_, 0);
lean_inc_ref(v_self_4139_);
lean_dec_ref(v___y_4124_);
v___x_4140_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithValuesEq(v_self_4138_, v_self_4139_, v___y_4125_, v___y_4126_, v___y_4127_, v___y_4128_, v___y_4129_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_, v___y_4134_);
if (lean_obj_tag(v___x_4140_) == 0)
{
lean_dec_ref_known(v___x_4140_, 1);
v___y_4086_ = v___y_4125_;
v___y_4087_ = v___y_4126_;
v___y_4088_ = v___y_4127_;
v___y_4089_ = v___y_4128_;
v___y_4090_ = v___y_4129_;
v___y_4091_ = v___y_4130_;
v___y_4092_ = v___y_4131_;
v___y_4093_ = v___y_4132_;
v___y_4094_ = v___y_4133_;
v___y_4095_ = v___y_4134_;
goto v___jp_4085_;
}
else
{
return v___x_4140_;
}
}
}
else
{
lean_dec_ref(v___y_4124_);
lean_dec_ref(v___y_4123_);
v___y_4086_ = v___y_4125_;
v___y_4087_ = v___y_4126_;
v___y_4088_ = v___y_4127_;
v___y_4089_ = v___y_4128_;
v___y_4090_ = v___y_4129_;
v___y_4091_ = v___y_4130_;
v___y_4092_ = v___y_4131_;
v___y_4093_ = v___y_4132_;
v___y_4094_ = v___y_4133_;
v___y_4095_ = v___y_4134_;
goto v___jp_4085_;
}
}
else
{
lean_object* v_a_4141_; lean_object* v___x_4143_; uint8_t v_isShared_4144_; uint8_t v_isSharedCheck_4148_; 
lean_dec_ref(v___y_4124_);
lean_dec_ref(v___y_4123_);
v_a_4141_ = lean_ctor_get(v___x_4135_, 0);
v_isSharedCheck_4148_ = !lean_is_exclusive(v___x_4135_);
if (v_isSharedCheck_4148_ == 0)
{
v___x_4143_ = v___x_4135_;
v_isShared_4144_ = v_isSharedCheck_4148_;
goto v_resetjp_4142_;
}
else
{
lean_inc(v_a_4141_);
lean_dec(v___x_4135_);
v___x_4143_ = lean_box(0);
v_isShared_4144_ = v_isSharedCheck_4148_;
goto v_resetjp_4142_;
}
v_resetjp_4142_:
{
lean_object* v___x_4146_; 
if (v_isShared_4144_ == 0)
{
v___x_4146_ = v___x_4143_;
goto v_reusejp_4145_;
}
else
{
lean_object* v_reuseFailAlloc_4147_; 
v_reuseFailAlloc_4147_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4147_, 0, v_a_4141_);
v___x_4146_ = v_reuseFailAlloc_4147_;
goto v_reusejp_4145_;
}
v_reusejp_4145_:
{
return v___x_4146_;
}
}
}
}
v___jp_4149_:
{
lean_object* v___x_4163_; 
v___x_4163_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_4153_);
if (lean_obj_tag(v___x_4163_) == 0)
{
lean_object* v_a_4164_; uint8_t v___x_4165_; 
v_a_4164_ = lean_ctor_get(v___x_4163_, 0);
lean_inc(v_a_4164_);
lean_dec_ref_known(v___x_4163_, 1);
v___x_4165_ = lean_unbox(v_a_4164_);
lean_dec(v_a_4164_);
if (v___x_4165_ == 0)
{
uint8_t v_ctor_4166_; 
v_ctor_4166_ = lean_ctor_get_uint8(v___y_4151_, sizeof(void*)*12 + 2);
if (v_ctor_4166_ == 0)
{
v___y_4122_ = v___y_4150_;
v___y_4123_ = v___y_4151_;
v___y_4124_ = v___y_4152_;
v___y_4125_ = v___y_4153_;
v___y_4126_ = v___y_4154_;
v___y_4127_ = v___y_4155_;
v___y_4128_ = v___y_4156_;
v___y_4129_ = v___y_4157_;
v___y_4130_ = v___y_4158_;
v___y_4131_ = v___y_4159_;
v___y_4132_ = v___y_4160_;
v___y_4133_ = v___y_4161_;
v___y_4134_ = v___y_4162_;
goto v___jp_4121_;
}
else
{
uint8_t v_ctor_4167_; 
v_ctor_4167_ = lean_ctor_get_uint8(v___y_4152_, sizeof(void*)*12 + 2);
if (v_ctor_4167_ == 0)
{
v___y_4122_ = v___y_4150_;
v___y_4123_ = v___y_4151_;
v___y_4124_ = v___y_4152_;
v___y_4125_ = v___y_4153_;
v___y_4126_ = v___y_4154_;
v___y_4127_ = v___y_4155_;
v___y_4128_ = v___y_4156_;
v___y_4129_ = v___y_4157_;
v___y_4130_ = v___y_4158_;
v___y_4131_ = v___y_4159_;
v___y_4132_ = v___y_4160_;
v___y_4133_ = v___y_4161_;
v___y_4134_ = v___y_4162_;
goto v___jp_4121_;
}
else
{
lean_object* v_self_4168_; lean_object* v_self_4169_; lean_object* v___x_4170_; 
v_self_4168_ = lean_ctor_get(v___y_4151_, 0);
v_self_4169_ = lean_ctor_get(v___y_4152_, 0);
lean_inc_ref(v_self_4169_);
lean_inc_ref(v_self_4168_);
v___x_4170_ = l_Lean_Meta_Grind_propagateCtor(v_self_4168_, v_self_4169_, v___y_4153_, v___y_4154_, v___y_4155_, v___y_4156_, v___y_4157_, v___y_4158_, v___y_4159_, v___y_4160_, v___y_4161_, v___y_4162_);
if (lean_obj_tag(v___x_4170_) == 0)
{
lean_dec_ref_known(v___x_4170_, 1);
v___y_4122_ = v___y_4150_;
v___y_4123_ = v___y_4151_;
v___y_4124_ = v___y_4152_;
v___y_4125_ = v___y_4153_;
v___y_4126_ = v___y_4154_;
v___y_4127_ = v___y_4155_;
v___y_4128_ = v___y_4156_;
v___y_4129_ = v___y_4157_;
v___y_4130_ = v___y_4158_;
v___y_4131_ = v___y_4159_;
v___y_4132_ = v___y_4160_;
v___y_4133_ = v___y_4161_;
v___y_4134_ = v___y_4162_;
goto v___jp_4121_;
}
else
{
lean_dec_ref(v___y_4152_);
lean_dec_ref(v___y_4151_);
return v___x_4170_;
}
}
}
}
else
{
v___y_4122_ = v___y_4150_;
v___y_4123_ = v___y_4151_;
v___y_4124_ = v___y_4152_;
v___y_4125_ = v___y_4153_;
v___y_4126_ = v___y_4154_;
v___y_4127_ = v___y_4155_;
v___y_4128_ = v___y_4156_;
v___y_4129_ = v___y_4157_;
v___y_4130_ = v___y_4158_;
v___y_4131_ = v___y_4159_;
v___y_4132_ = v___y_4160_;
v___y_4133_ = v___y_4161_;
v___y_4134_ = v___y_4162_;
goto v___jp_4121_;
}
}
else
{
lean_object* v_a_4171_; lean_object* v___x_4173_; uint8_t v_isShared_4174_; uint8_t v_isSharedCheck_4178_; 
lean_dec_ref(v___y_4152_);
lean_dec_ref(v___y_4151_);
v_a_4171_ = lean_ctor_get(v___x_4163_, 0);
v_isSharedCheck_4178_ = !lean_is_exclusive(v___x_4163_);
if (v_isSharedCheck_4178_ == 0)
{
v___x_4173_ = v___x_4163_;
v_isShared_4174_ = v_isSharedCheck_4178_;
goto v_resetjp_4172_;
}
else
{
lean_inc(v_a_4171_);
lean_dec(v___x_4163_);
v___x_4173_ = lean_box(0);
v_isShared_4174_ = v_isSharedCheck_4178_;
goto v_resetjp_4172_;
}
v_resetjp_4172_:
{
lean_object* v___x_4176_; 
if (v_isShared_4174_ == 0)
{
v___x_4176_ = v___x_4173_;
goto v_reusejp_4175_;
}
else
{
lean_object* v_reuseFailAlloc_4177_; 
v_reuseFailAlloc_4177_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4177_, 0, v_a_4171_);
v___x_4176_ = v_reuseFailAlloc_4177_;
goto v_reusejp_4175_;
}
v_reusejp_4175_:
{
return v___x_4176_;
}
}
}
}
v___jp_4179_:
{
if (v___y_4181_ == 0)
{
v___y_4150_ = v___y_4180_;
v___y_4151_ = v___y_4182_;
v___y_4152_ = v___y_4183_;
v___y_4153_ = v___y_4184_;
v___y_4154_ = v___y_4185_;
v___y_4155_ = v___y_4186_;
v___y_4156_ = v___y_4187_;
v___y_4157_ = v___y_4188_;
v___y_4158_ = v___y_4189_;
v___y_4159_ = v___y_4190_;
v___y_4160_ = v___y_4191_;
v___y_4161_ = v___y_4192_;
v___y_4162_ = v___y_4193_;
goto v___jp_4149_;
}
else
{
lean_object* v___x_4194_; 
v___x_4194_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_closeGoalWithTrueEqFalse(v___y_4184_, v___y_4185_, v___y_4186_, v___y_4187_, v___y_4188_, v___y_4189_, v___y_4190_, v___y_4191_, v___y_4192_, v___y_4193_);
if (lean_obj_tag(v___x_4194_) == 0)
{
lean_dec_ref_known(v___x_4194_, 1);
v___y_4150_ = v___y_4180_;
v___y_4151_ = v___y_4182_;
v___y_4152_ = v___y_4183_;
v___y_4153_ = v___y_4184_;
v___y_4154_ = v___y_4185_;
v___y_4155_ = v___y_4186_;
v___y_4156_ = v___y_4187_;
v___y_4157_ = v___y_4188_;
v___y_4158_ = v___y_4189_;
v___y_4159_ = v___y_4190_;
v___y_4160_ = v___y_4191_;
v___y_4161_ = v___y_4192_;
v___y_4162_ = v___y_4193_;
goto v___jp_4149_;
}
else
{
lean_dec_ref(v___y_4183_);
lean_dec_ref(v___y_4182_);
return v___x_4194_;
}
}
}
v___jp_4195_:
{
lean_object* v___x_4210_; 
lean_inc_ref(v___y_4202_);
lean_inc_ref(v___y_4203_);
v___x_4210_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_4053_, v_isHEq_4054_, v_rhs_4052_, v_lhs_4051_, v_a_4074_, v_a_4071_, v___y_4203_, v___y_4202_, v___x_4084_, v___y_4201_, v___y_4207_, v___y_4196_, v___y_4197_, v___y_4208_, v___y_4209_, v___y_4200_, v___y_4199_, v___y_4198_, v___y_4205_);
if (lean_obj_tag(v___x_4210_) == 0)
{
lean_dec_ref_known(v___x_4210_, 1);
v___y_4180_ = v___y_4204_;
v___y_4181_ = v___y_4206_;
v___y_4182_ = v___y_4202_;
v___y_4183_ = v___y_4203_;
v___y_4184_ = v___y_4201_;
v___y_4185_ = v___y_4207_;
v___y_4186_ = v___y_4196_;
v___y_4187_ = v___y_4197_;
v___y_4188_ = v___y_4208_;
v___y_4189_ = v___y_4209_;
v___y_4190_ = v___y_4200_;
v___y_4191_ = v___y_4199_;
v___y_4192_ = v___y_4198_;
v___y_4193_ = v___y_4205_;
goto v___jp_4179_;
}
else
{
lean_dec_ref(v___y_4203_);
lean_dec_ref(v___y_4202_);
return v___x_4210_;
}
}
v___jp_4211_:
{
lean_object* v___x_4226_; 
lean_inc_ref(v___y_4219_);
lean_inc_ref(v___y_4218_);
v___x_4226_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go(v_proof_4053_, v_isHEq_4054_, v_lhs_4051_, v_rhs_4052_, v_a_4071_, v_a_4074_, v___y_4218_, v___y_4219_, v___x_4079_, v___y_4217_, v___y_4223_, v___y_4212_, v___y_4213_, v___y_4224_, v___y_4225_, v___y_4216_, v___y_4215_, v___y_4214_, v___y_4221_);
if (lean_obj_tag(v___x_4226_) == 0)
{
lean_dec_ref_known(v___x_4226_, 1);
v___y_4180_ = v___y_4220_;
v___y_4181_ = v___y_4222_;
v___y_4182_ = v___y_4218_;
v___y_4183_ = v___y_4219_;
v___y_4184_ = v___y_4217_;
v___y_4185_ = v___y_4223_;
v___y_4186_ = v___y_4212_;
v___y_4187_ = v___y_4213_;
v___y_4188_ = v___y_4224_;
v___y_4189_ = v___y_4225_;
v___y_4190_ = v___y_4216_;
v___y_4191_ = v___y_4215_;
v___y_4192_ = v___y_4214_;
v___y_4193_ = v___y_4221_;
goto v___jp_4179_;
}
else
{
lean_dec_ref(v___y_4219_);
lean_dec_ref(v___y_4218_);
return v___x_4226_;
}
}
v___jp_4227_:
{
lean_object* v_size_4245_; uint8_t v___x_4246_; 
v_size_4245_ = lean_ctor_get(v___y_4234_, 6);
v___x_4246_ = lean_nat_dec_lt(v_size_4236_, v_size_4245_);
lean_dec(v_size_4236_);
if (v___x_4246_ == 0)
{
v___y_4212_ = v___y_4228_;
v___y_4213_ = v___y_4229_;
v___y_4214_ = v___y_4230_;
v___y_4215_ = v___y_4231_;
v___y_4216_ = v___y_4232_;
v___y_4217_ = v___y_4233_;
v___y_4218_ = v___y_4234_;
v___y_4219_ = v___y_4235_;
v___y_4220_ = v___y_4239_;
v___y_4221_ = v___y_4240_;
v___y_4222_ = v___y_4241_;
v___y_4223_ = v___y_4242_;
v___y_4224_ = v___y_4244_;
v___y_4225_ = v___y_4243_;
goto v___jp_4211_;
}
else
{
if (v_interpreted_4237_ == 0)
{
if (v_ctor_4238_ == 0)
{
v___y_4196_ = v___y_4228_;
v___y_4197_ = v___y_4229_;
v___y_4198_ = v___y_4230_;
v___y_4199_ = v___y_4231_;
v___y_4200_ = v___y_4232_;
v___y_4201_ = v___y_4233_;
v___y_4202_ = v___y_4234_;
v___y_4203_ = v___y_4235_;
v___y_4204_ = v___y_4239_;
v___y_4205_ = v___y_4240_;
v___y_4206_ = v___y_4241_;
v___y_4207_ = v___y_4242_;
v___y_4208_ = v___y_4244_;
v___y_4209_ = v___y_4243_;
goto v___jp_4195_;
}
else
{
v___y_4212_ = v___y_4228_;
v___y_4213_ = v___y_4229_;
v___y_4214_ = v___y_4230_;
v___y_4215_ = v___y_4231_;
v___y_4216_ = v___y_4232_;
v___y_4217_ = v___y_4233_;
v___y_4218_ = v___y_4234_;
v___y_4219_ = v___y_4235_;
v___y_4220_ = v___y_4239_;
v___y_4221_ = v___y_4240_;
v___y_4222_ = v___y_4241_;
v___y_4223_ = v___y_4242_;
v___y_4224_ = v___y_4244_;
v___y_4225_ = v___y_4243_;
goto v___jp_4211_;
}
}
else
{
v___y_4212_ = v___y_4228_;
v___y_4213_ = v___y_4229_;
v___y_4214_ = v___y_4230_;
v___y_4215_ = v___y_4231_;
v___y_4216_ = v___y_4232_;
v___y_4217_ = v___y_4233_;
v___y_4218_ = v___y_4234_;
v___y_4219_ = v___y_4235_;
v___y_4220_ = v___y_4239_;
v___y_4221_ = v___y_4240_;
v___y_4222_ = v___y_4241_;
v___y_4223_ = v___y_4242_;
v___y_4224_ = v___y_4244_;
v___y_4225_ = v___y_4243_;
goto v___jp_4211_;
}
}
}
v___jp_4247_:
{
if (v_ctor_4255_ == 0)
{
lean_object* v_size_4263_; uint8_t v_interpreted_4264_; uint8_t v_ctor_4265_; 
v_size_4263_ = lean_ctor_get(v___y_4256_, 6);
lean_inc(v_size_4263_);
v_interpreted_4264_ = lean_ctor_get_uint8(v___y_4256_, sizeof(void*)*12 + 1);
v_ctor_4265_ = lean_ctor_get_uint8(v___y_4256_, sizeof(void*)*12 + 2);
v___y_4228_ = v___y_4248_;
v___y_4229_ = v___y_4249_;
v___y_4230_ = v___y_4250_;
v___y_4231_ = v___y_4251_;
v___y_4232_ = v___y_4252_;
v___y_4233_ = v___y_4253_;
v___y_4234_ = v___y_4254_;
v___y_4235_ = v___y_4256_;
v_size_4236_ = v_size_4263_;
v_interpreted_4237_ = v_interpreted_4264_;
v_ctor_4238_ = v_ctor_4265_;
v___y_4239_ = v___y_4257_;
v___y_4240_ = v___y_4258_;
v___y_4241_ = v___y_4259_;
v___y_4242_ = v___y_4260_;
v___y_4243_ = v___y_4262_;
v___y_4244_ = v___y_4261_;
goto v___jp_4227_;
}
else
{
uint8_t v_ctor_4266_; 
v_ctor_4266_ = lean_ctor_get_uint8(v___y_4256_, sizeof(void*)*12 + 2);
if (v_ctor_4266_ == 0)
{
v___y_4196_ = v___y_4248_;
v___y_4197_ = v___y_4249_;
v___y_4198_ = v___y_4250_;
v___y_4199_ = v___y_4251_;
v___y_4200_ = v___y_4252_;
v___y_4201_ = v___y_4253_;
v___y_4202_ = v___y_4254_;
v___y_4203_ = v___y_4256_;
v___y_4204_ = v___y_4257_;
v___y_4205_ = v___y_4258_;
v___y_4206_ = v___y_4259_;
v___y_4207_ = v___y_4260_;
v___y_4208_ = v___y_4261_;
v___y_4209_ = v___y_4262_;
goto v___jp_4195_;
}
else
{
lean_object* v_size_4267_; uint8_t v_interpreted_4268_; 
v_size_4267_ = lean_ctor_get(v___y_4256_, 6);
lean_inc(v_size_4267_);
v_interpreted_4268_ = lean_ctor_get_uint8(v___y_4256_, sizeof(void*)*12 + 1);
v___y_4228_ = v___y_4248_;
v___y_4229_ = v___y_4249_;
v___y_4230_ = v___y_4250_;
v___y_4231_ = v___y_4251_;
v___y_4232_ = v___y_4252_;
v___y_4233_ = v___y_4253_;
v___y_4234_ = v___y_4254_;
v___y_4235_ = v___y_4256_;
v_size_4236_ = v_size_4267_;
v_interpreted_4237_ = v_interpreted_4268_;
v_ctor_4238_ = v_ctor_4266_;
v___y_4239_ = v___y_4257_;
v___y_4240_ = v___y_4258_;
v___y_4241_ = v___y_4259_;
v___y_4242_ = v___y_4260_;
v___y_4243_ = v___y_4262_;
v___y_4244_ = v___y_4261_;
goto v___jp_4227_;
}
}
}
v___jp_4269_:
{
uint8_t v_interpreted_4284_; 
v_interpreted_4284_ = lean_ctor_get_uint8(v___y_4270_, sizeof(void*)*12 + 1);
if (v_interpreted_4284_ == 0)
{
uint8_t v_ctor_4285_; 
v_ctor_4285_ = lean_ctor_get_uint8(v___y_4270_, sizeof(void*)*12 + 2);
v___y_4248_ = v___y_4276_;
v___y_4249_ = v___y_4277_;
v___y_4250_ = v___y_4282_;
v___y_4251_ = v___y_4281_;
v___y_4252_ = v___y_4280_;
v___y_4253_ = v___y_4274_;
v___y_4254_ = v___y_4270_;
v_ctor_4255_ = v_ctor_4285_;
v___y_4256_ = v___y_4271_;
v___y_4257_ = v_valueInconsistency_4272_;
v___y_4258_ = v___y_4283_;
v___y_4259_ = v_trueEqFalse_4273_;
v___y_4260_ = v___y_4275_;
v___y_4261_ = v___y_4278_;
v___y_4262_ = v___y_4279_;
goto v___jp_4247_;
}
else
{
uint8_t v_interpreted_4286_; 
v_interpreted_4286_ = lean_ctor_get_uint8(v___y_4271_, sizeof(void*)*12 + 1);
if (v_interpreted_4286_ == 0)
{
v___y_4196_ = v___y_4276_;
v___y_4197_ = v___y_4277_;
v___y_4198_ = v___y_4282_;
v___y_4199_ = v___y_4281_;
v___y_4200_ = v___y_4280_;
v___y_4201_ = v___y_4274_;
v___y_4202_ = v___y_4270_;
v___y_4203_ = v___y_4271_;
v___y_4204_ = v_valueInconsistency_4272_;
v___y_4205_ = v___y_4283_;
v___y_4206_ = v_trueEqFalse_4273_;
v___y_4207_ = v___y_4275_;
v___y_4208_ = v___y_4278_;
v___y_4209_ = v___y_4279_;
goto v___jp_4195_;
}
else
{
uint8_t v_ctor_4287_; 
v_ctor_4287_ = lean_ctor_get_uint8(v___y_4270_, sizeof(void*)*12 + 2);
v___y_4248_ = v___y_4276_;
v___y_4249_ = v___y_4277_;
v___y_4250_ = v___y_4282_;
v___y_4251_ = v___y_4281_;
v___y_4252_ = v___y_4280_;
v___y_4253_ = v___y_4274_;
v___y_4254_ = v___y_4270_;
v_ctor_4255_ = v_ctor_4287_;
v___y_4256_ = v___y_4271_;
v___y_4257_ = v_valueInconsistency_4272_;
v___y_4258_ = v___y_4283_;
v___y_4259_ = v_trueEqFalse_4273_;
v___y_4260_ = v___y_4275_;
v___y_4261_ = v___y_4278_;
v___y_4262_ = v___y_4279_;
goto v___jp_4247_;
}
}
}
v___jp_4288_:
{
lean_object* v___x_4301_; 
v___x_4301_ = l_Lean_Meta_Grind_markAsInconsistent___redArg(v___y_4292_, v___y_4291_, v___y_4289_, v___y_4296_, v___y_4298_);
if (lean_obj_tag(v___x_4301_) == 0)
{
lean_dec_ref_known(v___x_4301_, 1);
v___y_4270_ = v___y_4294_;
v___y_4271_ = v___y_4295_;
v_valueInconsistency_4272_ = v___x_4079_;
v_trueEqFalse_4273_ = v___x_4084_;
v___y_4274_ = v___y_4292_;
v___y_4275_ = v___y_4293_;
v___y_4276_ = v___y_4290_;
v___y_4277_ = v___y_4300_;
v___y_4278_ = v___y_4299_;
v___y_4279_ = v___y_4297_;
v___y_4280_ = v___y_4291_;
v___y_4281_ = v___y_4289_;
v___y_4282_ = v___y_4296_;
v___y_4283_ = v___y_4298_;
goto v___jp_4269_;
}
else
{
lean_dec_ref(v___y_4295_);
lean_dec_ref(v___y_4294_);
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
return v___x_4301_;
}
}
v___jp_4302_:
{
lean_object* v___x_4317_; 
v___x_4317_ = l_Lean_Meta_Grind_hasSameType(v___y_4304_, v___y_4310_, v___y_4306_, v___y_4303_, v___y_4312_, v___y_4314_);
if (lean_obj_tag(v___x_4317_) == 0)
{
lean_object* v_a_4318_; uint8_t v___x_4319_; 
v_a_4318_ = lean_ctor_get(v___x_4317_, 0);
lean_inc(v_a_4318_);
lean_dec_ref_known(v___x_4317_, 1);
v___x_4319_ = lean_unbox(v_a_4318_);
lean_dec(v_a_4318_);
if (v___x_4319_ == 0)
{
v___y_4270_ = v___y_4309_;
v___y_4271_ = v___y_4311_;
v_valueInconsistency_4272_ = v___x_4079_;
v_trueEqFalse_4273_ = v___x_4079_;
v___y_4274_ = v___y_4307_;
v___y_4275_ = v___y_4308_;
v___y_4276_ = v___y_4305_;
v___y_4277_ = v___y_4316_;
v___y_4278_ = v___y_4315_;
v___y_4279_ = v___y_4313_;
v___y_4280_ = v___y_4306_;
v___y_4281_ = v___y_4303_;
v___y_4282_ = v___y_4312_;
v___y_4283_ = v___y_4314_;
goto v___jp_4269_;
}
else
{
v___y_4270_ = v___y_4309_;
v___y_4271_ = v___y_4311_;
v_valueInconsistency_4272_ = v___x_4084_;
v_trueEqFalse_4273_ = v___x_4079_;
v___y_4274_ = v___y_4307_;
v___y_4275_ = v___y_4308_;
v___y_4276_ = v___y_4305_;
v___y_4277_ = v___y_4316_;
v___y_4278_ = v___y_4315_;
v___y_4279_ = v___y_4313_;
v___y_4280_ = v___y_4306_;
v___y_4281_ = v___y_4303_;
v___y_4282_ = v___y_4312_;
v___y_4283_ = v___y_4314_;
goto v___jp_4269_;
}
}
else
{
lean_object* v_a_4320_; lean_object* v___x_4322_; uint8_t v_isShared_4323_; uint8_t v_isSharedCheck_4327_; 
lean_dec_ref(v___y_4311_);
lean_dec_ref(v___y_4309_);
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
v_a_4320_ = lean_ctor_get(v___x_4317_, 0);
v_isSharedCheck_4327_ = !lean_is_exclusive(v___x_4317_);
if (v_isSharedCheck_4327_ == 0)
{
v___x_4322_ = v___x_4317_;
v_isShared_4323_ = v_isSharedCheck_4327_;
goto v_resetjp_4321_;
}
else
{
lean_inc(v_a_4320_);
lean_dec(v___x_4317_);
v___x_4322_ = lean_box(0);
v_isShared_4323_ = v_isSharedCheck_4327_;
goto v_resetjp_4321_;
}
v_resetjp_4321_:
{
lean_object* v___x_4325_; 
if (v_isShared_4323_ == 0)
{
v___x_4325_ = v___x_4322_;
goto v_reusejp_4324_;
}
else
{
lean_object* v_reuseFailAlloc_4326_; 
v_reuseFailAlloc_4326_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4326_, 0, v_a_4320_);
v___x_4325_ = v_reuseFailAlloc_4326_;
goto v_reusejp_4324_;
}
v_reusejp_4324_:
{
return v___x_4325_;
}
}
}
}
v___jp_4328_:
{
lean_object* v___x_4339_; lean_object* v___x_4340_; 
v___x_4339_ = lean_st_ref_get(v___y_4329_);
lean_inc_ref(v_root_4075_);
v___x_4340_ = l_Lean_Meta_Grind_Goal_getENode(v___x_4339_, v_root_4075_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_);
lean_dec(v___x_4339_);
if (lean_obj_tag(v___x_4340_) == 0)
{
lean_object* v_a_4341_; lean_object* v___x_4342_; lean_object* v___x_4343_; 
v_a_4341_ = lean_ctor_get(v___x_4340_, 0);
lean_inc(v_a_4341_);
lean_dec_ref_known(v___x_4340_, 1);
v___x_4342_ = lean_st_ref_get(v___y_4329_);
lean_inc_ref(v_root_4076_);
v___x_4343_ = l_Lean_Meta_Grind_Goal_getENode(v___x_4342_, v_root_4076_, v___y_4335_, v___y_4336_, v___y_4337_, v___y_4338_);
lean_dec(v___x_4342_);
if (lean_obj_tag(v___x_4343_) == 0)
{
uint8_t v_interpreted_4344_; 
v_interpreted_4344_ = lean_ctor_get_uint8(v_a_4341_, sizeof(void*)*12 + 1);
if (v_interpreted_4344_ == 0)
{
lean_object* v_a_4345_; uint8_t v_ctor_4346_; 
v_a_4345_ = lean_ctor_get(v___x_4343_, 0);
lean_inc(v_a_4345_);
lean_dec_ref_known(v___x_4343_, 1);
v_ctor_4346_ = lean_ctor_get_uint8(v_a_4341_, sizeof(void*)*12 + 2);
v___y_4248_ = v___y_4331_;
v___y_4249_ = v___y_4332_;
v___y_4250_ = v___y_4337_;
v___y_4251_ = v___y_4336_;
v___y_4252_ = v___y_4335_;
v___y_4253_ = v___y_4329_;
v___y_4254_ = v_a_4341_;
v_ctor_4255_ = v_ctor_4346_;
v___y_4256_ = v_a_4345_;
v___y_4257_ = v___x_4079_;
v___y_4258_ = v___y_4338_;
v___y_4259_ = v___x_4079_;
v___y_4260_ = v___y_4330_;
v___y_4261_ = v___y_4333_;
v___y_4262_ = v___y_4334_;
goto v___jp_4247_;
}
else
{
lean_object* v_a_4347_; uint8_t v_interpreted_4348_; 
v_a_4347_ = lean_ctor_get(v___x_4343_, 0);
lean_inc(v_a_4347_);
lean_dec_ref_known(v___x_4343_, 1);
v_interpreted_4348_ = lean_ctor_get_uint8(v_a_4347_, sizeof(void*)*12 + 1);
if (v_interpreted_4348_ == 0)
{
v___y_4196_ = v___y_4331_;
v___y_4197_ = v___y_4332_;
v___y_4198_ = v___y_4337_;
v___y_4199_ = v___y_4336_;
v___y_4200_ = v___y_4335_;
v___y_4201_ = v___y_4329_;
v___y_4202_ = v_a_4341_;
v___y_4203_ = v_a_4347_;
v___y_4204_ = v___x_4079_;
v___y_4205_ = v___y_4338_;
v___y_4206_ = v___x_4079_;
v___y_4207_ = v___y_4330_;
v___y_4208_ = v___y_4333_;
v___y_4209_ = v___y_4334_;
goto v___jp_4195_;
}
else
{
lean_object* v_self_4349_; uint8_t v_ctor_4350_; uint8_t v_heqProofs_4351_; lean_object* v_self_4352_; uint8_t v_heqProofs_4353_; uint8_t v___x_4354_; 
v_self_4349_ = lean_ctor_get(v_a_4341_, 0);
v_ctor_4350_ = lean_ctor_get_uint8(v_a_4341_, sizeof(void*)*12 + 2);
v_heqProofs_4351_ = lean_ctor_get_uint8(v_a_4341_, sizeof(void*)*12 + 4);
v_self_4352_ = lean_ctor_get(v_a_4347_, 0);
v_heqProofs_4353_ = lean_ctor_get_uint8(v_a_4347_, sizeof(void*)*12 + 4);
v___x_4354_ = l_Lean_Expr_isTrue(v_root_4075_);
if (v___x_4354_ == 0)
{
uint8_t v___x_4355_; 
v___x_4355_ = l_Lean_Expr_isTrue(v_root_4076_);
if (v___x_4355_ == 0)
{
if (v_isHEq_4054_ == 0)
{
if (v_heqProofs_4351_ == 0)
{
if (v_heqProofs_4353_ == 0)
{
v___y_4248_ = v___y_4331_;
v___y_4249_ = v___y_4332_;
v___y_4250_ = v___y_4337_;
v___y_4251_ = v___y_4336_;
v___y_4252_ = v___y_4335_;
v___y_4253_ = v___y_4329_;
v___y_4254_ = v_a_4341_;
v_ctor_4255_ = v_ctor_4350_;
v___y_4256_ = v_a_4347_;
v___y_4257_ = v___x_4084_;
v___y_4258_ = v___y_4338_;
v___y_4259_ = v___x_4079_;
v___y_4260_ = v___y_4330_;
v___y_4261_ = v___y_4333_;
v___y_4262_ = v___y_4334_;
goto v___jp_4247_;
}
else
{
lean_inc_ref(v_self_4352_);
lean_inc_ref(v_self_4349_);
v___y_4303_ = v___y_4336_;
v___y_4304_ = v_self_4349_;
v___y_4305_ = v___y_4331_;
v___y_4306_ = v___y_4335_;
v___y_4307_ = v___y_4329_;
v___y_4308_ = v___y_4330_;
v___y_4309_ = v_a_4341_;
v___y_4310_ = v_self_4352_;
v___y_4311_ = v_a_4347_;
v___y_4312_ = v___y_4337_;
v___y_4313_ = v___y_4334_;
v___y_4314_ = v___y_4338_;
v___y_4315_ = v___y_4333_;
v___y_4316_ = v___y_4332_;
goto v___jp_4302_;
}
}
else
{
lean_inc_ref(v_self_4352_);
lean_inc_ref(v_self_4349_);
v___y_4303_ = v___y_4336_;
v___y_4304_ = v_self_4349_;
v___y_4305_ = v___y_4331_;
v___y_4306_ = v___y_4335_;
v___y_4307_ = v___y_4329_;
v___y_4308_ = v___y_4330_;
v___y_4309_ = v_a_4341_;
v___y_4310_ = v_self_4352_;
v___y_4311_ = v_a_4347_;
v___y_4312_ = v___y_4337_;
v___y_4313_ = v___y_4334_;
v___y_4314_ = v___y_4338_;
v___y_4315_ = v___y_4333_;
v___y_4316_ = v___y_4332_;
goto v___jp_4302_;
}
}
else
{
lean_inc_ref(v_self_4352_);
lean_inc_ref(v_self_4349_);
v___y_4303_ = v___y_4336_;
v___y_4304_ = v_self_4349_;
v___y_4305_ = v___y_4331_;
v___y_4306_ = v___y_4335_;
v___y_4307_ = v___y_4329_;
v___y_4308_ = v___y_4330_;
v___y_4309_ = v_a_4341_;
v___y_4310_ = v_self_4352_;
v___y_4311_ = v_a_4347_;
v___y_4312_ = v___y_4337_;
v___y_4313_ = v___y_4334_;
v___y_4314_ = v___y_4338_;
v___y_4315_ = v___y_4333_;
v___y_4316_ = v___y_4332_;
goto v___jp_4302_;
}
}
else
{
v___y_4289_ = v___y_4336_;
v___y_4290_ = v___y_4331_;
v___y_4291_ = v___y_4335_;
v___y_4292_ = v___y_4329_;
v___y_4293_ = v___y_4330_;
v___y_4294_ = v_a_4341_;
v___y_4295_ = v_a_4347_;
v___y_4296_ = v___y_4337_;
v___y_4297_ = v___y_4334_;
v___y_4298_ = v___y_4338_;
v___y_4299_ = v___y_4333_;
v___y_4300_ = v___y_4332_;
goto v___jp_4288_;
}
}
else
{
v___y_4289_ = v___y_4336_;
v___y_4290_ = v___y_4331_;
v___y_4291_ = v___y_4335_;
v___y_4292_ = v___y_4329_;
v___y_4293_ = v___y_4330_;
v___y_4294_ = v_a_4341_;
v___y_4295_ = v_a_4347_;
v___y_4296_ = v___y_4337_;
v___y_4297_ = v___y_4334_;
v___y_4298_ = v___y_4338_;
v___y_4299_ = v___y_4333_;
v___y_4300_ = v___y_4332_;
goto v___jp_4288_;
}
}
}
}
else
{
lean_object* v_a_4356_; lean_object* v___x_4358_; uint8_t v_isShared_4359_; uint8_t v_isSharedCheck_4363_; 
lean_dec(v_a_4341_);
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
v_a_4356_ = lean_ctor_get(v___x_4343_, 0);
v_isSharedCheck_4363_ = !lean_is_exclusive(v___x_4343_);
if (v_isSharedCheck_4363_ == 0)
{
v___x_4358_ = v___x_4343_;
v_isShared_4359_ = v_isSharedCheck_4363_;
goto v_resetjp_4357_;
}
else
{
lean_inc(v_a_4356_);
lean_dec(v___x_4343_);
v___x_4358_ = lean_box(0);
v_isShared_4359_ = v_isSharedCheck_4363_;
goto v_resetjp_4357_;
}
v_resetjp_4357_:
{
lean_object* v___x_4361_; 
if (v_isShared_4359_ == 0)
{
v___x_4361_ = v___x_4358_;
goto v_reusejp_4360_;
}
else
{
lean_object* v_reuseFailAlloc_4362_; 
v_reuseFailAlloc_4362_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4362_, 0, v_a_4356_);
v___x_4361_ = v_reuseFailAlloc_4362_;
goto v_reusejp_4360_;
}
v_reusejp_4360_:
{
return v___x_4361_;
}
}
}
}
else
{
lean_object* v_a_4364_; lean_object* v___x_4366_; uint8_t v_isShared_4367_; uint8_t v_isSharedCheck_4371_; 
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
v_a_4364_ = lean_ctor_get(v___x_4340_, 0);
v_isSharedCheck_4371_ = !lean_is_exclusive(v___x_4340_);
if (v_isSharedCheck_4371_ == 0)
{
v___x_4366_ = v___x_4340_;
v_isShared_4367_ = v_isSharedCheck_4371_;
goto v_resetjp_4365_;
}
else
{
lean_inc(v_a_4364_);
lean_dec(v___x_4340_);
v___x_4366_ = lean_box(0);
v_isShared_4367_ = v_isSharedCheck_4371_;
goto v_resetjp_4365_;
}
v_resetjp_4365_:
{
lean_object* v___x_4369_; 
if (v_isShared_4367_ == 0)
{
v___x_4369_ = v___x_4366_;
goto v_reusejp_4368_;
}
else
{
lean_object* v_reuseFailAlloc_4370_; 
v_reuseFailAlloc_4370_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4370_, 0, v_a_4364_);
v___x_4369_ = v_reuseFailAlloc_4370_;
goto v_reusejp_4368_;
}
v_reusejp_4368_:
{
return v___x_4369_;
}
}
}
}
}
else
{
lean_object* v_toCold_4410_; lean_object* v_options_4411_; uint8_t v_hasTrace_4412_; 
lean_dec(v_a_4074_);
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
v_toCold_4410_ = lean_ctor_get(v_a_4063_, 0);
v_options_4411_ = lean_ctor_get(v_toCold_4410_, 2);
v_hasTrace_4412_ = lean_ctor_get_uint8(v_options_4411_, sizeof(void*)*1);
if (v_hasTrace_4412_ == 0)
{
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
goto v___jp_4066_;
}
else
{
lean_object* v_inheritedTraceOptions_4413_; lean_object* v___x_4414_; lean_object* v___x_4415_; uint8_t v___x_4416_; 
v_inheritedTraceOptions_4413_ = lean_ctor_get(v_toCold_4410_, 11);
v___x_4414_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__0));
v___x_4415_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_go___closed__1);
v___x_4416_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4413_, v_options_4411_, v___x_4415_);
if (v___x_4416_ == 0)
{
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
goto v___jp_4066_;
}
else
{
lean_object* v___x_4417_; 
v___x_4417_ = l_Lean_Meta_Grind_updateLastTag(v_a_4055_, v_a_4056_, v_a_4057_, v_a_4058_, v_a_4059_, v_a_4060_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
if (lean_obj_tag(v___x_4417_) == 0)
{
lean_object* v___x_4418_; 
lean_dec_ref_known(v___x_4417_, 1);
v___x_4418_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_lhs_4051_, v_a_4055_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
if (lean_obj_tag(v___x_4418_) == 0)
{
lean_object* v_a_4419_; lean_object* v___x_4420_; 
v_a_4419_ = lean_ctor_get(v___x_4418_, 0);
lean_inc(v_a_4419_);
lean_dec_ref_known(v___x_4418_, 1);
v___x_4420_ = l_Lean_Meta_Grind_ppENodeRef___redArg(v_rhs_4052_, v_a_4055_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
if (lean_obj_tag(v___x_4420_) == 0)
{
lean_object* v_a_4421_; lean_object* v___x_4422_; lean_object* v___x_4423_; lean_object* v___x_4424_; lean_object* v___x_4425_; lean_object* v___x_4426_; lean_object* v___x_4427_; 
v_a_4421_ = lean_ctor_get(v___x_4420_, 0);
lean_inc(v_a_4421_);
lean_dec_ref_known(v___x_4420_, 1);
v___x_4422_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__6);
v___x_4423_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4423_, 0, v_a_4419_);
lean_ctor_set(v___x_4423_, 1, v___x_4422_);
v___x_4424_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4424_, 0, v___x_4423_);
lean_ctor_set(v___x_4424_, 1, v_a_4421_);
v___x_4425_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___closed__8);
v___x_4426_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_4426_, 0, v___x_4424_);
lean_ctor_set(v___x_4426_, 1, v___x_4425_);
v___x_4427_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_4414_, v___x_4426_, v_a_4061_, v_a_4062_, v_a_4063_, v_a_4064_);
if (lean_obj_tag(v___x_4427_) == 0)
{
lean_dec_ref_known(v___x_4427_, 1);
goto v___jp_4066_;
}
else
{
return v___x_4427_;
}
}
else
{
lean_object* v_a_4428_; lean_object* v___x_4430_; uint8_t v_isShared_4431_; uint8_t v_isSharedCheck_4435_; 
lean_dec(v_a_4419_);
v_a_4428_ = lean_ctor_get(v___x_4420_, 0);
v_isSharedCheck_4435_ = !lean_is_exclusive(v___x_4420_);
if (v_isSharedCheck_4435_ == 0)
{
v___x_4430_ = v___x_4420_;
v_isShared_4431_ = v_isSharedCheck_4435_;
goto v_resetjp_4429_;
}
else
{
lean_inc(v_a_4428_);
lean_dec(v___x_4420_);
v___x_4430_ = lean_box(0);
v_isShared_4431_ = v_isSharedCheck_4435_;
goto v_resetjp_4429_;
}
v_resetjp_4429_:
{
lean_object* v___x_4433_; 
if (v_isShared_4431_ == 0)
{
v___x_4433_ = v___x_4430_;
goto v_reusejp_4432_;
}
else
{
lean_object* v_reuseFailAlloc_4434_; 
v_reuseFailAlloc_4434_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4434_, 0, v_a_4428_);
v___x_4433_ = v_reuseFailAlloc_4434_;
goto v_reusejp_4432_;
}
v_reusejp_4432_:
{
return v___x_4433_;
}
}
}
}
else
{
lean_object* v_a_4436_; lean_object* v___x_4438_; uint8_t v_isShared_4439_; uint8_t v_isSharedCheck_4443_; 
lean_dec_ref(v_rhs_4052_);
v_a_4436_ = lean_ctor_get(v___x_4418_, 0);
v_isSharedCheck_4443_ = !lean_is_exclusive(v___x_4418_);
if (v_isSharedCheck_4443_ == 0)
{
v___x_4438_ = v___x_4418_;
v_isShared_4439_ = v_isSharedCheck_4443_;
goto v_resetjp_4437_;
}
else
{
lean_inc(v_a_4436_);
lean_dec(v___x_4418_);
v___x_4438_ = lean_box(0);
v_isShared_4439_ = v_isSharedCheck_4443_;
goto v_resetjp_4437_;
}
v_resetjp_4437_:
{
lean_object* v___x_4441_; 
if (v_isShared_4439_ == 0)
{
v___x_4441_ = v___x_4438_;
goto v_reusejp_4440_;
}
else
{
lean_object* v_reuseFailAlloc_4442_; 
v_reuseFailAlloc_4442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4442_, 0, v_a_4436_);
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
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
return v___x_4417_;
}
}
}
}
}
else
{
lean_object* v_a_4444_; lean_object* v___x_4446_; uint8_t v_isShared_4447_; uint8_t v_isSharedCheck_4451_; 
lean_dec(v_a_4071_);
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
v_a_4444_ = lean_ctor_get(v___x_4073_, 0);
v_isSharedCheck_4451_ = !lean_is_exclusive(v___x_4073_);
if (v_isSharedCheck_4451_ == 0)
{
v___x_4446_ = v___x_4073_;
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
else
{
lean_inc(v_a_4444_);
lean_dec(v___x_4073_);
v___x_4446_ = lean_box(0);
v_isShared_4447_ = v_isSharedCheck_4451_;
goto v_resetjp_4445_;
}
v_resetjp_4445_:
{
lean_object* v___x_4449_; 
if (v_isShared_4447_ == 0)
{
v___x_4449_ = v___x_4446_;
goto v_reusejp_4448_;
}
else
{
lean_object* v_reuseFailAlloc_4450_; 
v_reuseFailAlloc_4450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4450_, 0, v_a_4444_);
v___x_4449_ = v_reuseFailAlloc_4450_;
goto v_reusejp_4448_;
}
v_reusejp_4448_:
{
return v___x_4449_;
}
}
}
}
else
{
lean_object* v_a_4452_; lean_object* v___x_4454_; uint8_t v_isShared_4455_; uint8_t v_isSharedCheck_4459_; 
lean_dec_ref(v_proof_4053_);
lean_dec_ref(v_rhs_4052_);
lean_dec_ref(v_lhs_4051_);
v_a_4452_ = lean_ctor_get(v___x_4070_, 0);
v_isSharedCheck_4459_ = !lean_is_exclusive(v___x_4070_);
if (v_isSharedCheck_4459_ == 0)
{
v___x_4454_ = v___x_4070_;
v_isShared_4455_ = v_isSharedCheck_4459_;
goto v_resetjp_4453_;
}
else
{
lean_inc(v_a_4452_);
lean_dec(v___x_4070_);
v___x_4454_ = lean_box(0);
v_isShared_4455_ = v_isSharedCheck_4459_;
goto v_resetjp_4453_;
}
v_resetjp_4453_:
{
lean_object* v___x_4457_; 
if (v_isShared_4455_ == 0)
{
v___x_4457_ = v___x_4454_;
goto v_reusejp_4456_;
}
else
{
lean_object* v_reuseFailAlloc_4458_; 
v_reuseFailAlloc_4458_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4458_, 0, v_a_4452_);
v___x_4457_ = v_reuseFailAlloc_4458_;
goto v_reusejp_4456_;
}
v_reusejp_4456_:
{
return v___x_4457_;
}
}
}
v___jp_4066_:
{
lean_object* v___x_4067_; lean_object* v___x_4068_; 
v___x_4067_ = lean_box(0);
v___x_4068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4068_, 0, v___x_4067_);
return v___x_4068_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep___boxed(lean_object* v_lhs_4460_, lean_object* v_rhs_4461_, lean_object* v_proof_4462_, lean_object* v_isHEq_4463_, lean_object* v_a_4464_, lean_object* v_a_4465_, lean_object* v_a_4466_, lean_object* v_a_4467_, lean_object* v_a_4468_, lean_object* v_a_4469_, lean_object* v_a_4470_, lean_object* v_a_4471_, lean_object* v_a_4472_, lean_object* v_a_4473_, lean_object* v_a_4474_){
_start:
{
uint8_t v_isHEq_boxed_4475_; lean_object* v_res_4476_; 
v_isHEq_boxed_4475_ = lean_unbox(v_isHEq_4463_);
v_res_4476_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_4460_, v_rhs_4461_, v_proof_4462_, v_isHEq_boxed_4475_, v_a_4464_, v_a_4465_, v_a_4466_, v_a_4467_, v_a_4468_, v_a_4469_, v_a_4470_, v_a_4471_, v_a_4472_, v_a_4473_);
lean_dec(v_a_4473_);
lean_dec_ref(v_a_4472_);
lean_dec(v_a_4471_);
lean_dec_ref(v_a_4470_);
lean_dec(v_a_4469_);
lean_dec_ref(v_a_4468_);
lean_dec(v_a_4467_);
lean_dec_ref(v_a_4466_);
lean_dec(v_a_4465_);
lean_dec(v_a_4464_);
return v_res_4476_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(lean_object* v_a_4479_){
_start:
{
lean_object* v___x_4481_; lean_object* v_toGoalState_4482_; lean_object* v_mvarId_4483_; lean_object* v___x_4485_; uint8_t v_isShared_4486_; uint8_t v_isSharedCheck_4525_; 
v___x_4481_ = lean_st_ref_take(v_a_4479_);
v_toGoalState_4482_ = lean_ctor_get(v___x_4481_, 0);
v_mvarId_4483_ = lean_ctor_get(v___x_4481_, 1);
v_isSharedCheck_4525_ = !lean_is_exclusive(v___x_4481_);
if (v_isSharedCheck_4525_ == 0)
{
v___x_4485_ = v___x_4481_;
v_isShared_4486_ = v_isSharedCheck_4525_;
goto v_resetjp_4484_;
}
else
{
lean_inc(v_mvarId_4483_);
lean_inc(v_toGoalState_4482_);
lean_dec(v___x_4481_);
v___x_4485_ = lean_box(0);
v_isShared_4486_ = v_isSharedCheck_4525_;
goto v_resetjp_4484_;
}
v_resetjp_4484_:
{
lean_object* v_nextDeclIdx_4487_; lean_object* v_enodeMap_4488_; lean_object* v_exprs_4489_; lean_object* v_parents_4490_; lean_object* v_congrTable_4491_; lean_object* v_appMap_4492_; lean_object* v_indicesFound_4493_; lean_object* v_internalizing_4494_; uint8_t v_inconsistent_4495_; lean_object* v_nextIdx_4496_; lean_object* v_newRawFacts_4497_; lean_object* v_facts_4498_; lean_object* v_extThms_4499_; lean_object* v_numExtInstances_4500_; lean_object* v_ematch_4501_; lean_object* v_inj_4502_; lean_object* v_split_4503_; lean_object* v_clean_4504_; lean_object* v_sstates_4505_; lean_object* v_goalStack_4506_; uint64_t v_introBase_4507_; lean_object* v_numIntros_4508_; lean_object* v_relevance_4509_; lean_object* v___x_4511_; uint8_t v_isShared_4512_; uint8_t v_isSharedCheck_4523_; 
v_nextDeclIdx_4487_ = lean_ctor_get(v_toGoalState_4482_, 0);
v_enodeMap_4488_ = lean_ctor_get(v_toGoalState_4482_, 1);
v_exprs_4489_ = lean_ctor_get(v_toGoalState_4482_, 2);
v_parents_4490_ = lean_ctor_get(v_toGoalState_4482_, 3);
v_congrTable_4491_ = lean_ctor_get(v_toGoalState_4482_, 4);
v_appMap_4492_ = lean_ctor_get(v_toGoalState_4482_, 5);
v_indicesFound_4493_ = lean_ctor_get(v_toGoalState_4482_, 6);
v_internalizing_4494_ = lean_ctor_get(v_toGoalState_4482_, 8);
v_inconsistent_4495_ = lean_ctor_get_uint8(v_toGoalState_4482_, sizeof(void*)*22 + 8);
v_nextIdx_4496_ = lean_ctor_get(v_toGoalState_4482_, 9);
v_newRawFacts_4497_ = lean_ctor_get(v_toGoalState_4482_, 10);
v_facts_4498_ = lean_ctor_get(v_toGoalState_4482_, 11);
v_extThms_4499_ = lean_ctor_get(v_toGoalState_4482_, 12);
v_numExtInstances_4500_ = lean_ctor_get(v_toGoalState_4482_, 13);
v_ematch_4501_ = lean_ctor_get(v_toGoalState_4482_, 14);
v_inj_4502_ = lean_ctor_get(v_toGoalState_4482_, 15);
v_split_4503_ = lean_ctor_get(v_toGoalState_4482_, 16);
v_clean_4504_ = lean_ctor_get(v_toGoalState_4482_, 17);
v_sstates_4505_ = lean_ctor_get(v_toGoalState_4482_, 18);
v_goalStack_4506_ = lean_ctor_get(v_toGoalState_4482_, 19);
v_introBase_4507_ = lean_ctor_get_uint64(v_toGoalState_4482_, sizeof(void*)*22);
v_numIntros_4508_ = lean_ctor_get(v_toGoalState_4482_, 20);
v_relevance_4509_ = lean_ctor_get(v_toGoalState_4482_, 21);
v_isSharedCheck_4523_ = !lean_is_exclusive(v_toGoalState_4482_);
if (v_isSharedCheck_4523_ == 0)
{
lean_object* v_unused_4524_; 
v_unused_4524_ = lean_ctor_get(v_toGoalState_4482_, 7);
lean_dec(v_unused_4524_);
v___x_4511_ = v_toGoalState_4482_;
v_isShared_4512_ = v_isSharedCheck_4523_;
goto v_resetjp_4510_;
}
else
{
lean_inc(v_relevance_4509_);
lean_inc(v_numIntros_4508_);
lean_inc(v_goalStack_4506_);
lean_inc(v_sstates_4505_);
lean_inc(v_clean_4504_);
lean_inc(v_split_4503_);
lean_inc(v_inj_4502_);
lean_inc(v_ematch_4501_);
lean_inc(v_numExtInstances_4500_);
lean_inc(v_extThms_4499_);
lean_inc(v_facts_4498_);
lean_inc(v_newRawFacts_4497_);
lean_inc(v_nextIdx_4496_);
lean_inc(v_internalizing_4494_);
lean_inc(v_indicesFound_4493_);
lean_inc(v_appMap_4492_);
lean_inc(v_congrTable_4491_);
lean_inc(v_parents_4490_);
lean_inc(v_exprs_4489_);
lean_inc(v_enodeMap_4488_);
lean_inc(v_nextDeclIdx_4487_);
lean_dec(v_toGoalState_4482_);
v___x_4511_ = lean_box(0);
v_isShared_4512_ = v_isSharedCheck_4523_;
goto v_resetjp_4510_;
}
v_resetjp_4510_:
{
lean_object* v___x_4513_; lean_object* v___x_4514_; lean_object* v___x_4516_; 
v___x_4513_ = lean_box(0);
v___x_4514_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___closed__0));
if (v_isShared_4512_ == 0)
{
lean_ctor_set(v___x_4511_, 7, v___x_4514_);
v___x_4516_ = v___x_4511_;
goto v_reusejp_4515_;
}
else
{
lean_object* v_reuseFailAlloc_4522_; 
v_reuseFailAlloc_4522_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4522_, 0, v_nextDeclIdx_4487_);
lean_ctor_set(v_reuseFailAlloc_4522_, 1, v_enodeMap_4488_);
lean_ctor_set(v_reuseFailAlloc_4522_, 2, v_exprs_4489_);
lean_ctor_set(v_reuseFailAlloc_4522_, 3, v_parents_4490_);
lean_ctor_set(v_reuseFailAlloc_4522_, 4, v_congrTable_4491_);
lean_ctor_set(v_reuseFailAlloc_4522_, 5, v_appMap_4492_);
lean_ctor_set(v_reuseFailAlloc_4522_, 6, v_indicesFound_4493_);
lean_ctor_set(v_reuseFailAlloc_4522_, 7, v___x_4514_);
lean_ctor_set(v_reuseFailAlloc_4522_, 8, v_internalizing_4494_);
lean_ctor_set(v_reuseFailAlloc_4522_, 9, v_nextIdx_4496_);
lean_ctor_set(v_reuseFailAlloc_4522_, 10, v_newRawFacts_4497_);
lean_ctor_set(v_reuseFailAlloc_4522_, 11, v_facts_4498_);
lean_ctor_set(v_reuseFailAlloc_4522_, 12, v_extThms_4499_);
lean_ctor_set(v_reuseFailAlloc_4522_, 13, v_numExtInstances_4500_);
lean_ctor_set(v_reuseFailAlloc_4522_, 14, v_ematch_4501_);
lean_ctor_set(v_reuseFailAlloc_4522_, 15, v_inj_4502_);
lean_ctor_set(v_reuseFailAlloc_4522_, 16, v_split_4503_);
lean_ctor_set(v_reuseFailAlloc_4522_, 17, v_clean_4504_);
lean_ctor_set(v_reuseFailAlloc_4522_, 18, v_sstates_4505_);
lean_ctor_set(v_reuseFailAlloc_4522_, 19, v_goalStack_4506_);
lean_ctor_set(v_reuseFailAlloc_4522_, 20, v_numIntros_4508_);
lean_ctor_set(v_reuseFailAlloc_4522_, 21, v_relevance_4509_);
lean_ctor_set_uint8(v_reuseFailAlloc_4522_, sizeof(void*)*22 + 8, v_inconsistent_4495_);
lean_ctor_set_uint64(v_reuseFailAlloc_4522_, sizeof(void*)*22, v_introBase_4507_);
v___x_4516_ = v_reuseFailAlloc_4522_;
goto v_reusejp_4515_;
}
v_reusejp_4515_:
{
lean_object* v___x_4518_; 
if (v_isShared_4486_ == 0)
{
lean_ctor_set(v___x_4485_, 0, v___x_4516_);
v___x_4518_ = v___x_4485_;
goto v_reusejp_4517_;
}
else
{
lean_object* v_reuseFailAlloc_4521_; 
v_reuseFailAlloc_4521_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4521_, 0, v___x_4516_);
lean_ctor_set(v_reuseFailAlloc_4521_, 1, v_mvarId_4483_);
v___x_4518_ = v_reuseFailAlloc_4521_;
goto v_reusejp_4517_;
}
v_reusejp_4517_:
{
lean_object* v___x_4519_; lean_object* v___x_4520_; 
v___x_4519_ = lean_st_ref_put(v_a_4479_, v___x_4518_);
v___x_4520_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4520_, 0, v___x_4513_);
return v___x_4520_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg___boxed(lean_object* v_a_4526_, lean_object* v_a_4527_){
_start:
{
lean_object* v_res_4528_; 
v_res_4528_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v_a_4526_);
lean_dec(v_a_4526_);
return v_res_4528_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess(lean_object* v_a_4529_, lean_object* v_a_4530_, lean_object* v_a_4531_, lean_object* v_a_4532_, lean_object* v_a_4533_, lean_object* v_a_4534_, lean_object* v_a_4535_, lean_object* v_a_4536_, lean_object* v_a_4537_, lean_object* v_a_4538_){
_start:
{
lean_object* v___x_4540_; 
v___x_4540_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v_a_4529_);
return v___x_4540_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___boxed(lean_object* v_a_4541_, lean_object* v_a_4542_, lean_object* v_a_4543_, lean_object* v_a_4544_, lean_object* v_a_4545_, lean_object* v_a_4546_, lean_object* v_a_4547_, lean_object* v_a_4548_, lean_object* v_a_4549_, lean_object* v_a_4550_, lean_object* v_a_4551_){
_start:
{
lean_object* v_res_4552_; 
v_res_4552_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess(v_a_4541_, v_a_4542_, v_a_4543_, v_a_4544_, v_a_4545_, v_a_4546_, v_a_4547_, v_a_4548_, v_a_4549_, v_a_4550_);
lean_dec(v_a_4550_);
lean_dec_ref(v_a_4549_);
lean_dec(v_a_4548_);
lean_dec_ref(v_a_4547_);
lean_dec(v_a_4546_);
lean_dec_ref(v_a_4545_);
lean_dec(v_a_4544_);
lean_dec_ref(v_a_4543_);
lean_dec(v_a_4542_);
lean_dec(v_a_4541_);
return v_res_4552_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(lean_object* v_a_4553_){
_start:
{
lean_object* v___x_4555_; lean_object* v_toGoalState_4556_; lean_object* v_toProcess_4557_; lean_object* v___x_4558_; lean_object* v___x_4559_; lean_object* v___x_4560_; uint8_t v___x_4561_; 
v___x_4555_ = lean_st_ref_get(v_a_4553_);
v_toGoalState_4556_ = lean_ctor_get(v___x_4555_, 0);
lean_inc_ref(v_toGoalState_4556_);
lean_dec(v___x_4555_);
v_toProcess_4557_ = lean_ctor_get(v_toGoalState_4556_, 7);
lean_inc_ref(v_toProcess_4557_);
lean_dec_ref(v_toGoalState_4556_);
v___x_4558_ = lean_array_get_size(v_toProcess_4557_);
v___x_4559_ = lean_unsigned_to_nat(1u);
v___x_4560_ = lean_nat_sub(v___x_4558_, v___x_4559_);
v___x_4561_ = lean_nat_dec_lt(v___x_4560_, v___x_4558_);
if (v___x_4561_ == 0)
{
lean_object* v___x_4562_; lean_object* v___x_4563_; 
lean_dec(v___x_4560_);
lean_dec_ref(v_toProcess_4557_);
v___x_4562_ = lean_box(0);
v___x_4563_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4563_, 0, v___x_4562_);
return v___x_4563_;
}
else
{
lean_object* v___x_4564_; lean_object* v___x_4565_; lean_object* v___x_4566_; lean_object* v_toGoalState_4567_; lean_object* v_mvarId_4568_; lean_object* v___x_4570_; uint8_t v_isShared_4571_; uint8_t v_isSharedCheck_4609_; 
v___x_4564_ = lean_array_fget(v_toProcess_4557_, v___x_4560_);
lean_dec(v___x_4560_);
lean_dec_ref(v_toProcess_4557_);
v___x_4565_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4565_, 0, v___x_4564_);
v___x_4566_ = lean_st_ref_take(v_a_4553_);
v_toGoalState_4567_ = lean_ctor_get(v___x_4566_, 0);
v_mvarId_4568_ = lean_ctor_get(v___x_4566_, 1);
v_isSharedCheck_4609_ = !lean_is_exclusive(v___x_4566_);
if (v_isSharedCheck_4609_ == 0)
{
v___x_4570_ = v___x_4566_;
v_isShared_4571_ = v_isSharedCheck_4609_;
goto v_resetjp_4569_;
}
else
{
lean_inc(v_mvarId_4568_);
lean_inc(v_toGoalState_4567_);
lean_dec(v___x_4566_);
v___x_4570_ = lean_box(0);
v_isShared_4571_ = v_isSharedCheck_4609_;
goto v_resetjp_4569_;
}
v_resetjp_4569_:
{
lean_object* v_nextDeclIdx_4572_; lean_object* v_enodeMap_4573_; lean_object* v_exprs_4574_; lean_object* v_parents_4575_; lean_object* v_congrTable_4576_; lean_object* v_appMap_4577_; lean_object* v_indicesFound_4578_; lean_object* v_toProcess_4579_; lean_object* v_internalizing_4580_; uint8_t v_inconsistent_4581_; lean_object* v_nextIdx_4582_; lean_object* v_newRawFacts_4583_; lean_object* v_facts_4584_; lean_object* v_extThms_4585_; lean_object* v_numExtInstances_4586_; lean_object* v_ematch_4587_; lean_object* v_inj_4588_; lean_object* v_split_4589_; lean_object* v_clean_4590_; lean_object* v_sstates_4591_; lean_object* v_goalStack_4592_; uint64_t v_introBase_4593_; lean_object* v_numIntros_4594_; lean_object* v_relevance_4595_; lean_object* v___x_4597_; uint8_t v_isShared_4598_; uint8_t v_isSharedCheck_4608_; 
v_nextDeclIdx_4572_ = lean_ctor_get(v_toGoalState_4567_, 0);
v_enodeMap_4573_ = lean_ctor_get(v_toGoalState_4567_, 1);
v_exprs_4574_ = lean_ctor_get(v_toGoalState_4567_, 2);
v_parents_4575_ = lean_ctor_get(v_toGoalState_4567_, 3);
v_congrTable_4576_ = lean_ctor_get(v_toGoalState_4567_, 4);
v_appMap_4577_ = lean_ctor_get(v_toGoalState_4567_, 5);
v_indicesFound_4578_ = lean_ctor_get(v_toGoalState_4567_, 6);
v_toProcess_4579_ = lean_ctor_get(v_toGoalState_4567_, 7);
v_internalizing_4580_ = lean_ctor_get(v_toGoalState_4567_, 8);
v_inconsistent_4581_ = lean_ctor_get_uint8(v_toGoalState_4567_, sizeof(void*)*22 + 8);
v_nextIdx_4582_ = lean_ctor_get(v_toGoalState_4567_, 9);
v_newRawFacts_4583_ = lean_ctor_get(v_toGoalState_4567_, 10);
v_facts_4584_ = lean_ctor_get(v_toGoalState_4567_, 11);
v_extThms_4585_ = lean_ctor_get(v_toGoalState_4567_, 12);
v_numExtInstances_4586_ = lean_ctor_get(v_toGoalState_4567_, 13);
v_ematch_4587_ = lean_ctor_get(v_toGoalState_4567_, 14);
v_inj_4588_ = lean_ctor_get(v_toGoalState_4567_, 15);
v_split_4589_ = lean_ctor_get(v_toGoalState_4567_, 16);
v_clean_4590_ = lean_ctor_get(v_toGoalState_4567_, 17);
v_sstates_4591_ = lean_ctor_get(v_toGoalState_4567_, 18);
v_goalStack_4592_ = lean_ctor_get(v_toGoalState_4567_, 19);
v_introBase_4593_ = lean_ctor_get_uint64(v_toGoalState_4567_, sizeof(void*)*22);
v_numIntros_4594_ = lean_ctor_get(v_toGoalState_4567_, 20);
v_relevance_4595_ = lean_ctor_get(v_toGoalState_4567_, 21);
v_isSharedCheck_4608_ = !lean_is_exclusive(v_toGoalState_4567_);
if (v_isSharedCheck_4608_ == 0)
{
v___x_4597_ = v_toGoalState_4567_;
v_isShared_4598_ = v_isSharedCheck_4608_;
goto v_resetjp_4596_;
}
else
{
lean_inc(v_relevance_4595_);
lean_inc(v_numIntros_4594_);
lean_inc(v_goalStack_4592_);
lean_inc(v_sstates_4591_);
lean_inc(v_clean_4590_);
lean_inc(v_split_4589_);
lean_inc(v_inj_4588_);
lean_inc(v_ematch_4587_);
lean_inc(v_numExtInstances_4586_);
lean_inc(v_extThms_4585_);
lean_inc(v_facts_4584_);
lean_inc(v_newRawFacts_4583_);
lean_inc(v_nextIdx_4582_);
lean_inc(v_internalizing_4580_);
lean_inc(v_toProcess_4579_);
lean_inc(v_indicesFound_4578_);
lean_inc(v_appMap_4577_);
lean_inc(v_congrTable_4576_);
lean_inc(v_parents_4575_);
lean_inc(v_exprs_4574_);
lean_inc(v_enodeMap_4573_);
lean_inc(v_nextDeclIdx_4572_);
lean_dec(v_toGoalState_4567_);
v___x_4597_ = lean_box(0);
v_isShared_4598_ = v_isSharedCheck_4608_;
goto v_resetjp_4596_;
}
v_resetjp_4596_:
{
lean_object* v___x_4599_; lean_object* v___x_4601_; 
v___x_4599_ = lean_array_pop(v_toProcess_4579_);
if (v_isShared_4598_ == 0)
{
lean_ctor_set(v___x_4597_, 7, v___x_4599_);
v___x_4601_ = v___x_4597_;
goto v_reusejp_4600_;
}
else
{
lean_object* v_reuseFailAlloc_4607_; 
v_reuseFailAlloc_4607_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4607_, 0, v_nextDeclIdx_4572_);
lean_ctor_set(v_reuseFailAlloc_4607_, 1, v_enodeMap_4573_);
lean_ctor_set(v_reuseFailAlloc_4607_, 2, v_exprs_4574_);
lean_ctor_set(v_reuseFailAlloc_4607_, 3, v_parents_4575_);
lean_ctor_set(v_reuseFailAlloc_4607_, 4, v_congrTable_4576_);
lean_ctor_set(v_reuseFailAlloc_4607_, 5, v_appMap_4577_);
lean_ctor_set(v_reuseFailAlloc_4607_, 6, v_indicesFound_4578_);
lean_ctor_set(v_reuseFailAlloc_4607_, 7, v___x_4599_);
lean_ctor_set(v_reuseFailAlloc_4607_, 8, v_internalizing_4580_);
lean_ctor_set(v_reuseFailAlloc_4607_, 9, v_nextIdx_4582_);
lean_ctor_set(v_reuseFailAlloc_4607_, 10, v_newRawFacts_4583_);
lean_ctor_set(v_reuseFailAlloc_4607_, 11, v_facts_4584_);
lean_ctor_set(v_reuseFailAlloc_4607_, 12, v_extThms_4585_);
lean_ctor_set(v_reuseFailAlloc_4607_, 13, v_numExtInstances_4586_);
lean_ctor_set(v_reuseFailAlloc_4607_, 14, v_ematch_4587_);
lean_ctor_set(v_reuseFailAlloc_4607_, 15, v_inj_4588_);
lean_ctor_set(v_reuseFailAlloc_4607_, 16, v_split_4589_);
lean_ctor_set(v_reuseFailAlloc_4607_, 17, v_clean_4590_);
lean_ctor_set(v_reuseFailAlloc_4607_, 18, v_sstates_4591_);
lean_ctor_set(v_reuseFailAlloc_4607_, 19, v_goalStack_4592_);
lean_ctor_set(v_reuseFailAlloc_4607_, 20, v_numIntros_4594_);
lean_ctor_set(v_reuseFailAlloc_4607_, 21, v_relevance_4595_);
lean_ctor_set_uint8(v_reuseFailAlloc_4607_, sizeof(void*)*22 + 8, v_inconsistent_4581_);
lean_ctor_set_uint64(v_reuseFailAlloc_4607_, sizeof(void*)*22, v_introBase_4593_);
v___x_4601_ = v_reuseFailAlloc_4607_;
goto v_reusejp_4600_;
}
v_reusejp_4600_:
{
lean_object* v___x_4603_; 
if (v_isShared_4571_ == 0)
{
lean_ctor_set(v___x_4570_, 0, v___x_4601_);
v___x_4603_ = v___x_4570_;
goto v_reusejp_4602_;
}
else
{
lean_object* v_reuseFailAlloc_4606_; 
v_reuseFailAlloc_4606_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4606_, 0, v___x_4601_);
lean_ctor_set(v_reuseFailAlloc_4606_, 1, v_mvarId_4568_);
v___x_4603_ = v_reuseFailAlloc_4606_;
goto v_reusejp_4602_;
}
v_reusejp_4602_:
{
lean_object* v___x_4604_; lean_object* v___x_4605_; 
v___x_4604_ = lean_st_ref_put(v_a_4553_, v___x_4603_);
v___x_4605_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4605_, 0, v___x_4565_);
return v___x_4605_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg___boxed(lean_object* v_a_4610_, lean_object* v_a_4611_){
_start:
{
lean_object* v_res_4612_; 
v_res_4612_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v_a_4610_);
lean_dec(v_a_4610_);
return v_res_4612_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f(lean_object* v_a_4613_, lean_object* v_a_4614_, lean_object* v_a_4615_, lean_object* v_a_4616_, lean_object* v_a_4617_, lean_object* v_a_4618_, lean_object* v_a_4619_, lean_object* v_a_4620_, lean_object* v_a_4621_, lean_object* v_a_4622_){
_start:
{
lean_object* v___x_4624_; 
v___x_4624_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v_a_4613_);
return v___x_4624_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___boxed(lean_object* v_a_4625_, lean_object* v_a_4626_, lean_object* v_a_4627_, lean_object* v_a_4628_, lean_object* v_a_4629_, lean_object* v_a_4630_, lean_object* v_a_4631_, lean_object* v_a_4632_, lean_object* v_a_4633_, lean_object* v_a_4634_, lean_object* v_a_4635_){
_start:
{
lean_object* v_res_4636_; 
v_res_4636_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f(v_a_4625_, v_a_4626_, v_a_4627_, v_a_4628_, v_a_4629_, v_a_4630_, v_a_4631_, v_a_4632_, v_a_4633_, v_a_4634_);
lean_dec(v_a_4634_);
lean_dec_ref(v_a_4633_);
lean_dec(v_a_4632_);
lean_dec_ref(v_a_4631_);
lean_dec(v_a_4630_);
lean_dec_ref(v_a_4629_);
lean_dec(v_a_4628_);
lean_dec_ref(v_a_4627_);
lean_dec(v_a_4626_);
lean_dec(v_a_4625_);
return v_res_4636_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(lean_object* v_lhs_4637_, lean_object* v_rhs_4638_, lean_object* v_proof_4639_, uint8_t v_isHEq_4640_, lean_object* v_a_4641_, lean_object* v_a_4642_, lean_object* v_a_4643_, lean_object* v_a_4644_, lean_object* v_a_4645_, lean_object* v_a_4646_, lean_object* v_a_4647_, lean_object* v_a_4648_, lean_object* v_a_4649_, lean_object* v_a_4650_){
_start:
{
lean_object* v___x_4652_; 
v___x_4652_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_4637_, v_rhs_4638_, v_proof_4639_, v_isHEq_4640_, v_a_4641_, v_a_4642_, v_a_4643_, v_a_4644_, v_a_4645_, v_a_4646_, v_a_4647_, v_a_4648_, v_a_4649_, v_a_4650_);
if (lean_obj_tag(v___x_4652_) == 0)
{
lean_object* v___x_4653_; 
lean_dec_ref_known(v___x_4652_, 1);
v___x_4653_ = lean_grind_process_to_do(v_a_4641_, v_a_4642_, v_a_4643_, v_a_4644_, v_a_4645_, v_a_4646_, v_a_4647_, v_a_4648_, v_a_4649_, v_a_4650_);
return v___x_4653_;
}
else
{
return v___x_4652_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore___boxed(lean_object* v_lhs_4654_, lean_object* v_rhs_4655_, lean_object* v_proof_4656_, lean_object* v_isHEq_4657_, lean_object* v_a_4658_, lean_object* v_a_4659_, lean_object* v_a_4660_, lean_object* v_a_4661_, lean_object* v_a_4662_, lean_object* v_a_4663_, lean_object* v_a_4664_, lean_object* v_a_4665_, lean_object* v_a_4666_, lean_object* v_a_4667_, lean_object* v_a_4668_){
_start:
{
uint8_t v_isHEq_boxed_4669_; lean_object* v_res_4670_; 
v_isHEq_boxed_4669_ = lean_unbox(v_isHEq_4657_);
v_res_4670_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4654_, v_rhs_4655_, v_proof_4656_, v_isHEq_boxed_4669_, v_a_4658_, v_a_4659_, v_a_4660_, v_a_4661_, v_a_4662_, v_a_4663_, v_a_4664_, v_a_4665_, v_a_4666_, v_a_4667_);
lean_dec(v_a_4667_);
lean_dec_ref(v_a_4666_);
lean_dec(v_a_4665_);
lean_dec_ref(v_a_4664_);
lean_dec(v_a_4663_);
lean_dec_ref(v_a_4662_);
lean_dec(v_a_4661_);
lean_dec_ref(v_a_4660_);
lean_dec(v_a_4659_);
lean_dec(v_a_4658_);
return v_res_4670_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(lean_object* v_lhs_4671_, lean_object* v_rhs_4672_, lean_object* v_proof_4673_, lean_object* v_a_4674_, lean_object* v_a_4675_, lean_object* v_a_4676_, lean_object* v_a_4677_, lean_object* v_a_4678_, lean_object* v_a_4679_, lean_object* v_a_4680_, lean_object* v_a_4681_, lean_object* v_a_4682_, lean_object* v_a_4683_){
_start:
{
uint8_t v___x_4685_; lean_object* v___x_4686_; 
v___x_4685_ = 0;
v___x_4686_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4671_, v_rhs_4672_, v_proof_4673_, v___x_4685_, v_a_4674_, v_a_4675_, v_a_4676_, v_a_4677_, v_a_4678_, v_a_4679_, v_a_4680_, v_a_4681_, v_a_4682_, v_a_4683_);
return v___x_4686_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq___boxed(lean_object* v_lhs_4687_, lean_object* v_rhs_4688_, lean_object* v_proof_4689_, lean_object* v_a_4690_, lean_object* v_a_4691_, lean_object* v_a_4692_, lean_object* v_a_4693_, lean_object* v_a_4694_, lean_object* v_a_4695_, lean_object* v_a_4696_, lean_object* v_a_4697_, lean_object* v_a_4698_, lean_object* v_a_4699_, lean_object* v_a_4700_){
_start:
{
lean_object* v_res_4701_; 
v_res_4701_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_lhs_4687_, v_rhs_4688_, v_proof_4689_, v_a_4690_, v_a_4691_, v_a_4692_, v_a_4693_, v_a_4694_, v_a_4695_, v_a_4696_, v_a_4697_, v_a_4698_, v_a_4699_);
lean_dec(v_a_4699_);
lean_dec_ref(v_a_4698_);
lean_dec(v_a_4697_);
lean_dec_ref(v_a_4696_);
lean_dec(v_a_4695_);
lean_dec_ref(v_a_4694_);
lean_dec(v_a_4693_);
lean_dec_ref(v_a_4692_);
lean_dec(v_a_4691_);
lean_dec(v_a_4690_);
return v_res_4701_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq(lean_object* v_lhs_4702_, lean_object* v_rhs_4703_, lean_object* v_proof_4704_, lean_object* v_a_4705_, lean_object* v_a_4706_, lean_object* v_a_4707_, lean_object* v_a_4708_, lean_object* v_a_4709_, lean_object* v_a_4710_, lean_object* v_a_4711_, lean_object* v_a_4712_, lean_object* v_a_4713_, lean_object* v_a_4714_){
_start:
{
uint8_t v___x_4716_; lean_object* v___x_4717_; 
v___x_4716_ = 1;
v___x_4717_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4702_, v_rhs_4703_, v_proof_4704_, v___x_4716_, v_a_4705_, v_a_4706_, v_a_4707_, v_a_4708_, v_a_4709_, v_a_4710_, v_a_4711_, v_a_4712_, v_a_4713_, v_a_4714_);
return v___x_4717_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq___boxed(lean_object* v_lhs_4718_, lean_object* v_rhs_4719_, lean_object* v_proof_4720_, lean_object* v_a_4721_, lean_object* v_a_4722_, lean_object* v_a_4723_, lean_object* v_a_4724_, lean_object* v_a_4725_, lean_object* v_a_4726_, lean_object* v_a_4727_, lean_object* v_a_4728_, lean_object* v_a_4729_, lean_object* v_a_4730_, lean_object* v_a_4731_){
_start:
{
lean_object* v_res_4732_; 
v_res_4732_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addHEq(v_lhs_4718_, v_rhs_4719_, v_proof_4720_, v_a_4721_, v_a_4722_, v_a_4723_, v_a_4724_, v_a_4725_, v_a_4726_, v_a_4727_, v_a_4728_, v_a_4729_, v_a_4730_);
lean_dec(v_a_4730_);
lean_dec_ref(v_a_4729_);
lean_dec(v_a_4728_);
lean_dec_ref(v_a_4727_);
lean_dec(v_a_4726_);
lean_dec_ref(v_a_4725_);
lean_dec(v_a_4724_);
lean_dec_ref(v_a_4723_);
lean_dec(v_a_4722_);
lean_dec(v_a_4721_);
return v_res_4732_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(lean_object* v_fact_4733_, lean_object* v_a_4734_){
_start:
{
lean_object* v___x_4736_; lean_object* v_toGoalState_4737_; lean_object* v_mvarId_4738_; lean_object* v___x_4740_; uint8_t v_isShared_4741_; uint8_t v_isSharedCheck_4780_; 
v___x_4736_ = lean_st_ref_take(v_a_4734_);
v_toGoalState_4737_ = lean_ctor_get(v___x_4736_, 0);
v_mvarId_4738_ = lean_ctor_get(v___x_4736_, 1);
v_isSharedCheck_4780_ = !lean_is_exclusive(v___x_4736_);
if (v_isSharedCheck_4780_ == 0)
{
v___x_4740_ = v___x_4736_;
v_isShared_4741_ = v_isSharedCheck_4780_;
goto v_resetjp_4739_;
}
else
{
lean_inc(v_mvarId_4738_);
lean_inc(v_toGoalState_4737_);
lean_dec(v___x_4736_);
v___x_4740_ = lean_box(0);
v_isShared_4741_ = v_isSharedCheck_4780_;
goto v_resetjp_4739_;
}
v_resetjp_4739_:
{
lean_object* v_nextDeclIdx_4742_; lean_object* v_enodeMap_4743_; lean_object* v_exprs_4744_; lean_object* v_parents_4745_; lean_object* v_congrTable_4746_; lean_object* v_appMap_4747_; lean_object* v_indicesFound_4748_; lean_object* v_toProcess_4749_; lean_object* v_internalizing_4750_; uint8_t v_inconsistent_4751_; lean_object* v_nextIdx_4752_; lean_object* v_newRawFacts_4753_; lean_object* v_facts_4754_; lean_object* v_extThms_4755_; lean_object* v_numExtInstances_4756_; lean_object* v_ematch_4757_; lean_object* v_inj_4758_; lean_object* v_split_4759_; lean_object* v_clean_4760_; lean_object* v_sstates_4761_; lean_object* v_goalStack_4762_; uint64_t v_introBase_4763_; lean_object* v_numIntros_4764_; lean_object* v_relevance_4765_; lean_object* v___x_4767_; uint8_t v_isShared_4768_; uint8_t v_isSharedCheck_4779_; 
v_nextDeclIdx_4742_ = lean_ctor_get(v_toGoalState_4737_, 0);
v_enodeMap_4743_ = lean_ctor_get(v_toGoalState_4737_, 1);
v_exprs_4744_ = lean_ctor_get(v_toGoalState_4737_, 2);
v_parents_4745_ = lean_ctor_get(v_toGoalState_4737_, 3);
v_congrTable_4746_ = lean_ctor_get(v_toGoalState_4737_, 4);
v_appMap_4747_ = lean_ctor_get(v_toGoalState_4737_, 5);
v_indicesFound_4748_ = lean_ctor_get(v_toGoalState_4737_, 6);
v_toProcess_4749_ = lean_ctor_get(v_toGoalState_4737_, 7);
v_internalizing_4750_ = lean_ctor_get(v_toGoalState_4737_, 8);
v_inconsistent_4751_ = lean_ctor_get_uint8(v_toGoalState_4737_, sizeof(void*)*22 + 8);
v_nextIdx_4752_ = lean_ctor_get(v_toGoalState_4737_, 9);
v_newRawFacts_4753_ = lean_ctor_get(v_toGoalState_4737_, 10);
v_facts_4754_ = lean_ctor_get(v_toGoalState_4737_, 11);
v_extThms_4755_ = lean_ctor_get(v_toGoalState_4737_, 12);
v_numExtInstances_4756_ = lean_ctor_get(v_toGoalState_4737_, 13);
v_ematch_4757_ = lean_ctor_get(v_toGoalState_4737_, 14);
v_inj_4758_ = lean_ctor_get(v_toGoalState_4737_, 15);
v_split_4759_ = lean_ctor_get(v_toGoalState_4737_, 16);
v_clean_4760_ = lean_ctor_get(v_toGoalState_4737_, 17);
v_sstates_4761_ = lean_ctor_get(v_toGoalState_4737_, 18);
v_goalStack_4762_ = lean_ctor_get(v_toGoalState_4737_, 19);
v_introBase_4763_ = lean_ctor_get_uint64(v_toGoalState_4737_, sizeof(void*)*22);
v_numIntros_4764_ = lean_ctor_get(v_toGoalState_4737_, 20);
v_relevance_4765_ = lean_ctor_get(v_toGoalState_4737_, 21);
v_isSharedCheck_4779_ = !lean_is_exclusive(v_toGoalState_4737_);
if (v_isSharedCheck_4779_ == 0)
{
v___x_4767_ = v_toGoalState_4737_;
v_isShared_4768_ = v_isSharedCheck_4779_;
goto v_resetjp_4766_;
}
else
{
lean_inc(v_relevance_4765_);
lean_inc(v_numIntros_4764_);
lean_inc(v_goalStack_4762_);
lean_inc(v_sstates_4761_);
lean_inc(v_clean_4760_);
lean_inc(v_split_4759_);
lean_inc(v_inj_4758_);
lean_inc(v_ematch_4757_);
lean_inc(v_numExtInstances_4756_);
lean_inc(v_extThms_4755_);
lean_inc(v_facts_4754_);
lean_inc(v_newRawFacts_4753_);
lean_inc(v_nextIdx_4752_);
lean_inc(v_internalizing_4750_);
lean_inc(v_toProcess_4749_);
lean_inc(v_indicesFound_4748_);
lean_inc(v_appMap_4747_);
lean_inc(v_congrTable_4746_);
lean_inc(v_parents_4745_);
lean_inc(v_exprs_4744_);
lean_inc(v_enodeMap_4743_);
lean_inc(v_nextDeclIdx_4742_);
lean_dec(v_toGoalState_4737_);
v___x_4767_ = lean_box(0);
v_isShared_4768_ = v_isSharedCheck_4779_;
goto v_resetjp_4766_;
}
v_resetjp_4766_:
{
lean_object* v___x_4769_; lean_object* v___x_4770_; lean_object* v___x_4772_; 
v___x_4769_ = lean_box(0);
v___x_4770_ = l_Lean_PersistentArray_push___redArg(v_facts_4754_, v_fact_4733_);
if (v_isShared_4768_ == 0)
{
lean_ctor_set(v___x_4767_, 11, v___x_4770_);
v___x_4772_ = v___x_4767_;
goto v_reusejp_4771_;
}
else
{
lean_object* v_reuseFailAlloc_4778_; 
v_reuseFailAlloc_4778_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4778_, 0, v_nextDeclIdx_4742_);
lean_ctor_set(v_reuseFailAlloc_4778_, 1, v_enodeMap_4743_);
lean_ctor_set(v_reuseFailAlloc_4778_, 2, v_exprs_4744_);
lean_ctor_set(v_reuseFailAlloc_4778_, 3, v_parents_4745_);
lean_ctor_set(v_reuseFailAlloc_4778_, 4, v_congrTable_4746_);
lean_ctor_set(v_reuseFailAlloc_4778_, 5, v_appMap_4747_);
lean_ctor_set(v_reuseFailAlloc_4778_, 6, v_indicesFound_4748_);
lean_ctor_set(v_reuseFailAlloc_4778_, 7, v_toProcess_4749_);
lean_ctor_set(v_reuseFailAlloc_4778_, 8, v_internalizing_4750_);
lean_ctor_set(v_reuseFailAlloc_4778_, 9, v_nextIdx_4752_);
lean_ctor_set(v_reuseFailAlloc_4778_, 10, v_newRawFacts_4753_);
lean_ctor_set(v_reuseFailAlloc_4778_, 11, v___x_4770_);
lean_ctor_set(v_reuseFailAlloc_4778_, 12, v_extThms_4755_);
lean_ctor_set(v_reuseFailAlloc_4778_, 13, v_numExtInstances_4756_);
lean_ctor_set(v_reuseFailAlloc_4778_, 14, v_ematch_4757_);
lean_ctor_set(v_reuseFailAlloc_4778_, 15, v_inj_4758_);
lean_ctor_set(v_reuseFailAlloc_4778_, 16, v_split_4759_);
lean_ctor_set(v_reuseFailAlloc_4778_, 17, v_clean_4760_);
lean_ctor_set(v_reuseFailAlloc_4778_, 18, v_sstates_4761_);
lean_ctor_set(v_reuseFailAlloc_4778_, 19, v_goalStack_4762_);
lean_ctor_set(v_reuseFailAlloc_4778_, 20, v_numIntros_4764_);
lean_ctor_set(v_reuseFailAlloc_4778_, 21, v_relevance_4765_);
lean_ctor_set_uint8(v_reuseFailAlloc_4778_, sizeof(void*)*22 + 8, v_inconsistent_4751_);
lean_ctor_set_uint64(v_reuseFailAlloc_4778_, sizeof(void*)*22, v_introBase_4763_);
v___x_4772_ = v_reuseFailAlloc_4778_;
goto v_reusejp_4771_;
}
v_reusejp_4771_:
{
lean_object* v___x_4774_; 
if (v_isShared_4741_ == 0)
{
lean_ctor_set(v___x_4740_, 0, v___x_4772_);
v___x_4774_ = v___x_4740_;
goto v_reusejp_4773_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v___x_4772_);
lean_ctor_set(v_reuseFailAlloc_4777_, 1, v_mvarId_4738_);
v___x_4774_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4773_;
}
v_reusejp_4773_:
{
lean_object* v___x_4775_; lean_object* v___x_4776_; 
v___x_4775_ = lean_st_ref_put(v_a_4734_, v___x_4774_);
v___x_4776_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4776_, 0, v___x_4769_);
return v___x_4776_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg___boxed(lean_object* v_fact_4781_, lean_object* v_a_4782_, lean_object* v_a_4783_){
_start:
{
lean_object* v_res_4784_; 
v_res_4784_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_4781_, v_a_4782_);
lean_dec(v_a_4782_);
return v_res_4784_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact(lean_object* v_fact_4785_, lean_object* v_a_4786_, lean_object* v_a_4787_, lean_object* v_a_4788_, lean_object* v_a_4789_, lean_object* v_a_4790_, lean_object* v_a_4791_, lean_object* v_a_4792_, lean_object* v_a_4793_, lean_object* v_a_4794_, lean_object* v_a_4795_){
_start:
{
lean_object* v___x_4797_; 
v___x_4797_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_4785_, v_a_4786_);
return v___x_4797_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___boxed(lean_object* v_fact_4798_, lean_object* v_a_4799_, lean_object* v_a_4800_, lean_object* v_a_4801_, lean_object* v_a_4802_, lean_object* v_a_4803_, lean_object* v_a_4804_, lean_object* v_a_4805_, lean_object* v_a_4806_, lean_object* v_a_4807_, lean_object* v_a_4808_, lean_object* v_a_4809_){
_start:
{
lean_object* v_res_4810_; 
v_res_4810_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact(v_fact_4798_, v_a_4799_, v_a_4800_, v_a_4801_, v_a_4802_, v_a_4803_, v_a_4804_, v_a_4805_, v_a_4806_, v_a_4807_, v_a_4808_);
lean_dec(v_a_4808_);
lean_dec_ref(v_a_4807_);
lean_dec(v_a_4806_);
lean_dec_ref(v_a_4805_);
lean_dec(v_a_4804_);
lean_dec_ref(v_a_4803_);
lean_dec(v_a_4802_);
lean_dec_ref(v_a_4801_);
lean_dec(v_a_4800_);
lean_dec(v_a_4799_);
return v_res_4810_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNewEq(lean_object* v_lhs_4811_, lean_object* v_rhs_4812_, lean_object* v_proof_4813_, lean_object* v_generation_4814_, lean_object* v_a_4815_, lean_object* v_a_4816_, lean_object* v_a_4817_, lean_object* v_a_4818_, lean_object* v_a_4819_, lean_object* v_a_4820_, lean_object* v_a_4821_, lean_object* v_a_4822_, lean_object* v_a_4823_, lean_object* v_a_4824_){
_start:
{
lean_object* v___x_4826_; 
lean_inc_ref(v_rhs_4812_);
lean_inc_ref(v_lhs_4811_);
v___x_4826_ = l_Lean_Meta_mkEq(v_lhs_4811_, v_rhs_4812_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_);
if (lean_obj_tag(v___x_4826_) == 0)
{
lean_object* v_a_4827_; lean_object* v___x_4828_; lean_object* v___x_4830_; uint8_t v_isShared_4831_; uint8_t v_isSharedCheck_4838_; 
v_a_4827_ = lean_ctor_get(v___x_4826_, 0);
lean_inc_n(v_a_4827_, 2);
lean_dec_ref_known(v___x_4826_, 1);
v___x_4828_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_a_4827_, v_a_4815_);
v_isSharedCheck_4838_ = !lean_is_exclusive(v___x_4828_);
if (v_isSharedCheck_4838_ == 0)
{
lean_object* v_unused_4839_; 
v_unused_4839_ = lean_ctor_get(v___x_4828_, 0);
lean_dec(v_unused_4839_);
v___x_4830_ = v___x_4828_;
v_isShared_4831_ = v_isSharedCheck_4838_;
goto v_resetjp_4829_;
}
else
{
lean_dec(v___x_4828_);
v___x_4830_ = lean_box(0);
v_isShared_4831_ = v_isSharedCheck_4838_;
goto v_resetjp_4829_;
}
v_resetjp_4829_:
{
lean_object* v___x_4833_; 
if (v_isShared_4831_ == 0)
{
lean_ctor_set_tag(v___x_4830_, 1);
lean_ctor_set(v___x_4830_, 0, v_a_4827_);
v___x_4833_ = v___x_4830_;
goto v_reusejp_4832_;
}
else
{
lean_object* v_reuseFailAlloc_4837_; 
v_reuseFailAlloc_4837_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4837_, 0, v_a_4827_);
v___x_4833_ = v_reuseFailAlloc_4837_;
goto v_reusejp_4832_;
}
v_reusejp_4832_:
{
lean_object* v___x_4834_; 
lean_inc_ref(v___x_4833_);
lean_inc(v_generation_4814_);
lean_inc_ref(v_lhs_4811_);
v___x_4834_ = lean_grind_internalize(v_lhs_4811_, v_generation_4814_, v___x_4833_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_, v_a_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_);
if (lean_obj_tag(v___x_4834_) == 0)
{
lean_object* v___x_4835_; 
lean_dec_ref_known(v___x_4834_, 1);
lean_inc_ref(v_rhs_4812_);
v___x_4835_ = lean_grind_internalize(v_rhs_4812_, v_generation_4814_, v___x_4833_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_, v_a_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_);
if (lean_obj_tag(v___x_4835_) == 0)
{
lean_object* v___x_4836_; 
lean_dec_ref_known(v___x_4835_, 1);
v___x_4836_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_lhs_4811_, v_rhs_4812_, v_proof_4813_, v_a_4815_, v_a_4816_, v_a_4817_, v_a_4818_, v_a_4819_, v_a_4820_, v_a_4821_, v_a_4822_, v_a_4823_, v_a_4824_);
return v___x_4836_;
}
else
{
lean_dec_ref(v_proof_4813_);
lean_dec_ref(v_rhs_4812_);
lean_dec_ref(v_lhs_4811_);
return v___x_4835_;
}
}
else
{
lean_dec_ref(v___x_4833_);
lean_dec(v_generation_4814_);
lean_dec_ref(v_proof_4813_);
lean_dec_ref(v_rhs_4812_);
lean_dec_ref(v_lhs_4811_);
return v___x_4834_;
}
}
}
}
else
{
lean_object* v_a_4840_; lean_object* v___x_4842_; uint8_t v_isShared_4843_; uint8_t v_isSharedCheck_4847_; 
lean_dec(v_generation_4814_);
lean_dec_ref(v_proof_4813_);
lean_dec_ref(v_rhs_4812_);
lean_dec_ref(v_lhs_4811_);
v_a_4840_ = lean_ctor_get(v___x_4826_, 0);
v_isSharedCheck_4847_ = !lean_is_exclusive(v___x_4826_);
if (v_isSharedCheck_4847_ == 0)
{
v___x_4842_ = v___x_4826_;
v_isShared_4843_ = v_isSharedCheck_4847_;
goto v_resetjp_4841_;
}
else
{
lean_inc(v_a_4840_);
lean_dec(v___x_4826_);
v___x_4842_ = lean_box(0);
v_isShared_4843_ = v_isSharedCheck_4847_;
goto v_resetjp_4841_;
}
v_resetjp_4841_:
{
lean_object* v___x_4845_; 
if (v_isShared_4843_ == 0)
{
v___x_4845_ = v___x_4842_;
goto v_reusejp_4844_;
}
else
{
lean_object* v_reuseFailAlloc_4846_; 
v_reuseFailAlloc_4846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4846_, 0, v_a_4840_);
v___x_4845_ = v_reuseFailAlloc_4846_;
goto v_reusejp_4844_;
}
v_reusejp_4844_:
{
return v___x_4845_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addNewEq___boxed(lean_object* v_lhs_4848_, lean_object* v_rhs_4849_, lean_object* v_proof_4850_, lean_object* v_generation_4851_, lean_object* v_a_4852_, lean_object* v_a_4853_, lean_object* v_a_4854_, lean_object* v_a_4855_, lean_object* v_a_4856_, lean_object* v_a_4857_, lean_object* v_a_4858_, lean_object* v_a_4859_, lean_object* v_a_4860_, lean_object* v_a_4861_, lean_object* v_a_4862_){
_start:
{
lean_object* v_res_4863_; 
v_res_4863_ = l_Lean_Meta_Grind_addNewEq(v_lhs_4848_, v_rhs_4849_, v_proof_4850_, v_generation_4851_, v_a_4852_, v_a_4853_, v_a_4854_, v_a_4855_, v_a_4856_, v_a_4857_, v_a_4858_, v_a_4859_, v_a_4860_, v_a_4861_);
lean_dec(v_a_4861_);
lean_dec_ref(v_a_4860_);
lean_dec(v_a_4859_);
lean_dec_ref(v_a_4858_);
lean_dec(v_a_4857_);
lean_dec_ref(v_a_4856_);
lean_dec(v_a_4855_);
lean_dec_ref(v_a_4854_);
lean_dec(v_a_4853_);
lean_dec(v_a_4852_);
return v_res_4863_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(lean_object* v_proof_4864_, lean_object* v_generation_4865_, lean_object* v_p_4866_, uint8_t v_isNeg_4867_, lean_object* v_a_4868_, lean_object* v_a_4869_, lean_object* v_a_4870_, lean_object* v_a_4871_, lean_object* v_a_4872_, lean_object* v_a_4873_, lean_object* v_a_4874_, lean_object* v_a_4875_, lean_object* v_a_4876_, lean_object* v_a_4877_){
_start:
{
lean_object* v___x_4879_; lean_object* v___x_4880_; 
v___x_4879_ = lean_box(0);
lean_inc_ref(v_p_4866_);
v___x_4880_ = lean_grind_internalize(v_p_4866_, v_generation_4865_, v___x_4879_, v_a_4868_, v_a_4869_, v_a_4870_, v_a_4871_, v_a_4872_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_);
if (lean_obj_tag(v___x_4880_) == 0)
{
lean_dec_ref_known(v___x_4880_, 1);
if (v_isNeg_4867_ == 0)
{
lean_object* v___x_4881_; 
v___x_4881_ = l_Lean_Meta_Sym_getTrueExpr___redArg(v_a_4872_);
if (lean_obj_tag(v___x_4881_) == 0)
{
lean_object* v_a_4882_; lean_object* v___x_4883_; 
v_a_4882_ = lean_ctor_get(v___x_4881_, 0);
lean_inc(v_a_4882_);
lean_dec_ref_known(v___x_4881_, 1);
v___x_4883_ = l_Lean_Meta_mkEqTrue(v_proof_4864_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_);
if (lean_obj_tag(v___x_4883_) == 0)
{
lean_object* v_a_4884_; lean_object* v___x_4885_; 
v_a_4884_ = lean_ctor_get(v___x_4883_, 0);
lean_inc(v_a_4884_);
lean_dec_ref_known(v___x_4883_, 1);
v___x_4885_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4866_, v_a_4882_, v_a_4884_, v_a_4868_, v_a_4869_, v_a_4870_, v_a_4871_, v_a_4872_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_);
return v___x_4885_;
}
else
{
lean_object* v_a_4886_; lean_object* v___x_4888_; uint8_t v_isShared_4889_; uint8_t v_isSharedCheck_4893_; 
lean_dec(v_a_4882_);
lean_dec_ref(v_p_4866_);
v_a_4886_ = lean_ctor_get(v___x_4883_, 0);
v_isSharedCheck_4893_ = !lean_is_exclusive(v___x_4883_);
if (v_isSharedCheck_4893_ == 0)
{
v___x_4888_ = v___x_4883_;
v_isShared_4889_ = v_isSharedCheck_4893_;
goto v_resetjp_4887_;
}
else
{
lean_inc(v_a_4886_);
lean_dec(v___x_4883_);
v___x_4888_ = lean_box(0);
v_isShared_4889_ = v_isSharedCheck_4893_;
goto v_resetjp_4887_;
}
v_resetjp_4887_:
{
lean_object* v___x_4891_; 
if (v_isShared_4889_ == 0)
{
v___x_4891_ = v___x_4888_;
goto v_reusejp_4890_;
}
else
{
lean_object* v_reuseFailAlloc_4892_; 
v_reuseFailAlloc_4892_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4892_, 0, v_a_4886_);
v___x_4891_ = v_reuseFailAlloc_4892_;
goto v_reusejp_4890_;
}
v_reusejp_4890_:
{
return v___x_4891_;
}
}
}
}
else
{
lean_object* v_a_4894_; lean_object* v___x_4896_; uint8_t v_isShared_4897_; uint8_t v_isSharedCheck_4901_; 
lean_dec_ref(v_p_4866_);
lean_dec_ref(v_proof_4864_);
v_a_4894_ = lean_ctor_get(v___x_4881_, 0);
v_isSharedCheck_4901_ = !lean_is_exclusive(v___x_4881_);
if (v_isSharedCheck_4901_ == 0)
{
v___x_4896_ = v___x_4881_;
v_isShared_4897_ = v_isSharedCheck_4901_;
goto v_resetjp_4895_;
}
else
{
lean_inc(v_a_4894_);
lean_dec(v___x_4881_);
v___x_4896_ = lean_box(0);
v_isShared_4897_ = v_isSharedCheck_4901_;
goto v_resetjp_4895_;
}
v_resetjp_4895_:
{
lean_object* v___x_4899_; 
if (v_isShared_4897_ == 0)
{
v___x_4899_ = v___x_4896_;
goto v_reusejp_4898_;
}
else
{
lean_object* v_reuseFailAlloc_4900_; 
v_reuseFailAlloc_4900_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4900_, 0, v_a_4894_);
v___x_4899_ = v_reuseFailAlloc_4900_;
goto v_reusejp_4898_;
}
v_reusejp_4898_:
{
return v___x_4899_;
}
}
}
}
else
{
lean_object* v___x_4902_; 
v___x_4902_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_4872_);
if (lean_obj_tag(v___x_4902_) == 0)
{
lean_object* v_a_4903_; lean_object* v___x_4904_; 
v_a_4903_ = lean_ctor_get(v___x_4902_, 0);
lean_inc(v_a_4903_);
lean_dec_ref_known(v___x_4902_, 1);
v___x_4904_ = l_Lean_Meta_mkEqFalse(v_proof_4864_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_);
if (lean_obj_tag(v___x_4904_) == 0)
{
lean_object* v_a_4905_; lean_object* v___x_4906_; 
v_a_4905_ = lean_ctor_get(v___x_4904_, 0);
lean_inc(v_a_4905_);
lean_dec_ref_known(v___x_4904_, 1);
v___x_4906_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4866_, v_a_4903_, v_a_4905_, v_a_4868_, v_a_4869_, v_a_4870_, v_a_4871_, v_a_4872_, v_a_4873_, v_a_4874_, v_a_4875_, v_a_4876_, v_a_4877_);
return v___x_4906_;
}
else
{
lean_object* v_a_4907_; lean_object* v___x_4909_; uint8_t v_isShared_4910_; uint8_t v_isSharedCheck_4914_; 
lean_dec(v_a_4903_);
lean_dec_ref(v_p_4866_);
v_a_4907_ = lean_ctor_get(v___x_4904_, 0);
v_isSharedCheck_4914_ = !lean_is_exclusive(v___x_4904_);
if (v_isSharedCheck_4914_ == 0)
{
v___x_4909_ = v___x_4904_;
v_isShared_4910_ = v_isSharedCheck_4914_;
goto v_resetjp_4908_;
}
else
{
lean_inc(v_a_4907_);
lean_dec(v___x_4904_);
v___x_4909_ = lean_box(0);
v_isShared_4910_ = v_isSharedCheck_4914_;
goto v_resetjp_4908_;
}
v_resetjp_4908_:
{
lean_object* v___x_4912_; 
if (v_isShared_4910_ == 0)
{
v___x_4912_ = v___x_4909_;
goto v_reusejp_4911_;
}
else
{
lean_object* v_reuseFailAlloc_4913_; 
v_reuseFailAlloc_4913_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4913_, 0, v_a_4907_);
v___x_4912_ = v_reuseFailAlloc_4913_;
goto v_reusejp_4911_;
}
v_reusejp_4911_:
{
return v___x_4912_;
}
}
}
}
else
{
lean_object* v_a_4915_; lean_object* v___x_4917_; uint8_t v_isShared_4918_; uint8_t v_isSharedCheck_4922_; 
lean_dec_ref(v_p_4866_);
lean_dec_ref(v_proof_4864_);
v_a_4915_ = lean_ctor_get(v___x_4902_, 0);
v_isSharedCheck_4922_ = !lean_is_exclusive(v___x_4902_);
if (v_isSharedCheck_4922_ == 0)
{
v___x_4917_ = v___x_4902_;
v_isShared_4918_ = v_isSharedCheck_4922_;
goto v_resetjp_4916_;
}
else
{
lean_inc(v_a_4915_);
lean_dec(v___x_4902_);
v___x_4917_ = lean_box(0);
v_isShared_4918_ = v_isSharedCheck_4922_;
goto v_resetjp_4916_;
}
v_resetjp_4916_:
{
lean_object* v___x_4920_; 
if (v_isShared_4918_ == 0)
{
v___x_4920_ = v___x_4917_;
goto v_reusejp_4919_;
}
else
{
lean_object* v_reuseFailAlloc_4921_; 
v_reuseFailAlloc_4921_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4921_, 0, v_a_4915_);
v___x_4920_ = v_reuseFailAlloc_4921_;
goto v_reusejp_4919_;
}
v_reusejp_4919_:
{
return v___x_4920_;
}
}
}
}
}
else
{
lean_dec_ref(v_p_4866_);
lean_dec_ref(v_proof_4864_);
return v___x_4880_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact___boxed(lean_object* v_proof_4923_, lean_object* v_generation_4924_, lean_object* v_p_4925_, lean_object* v_isNeg_4926_, lean_object* v_a_4927_, lean_object* v_a_4928_, lean_object* v_a_4929_, lean_object* v_a_4930_, lean_object* v_a_4931_, lean_object* v_a_4932_, lean_object* v_a_4933_, lean_object* v_a_4934_, lean_object* v_a_4935_, lean_object* v_a_4936_, lean_object* v_a_4937_){
_start:
{
uint8_t v_isNeg_boxed_4938_; lean_object* v_res_4939_; 
v_isNeg_boxed_4938_ = lean_unbox(v_isNeg_4926_);
v_res_4939_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_4923_, v_generation_4924_, v_p_4925_, v_isNeg_boxed_4938_, v_a_4927_, v_a_4928_, v_a_4929_, v_a_4930_, v_a_4931_, v_a_4932_, v_a_4933_, v_a_4934_, v_a_4935_, v_a_4936_);
lean_dec(v_a_4936_);
lean_dec_ref(v_a_4935_);
lean_dec(v_a_4934_);
lean_dec_ref(v_a_4933_);
lean_dec(v_a_4932_);
lean_dec_ref(v_a_4931_);
lean_dec(v_a_4930_);
lean_dec_ref(v_a_4929_);
lean_dec(v_a_4928_);
lean_dec(v_a_4927_);
return v_res_4939_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(lean_object* v_proof_4940_, lean_object* v_generation_4941_, lean_object* v_p_4942_, lean_object* v_lhs_4943_, lean_object* v_rhs_4944_, uint8_t v_isNeg_4945_, uint8_t v_isHEq_4946_, lean_object* v_a_4947_, lean_object* v_a_4948_, lean_object* v_a_4949_, lean_object* v_a_4950_, lean_object* v_a_4951_, lean_object* v_a_4952_, lean_object* v_a_4953_, lean_object* v_a_4954_, lean_object* v_a_4955_, lean_object* v_a_4956_){
_start:
{
if (v_isNeg_4945_ == 0)
{
lean_object* v___x_4958_; lean_object* v___x_4959_; 
lean_inc_ref(v_p_4942_);
v___x_4958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4958_, 0, v_p_4942_);
lean_inc_ref(v___x_4958_);
lean_inc(v_generation_4941_);
lean_inc_ref(v_lhs_4943_);
v___x_4959_ = lean_grind_internalize(v_lhs_4943_, v_generation_4941_, v___x_4958_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_);
if (lean_obj_tag(v___x_4959_) == 0)
{
lean_object* v___x_4960_; 
lean_dec_ref_known(v___x_4959_, 1);
lean_inc_ref(v_rhs_4944_);
v___x_4960_ = lean_grind_internalize(v_rhs_4944_, v_generation_4941_, v___x_4958_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_);
if (lean_obj_tag(v___x_4960_) == 0)
{
lean_object* v___x_4961_; lean_object* v___x_4962_; 
lean_dec_ref_known(v___x_4960_, 1);
v___x_4961_ = lean_box(0);
v___x_4962_ = l_Lean_Meta_Grind_Solvers_internalize(v_p_4942_, v___x_4961_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_);
if (lean_obj_tag(v___x_4962_) == 0)
{
lean_object* v___x_4963_; 
lean_dec_ref_known(v___x_4962_, 1);
v___x_4963_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqCore(v_lhs_4943_, v_rhs_4944_, v_proof_4940_, v_isHEq_4946_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_);
return v___x_4963_;
}
else
{
lean_dec_ref(v_rhs_4944_);
lean_dec_ref(v_lhs_4943_);
lean_dec_ref(v_proof_4940_);
return v___x_4962_;
}
}
else
{
lean_dec_ref(v_rhs_4944_);
lean_dec_ref(v_lhs_4943_);
lean_dec_ref(v_p_4942_);
lean_dec_ref(v_proof_4940_);
return v___x_4960_;
}
}
else
{
lean_dec_ref_known(v___x_4958_, 1);
lean_dec_ref(v_rhs_4944_);
lean_dec_ref(v_lhs_4943_);
lean_dec_ref(v_p_4942_);
lean_dec(v_generation_4941_);
lean_dec_ref(v_proof_4940_);
return v___x_4959_;
}
}
else
{
lean_object* v___x_4964_; lean_object* v___x_4965_; 
lean_dec_ref(v_rhs_4944_);
lean_dec_ref(v_lhs_4943_);
v___x_4964_ = lean_box(0);
lean_inc_ref(v_p_4942_);
v___x_4965_ = lean_grind_internalize(v_p_4942_, v_generation_4941_, v___x_4964_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_);
if (lean_obj_tag(v___x_4965_) == 0)
{
lean_object* v___x_4966_; 
lean_dec_ref_known(v___x_4965_, 1);
v___x_4966_ = l_Lean_Meta_Sym_getFalseExpr___redArg(v_a_4951_);
if (lean_obj_tag(v___x_4966_) == 0)
{
lean_object* v_a_4967_; lean_object* v___x_4968_; 
v_a_4967_ = lean_ctor_get(v___x_4966_, 0);
lean_inc(v_a_4967_);
lean_dec_ref_known(v___x_4966_, 1);
v___x_4968_ = l_Lean_Meta_mkEqFalse(v_proof_4940_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_);
if (lean_obj_tag(v___x_4968_) == 0)
{
lean_object* v_a_4969_; lean_object* v___x_4970_; 
v_a_4969_ = lean_ctor_get(v___x_4968_, 0);
lean_inc(v_a_4969_);
lean_dec_ref_known(v___x_4968_, 1);
v___x_4970_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEq(v_p_4942_, v_a_4967_, v_a_4969_, v_a_4947_, v_a_4948_, v_a_4949_, v_a_4950_, v_a_4951_, v_a_4952_, v_a_4953_, v_a_4954_, v_a_4955_, v_a_4956_);
return v___x_4970_;
}
else
{
lean_object* v_a_4971_; lean_object* v___x_4973_; uint8_t v_isShared_4974_; uint8_t v_isSharedCheck_4978_; 
lean_dec(v_a_4967_);
lean_dec_ref(v_p_4942_);
v_a_4971_ = lean_ctor_get(v___x_4968_, 0);
v_isSharedCheck_4978_ = !lean_is_exclusive(v___x_4968_);
if (v_isSharedCheck_4978_ == 0)
{
v___x_4973_ = v___x_4968_;
v_isShared_4974_ = v_isSharedCheck_4978_;
goto v_resetjp_4972_;
}
else
{
lean_inc(v_a_4971_);
lean_dec(v___x_4968_);
v___x_4973_ = lean_box(0);
v_isShared_4974_ = v_isSharedCheck_4978_;
goto v_resetjp_4972_;
}
v_resetjp_4972_:
{
lean_object* v___x_4976_; 
if (v_isShared_4974_ == 0)
{
v___x_4976_ = v___x_4973_;
goto v_reusejp_4975_;
}
else
{
lean_object* v_reuseFailAlloc_4977_; 
v_reuseFailAlloc_4977_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4977_, 0, v_a_4971_);
v___x_4976_ = v_reuseFailAlloc_4977_;
goto v_reusejp_4975_;
}
v_reusejp_4975_:
{
return v___x_4976_;
}
}
}
}
else
{
lean_object* v_a_4979_; lean_object* v___x_4981_; uint8_t v_isShared_4982_; uint8_t v_isSharedCheck_4986_; 
lean_dec_ref(v_p_4942_);
lean_dec_ref(v_proof_4940_);
v_a_4979_ = lean_ctor_get(v___x_4966_, 0);
v_isSharedCheck_4986_ = !lean_is_exclusive(v___x_4966_);
if (v_isSharedCheck_4986_ == 0)
{
v___x_4981_ = v___x_4966_;
v_isShared_4982_ = v_isSharedCheck_4986_;
goto v_resetjp_4980_;
}
else
{
lean_inc(v_a_4979_);
lean_dec(v___x_4966_);
v___x_4981_ = lean_box(0);
v_isShared_4982_ = v_isSharedCheck_4986_;
goto v_resetjp_4980_;
}
v_resetjp_4980_:
{
lean_object* v___x_4984_; 
if (v_isShared_4982_ == 0)
{
v___x_4984_ = v___x_4981_;
goto v_reusejp_4983_;
}
else
{
lean_object* v_reuseFailAlloc_4985_; 
v_reuseFailAlloc_4985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4985_, 0, v_a_4979_);
v___x_4984_ = v_reuseFailAlloc_4985_;
goto v_reusejp_4983_;
}
v_reusejp_4983_:
{
return v___x_4984_;
}
}
}
}
else
{
lean_dec_ref(v_p_4942_);
lean_dec_ref(v_proof_4940_);
return v___x_4965_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq___boxed(lean_object** _args){
lean_object* v_proof_4987_ = _args[0];
lean_object* v_generation_4988_ = _args[1];
lean_object* v_p_4989_ = _args[2];
lean_object* v_lhs_4990_ = _args[3];
lean_object* v_rhs_4991_ = _args[4];
lean_object* v_isNeg_4992_ = _args[5];
lean_object* v_isHEq_4993_ = _args[6];
lean_object* v_a_4994_ = _args[7];
lean_object* v_a_4995_ = _args[8];
lean_object* v_a_4996_ = _args[9];
lean_object* v_a_4997_ = _args[10];
lean_object* v_a_4998_ = _args[11];
lean_object* v_a_4999_ = _args[12];
lean_object* v_a_5000_ = _args[13];
lean_object* v_a_5001_ = _args[14];
lean_object* v_a_5002_ = _args[15];
lean_object* v_a_5003_ = _args[16];
lean_object* v_a_5004_ = _args[17];
_start:
{
uint8_t v_isNeg_boxed_5005_; uint8_t v_isHEq_boxed_5006_; lean_object* v_res_5007_; 
v_isNeg_boxed_5005_ = lean_unbox(v_isNeg_4992_);
v_isHEq_boxed_5006_ = lean_unbox(v_isHEq_4993_);
v_res_5007_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_4987_, v_generation_4988_, v_p_4989_, v_lhs_4990_, v_rhs_4991_, v_isNeg_boxed_5005_, v_isHEq_boxed_5006_, v_a_4994_, v_a_4995_, v_a_4996_, v_a_4997_, v_a_4998_, v_a_4999_, v_a_5000_, v_a_5001_, v_a_5002_, v_a_5003_);
lean_dec(v_a_5003_);
lean_dec_ref(v_a_5002_);
lean_dec(v_a_5001_);
lean_dec_ref(v_a_5000_);
lean_dec(v_a_4999_);
lean_dec_ref(v_a_4998_);
lean_dec(v_a_4997_);
lean_dec_ref(v_a_4996_);
lean_dec(v_a_4995_);
lean_dec(v_a_4994_);
return v_res_5007_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(lean_object* v_proof_5011_, lean_object* v_generation_5012_, lean_object* v_p_5013_, uint8_t v_isNeg_5014_, lean_object* v_a_5015_, lean_object* v_a_5016_, lean_object* v_a_5017_, lean_object* v_a_5018_, lean_object* v_a_5019_, lean_object* v_a_5020_, lean_object* v_a_5021_, lean_object* v_a_5022_, lean_object* v_a_5023_, lean_object* v_a_5024_){
_start:
{
lean_object* v___x_5026_; 
lean_inc_ref(v_p_5013_);
v___x_5026_ = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_p_5013_, v_a_5022_);
if (lean_obj_tag(v___x_5026_) == 0)
{
lean_object* v_a_5027_; lean_object* v___x_5028_; uint8_t v___x_5029_; 
v_a_5027_ = lean_ctor_get(v___x_5026_, 0);
lean_inc(v_a_5027_);
lean_dec_ref_known(v___x_5026_, 1);
v___x_5028_ = l_Lean_Expr_cleanupAnnotations(v_a_5027_);
lean_dec(v_a_5027_);
v___x_5029_ = l_Lean_Expr_isApp(v___x_5028_);
if (v___x_5029_ == 0)
{
lean_object* v___x_5030_; 
lean_dec_ref(v___x_5028_);
v___x_5030_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5011_, v_generation_5012_, v_p_5013_, v_isNeg_5014_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_);
return v___x_5030_;
}
else
{
lean_object* v___x_5031_; uint8_t v___x_5032_; 
v___x_5031_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5028_);
v___x_5032_ = l_Lean_Expr_isApp(v___x_5031_);
if (v___x_5032_ == 0)
{
lean_object* v___x_5033_; 
lean_dec_ref(v___x_5031_);
lean_dec_ref(v___x_5028_);
v___x_5033_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5011_, v_generation_5012_, v_p_5013_, v_isNeg_5014_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_);
return v___x_5033_;
}
else
{
lean_object* v___x_5034_; uint8_t v___x_5035_; 
v___x_5034_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5031_);
v___x_5035_ = l_Lean_Expr_isApp(v___x_5034_);
if (v___x_5035_ == 0)
{
lean_object* v___x_5036_; 
lean_dec_ref(v___x_5034_);
lean_dec_ref(v___x_5031_);
lean_dec_ref(v___x_5028_);
v___x_5036_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5011_, v_generation_5012_, v_p_5013_, v_isNeg_5014_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_);
return v___x_5036_;
}
else
{
lean_object* v_arg_5037_; lean_object* v_arg_5038_; lean_object* v___x_5039_; lean_object* v___x_5040_; uint8_t v___x_5041_; 
v_arg_5037_ = lean_ctor_get(v___x_5028_, 1);
lean_inc_ref(v_arg_5037_);
lean_dec_ref(v___x_5028_);
v_arg_5038_ = lean_ctor_get(v___x_5034_, 1);
lean_inc_ref(v_arg_5038_);
v___x_5039_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5034_);
lean_dec_ref(v___x_5034_);
v___x_5040_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep_updateRoots_spec__2___redArg___closed__1));
v___x_5041_ = l_Lean_Expr_isConstOf(v___x_5039_, v___x_5040_);
if (v___x_5041_ == 0)
{
uint8_t v___x_5042_; 
lean_dec_ref(v___x_5031_);
v___x_5042_ = l_Lean_Expr_isApp(v___x_5039_);
if (v___x_5042_ == 0)
{
lean_object* v___x_5043_; 
lean_dec_ref(v___x_5039_);
lean_dec_ref(v_arg_5038_);
lean_dec_ref(v_arg_5037_);
v___x_5043_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5011_, v_generation_5012_, v_p_5013_, v_isNeg_5014_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_);
return v___x_5043_;
}
else
{
lean_object* v___x_5044_; lean_object* v___x_5045_; uint8_t v___x_5046_; 
v___x_5044_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5039_);
lean_dec_ref(v___x_5039_);
v___x_5045_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___closed__1));
v___x_5046_ = l_Lean_Expr_isConstOf(v___x_5044_, v___x_5045_);
lean_dec_ref(v___x_5044_);
if (v___x_5046_ == 0)
{
lean_object* v___x_5047_; 
lean_dec_ref(v_arg_5038_);
lean_dec_ref(v_arg_5037_);
v___x_5047_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5011_, v_generation_5012_, v_p_5013_, v_isNeg_5014_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_);
return v___x_5047_;
}
else
{
lean_object* v___x_5048_; 
v___x_5048_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_5011_, v_generation_5012_, v_p_5013_, v_arg_5038_, v_arg_5037_, v_isNeg_5014_, v___x_5046_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_);
return v___x_5048_;
}
}
}
else
{
uint8_t v___x_5049_; 
lean_dec_ref(v___x_5039_);
v___x_5049_ = l_Lean_Expr_isProp(v_arg_5038_);
lean_dec_ref(v_arg_5038_);
if (v___x_5049_ == 0)
{
lean_object* v_arg_5050_; lean_object* v___x_5051_; 
v_arg_5050_ = lean_ctor_get(v___x_5031_, 1);
lean_inc_ref(v_arg_5050_);
lean_dec_ref(v___x_5031_);
v___x_5051_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goEq(v_proof_5011_, v_generation_5012_, v_p_5013_, v_arg_5050_, v_arg_5037_, v_isNeg_5014_, v___x_5049_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_);
return v___x_5051_;
}
else
{
lean_object* v___x_5052_; 
lean_dec_ref(v_arg_5037_);
lean_dec_ref(v___x_5031_);
v___x_5052_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_goFact(v_proof_5011_, v_generation_5012_, v_p_5013_, v_isNeg_5014_, v_a_5015_, v_a_5016_, v_a_5017_, v_a_5018_, v_a_5019_, v_a_5020_, v_a_5021_, v_a_5022_, v_a_5023_, v_a_5024_);
return v___x_5052_;
}
}
}
}
}
}
else
{
lean_object* v_a_5053_; lean_object* v___x_5055_; uint8_t v_isShared_5056_; uint8_t v_isSharedCheck_5060_; 
lean_dec_ref(v_p_5013_);
lean_dec(v_generation_5012_);
lean_dec_ref(v_proof_5011_);
v_a_5053_ = lean_ctor_get(v___x_5026_, 0);
v_isSharedCheck_5060_ = !lean_is_exclusive(v___x_5026_);
if (v_isSharedCheck_5060_ == 0)
{
v___x_5055_ = v___x_5026_;
v_isShared_5056_ = v_isSharedCheck_5060_;
goto v_resetjp_5054_;
}
else
{
lean_inc(v_a_5053_);
lean_dec(v___x_5026_);
v___x_5055_ = lean_box(0);
v_isShared_5056_ = v_isSharedCheck_5060_;
goto v_resetjp_5054_;
}
v_resetjp_5054_:
{
lean_object* v___x_5058_; 
if (v_isShared_5056_ == 0)
{
v___x_5058_ = v___x_5055_;
goto v_reusejp_5057_;
}
else
{
lean_object* v_reuseFailAlloc_5059_; 
v_reuseFailAlloc_5059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5059_, 0, v_a_5053_);
v___x_5058_ = v_reuseFailAlloc_5059_;
goto v_reusejp_5057_;
}
v_reusejp_5057_:
{
return v___x_5058_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go___boxed(lean_object* v_proof_5061_, lean_object* v_generation_5062_, lean_object* v_p_5063_, lean_object* v_isNeg_5064_, lean_object* v_a_5065_, lean_object* v_a_5066_, lean_object* v_a_5067_, lean_object* v_a_5068_, lean_object* v_a_5069_, lean_object* v_a_5070_, lean_object* v_a_5071_, lean_object* v_a_5072_, lean_object* v_a_5073_, lean_object* v_a_5074_, lean_object* v_a_5075_){
_start:
{
uint8_t v_isNeg_boxed_5076_; lean_object* v_res_5077_; 
v_isNeg_boxed_5076_ = lean_unbox(v_isNeg_5064_);
v_res_5077_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_5061_, v_generation_5062_, v_p_5063_, v_isNeg_boxed_5076_, v_a_5065_, v_a_5066_, v_a_5067_, v_a_5068_, v_a_5069_, v_a_5070_, v_a_5071_, v_a_5072_, v_a_5073_, v_a_5074_);
lean_dec(v_a_5074_);
lean_dec_ref(v_a_5073_);
lean_dec(v_a_5072_);
lean_dec_ref(v_a_5071_);
lean_dec(v_a_5070_);
lean_dec_ref(v_a_5069_);
lean_dec(v_a_5068_);
lean_dec_ref(v_a_5067_);
lean_dec(v_a_5066_);
lean_dec(v_a_5065_);
return v_res_5077_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4(void){
_start:
{
lean_object* v___x_5085_; lean_object* v___x_5086_; lean_object* v___x_5087_; 
v___x_5085_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3));
v___x_5086_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__5));
v___x_5087_ = l_Lean_Name_append(v___x_5086_, v___x_5085_);
return v___x_5087_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(lean_object* v_fact_5088_, lean_object* v_proof_5089_, lean_object* v_generation_5090_, lean_object* v_a_5091_, lean_object* v_a_5092_, lean_object* v_a_5093_, lean_object* v_a_5094_, lean_object* v_a_5095_, lean_object* v_a_5096_, lean_object* v_a_5097_, lean_object* v_a_5098_, lean_object* v_a_5099_, lean_object* v_a_5100_){
_start:
{
lean_object* v___y_5103_; lean_object* v___y_5104_; lean_object* v___y_5105_; lean_object* v___y_5106_; lean_object* v___y_5107_; lean_object* v___y_5108_; lean_object* v___y_5109_; lean_object* v___y_5110_; lean_object* v___y_5111_; lean_object* v___y_5112_; lean_object* v___y_5116_; lean_object* v___y_5117_; lean_object* v___y_5118_; lean_object* v___y_5119_; lean_object* v___y_5120_; lean_object* v___y_5121_; lean_object* v___y_5122_; lean_object* v___y_5123_; lean_object* v___y_5124_; lean_object* v___y_5125_; lean_object* v___x_5133_; lean_object* v_toCold_5134_; lean_object* v_options_5135_; uint8_t v_hasTrace_5136_; 
lean_inc_ref(v_fact_5088_);
v___x_5133_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_storeFact___redArg(v_fact_5088_, v_a_5091_);
lean_dec_ref(v___x_5133_);
v_toCold_5134_ = lean_ctor_get(v_a_5099_, 0);
v_options_5135_ = lean_ctor_get(v_toCold_5134_, 2);
v_hasTrace_5136_ = lean_ctor_get_uint8(v_options_5135_, sizeof(void*)*1);
if (v_hasTrace_5136_ == 0)
{
v___y_5116_ = v_a_5091_;
v___y_5117_ = v_a_5092_;
v___y_5118_ = v_a_5093_;
v___y_5119_ = v_a_5094_;
v___y_5120_ = v_a_5095_;
v___y_5121_ = v_a_5096_;
v___y_5122_ = v_a_5097_;
v___y_5123_ = v_a_5098_;
v___y_5124_ = v_a_5099_;
v___y_5125_ = v_a_5100_;
goto v___jp_5115_;
}
else
{
lean_object* v_inheritedTraceOptions_5137_; lean_object* v___x_5138_; lean_object* v___x_5139_; uint8_t v___x_5140_; 
v_inheritedTraceOptions_5137_ = lean_ctor_get(v_toCold_5134_, 11);
v___x_5138_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__3));
v___x_5139_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4, &l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__4);
v___x_5140_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_5137_, v_options_5135_, v___x_5139_);
if (v___x_5140_ == 0)
{
v___y_5116_ = v_a_5091_;
v___y_5117_ = v_a_5092_;
v___y_5118_ = v_a_5093_;
v___y_5119_ = v_a_5094_;
v___y_5120_ = v_a_5095_;
v___y_5121_ = v_a_5096_;
v___y_5122_ = v_a_5097_;
v___y_5123_ = v_a_5098_;
v___y_5124_ = v_a_5099_;
v___y_5125_ = v_a_5100_;
goto v___jp_5115_;
}
else
{
lean_object* v___x_5141_; 
v___x_5141_ = l_Lean_Meta_Grind_updateLastTag(v_a_5091_, v_a_5092_, v_a_5093_, v_a_5094_, v_a_5095_, v_a_5096_, v_a_5097_, v_a_5098_, v_a_5099_, v_a_5100_);
if (lean_obj_tag(v___x_5141_) == 0)
{
lean_object* v___x_5142_; lean_object* v___x_5143_; 
lean_dec_ref_known(v___x_5141_, 1);
lean_inc_ref(v_fact_5088_);
v___x_5142_ = l_Lean_MessageData_ofExpr(v_fact_5088_);
v___x_5143_ = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__1___redArg(v___x_5138_, v___x_5142_, v_a_5097_, v_a_5098_, v_a_5099_, v_a_5100_);
if (lean_obj_tag(v___x_5143_) == 0)
{
lean_dec_ref_known(v___x_5143_, 1);
v___y_5116_ = v_a_5091_;
v___y_5117_ = v_a_5092_;
v___y_5118_ = v_a_5093_;
v___y_5119_ = v_a_5094_;
v___y_5120_ = v_a_5095_;
v___y_5121_ = v_a_5096_;
v___y_5122_ = v_a_5097_;
v___y_5123_ = v_a_5098_;
v___y_5124_ = v_a_5099_;
v___y_5125_ = v_a_5100_;
goto v___jp_5115_;
}
else
{
lean_dec(v_generation_5090_);
lean_dec_ref(v_proof_5089_);
lean_dec_ref(v_fact_5088_);
return v___x_5143_;
}
}
else
{
lean_dec(v_generation_5090_);
lean_dec_ref(v_proof_5089_);
lean_dec_ref(v_fact_5088_);
return v___x_5141_;
}
}
}
v___jp_5102_:
{
uint8_t v___x_5113_; lean_object* v___x_5114_; 
v___x_5113_ = 0;
v___x_5114_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_5089_, v_generation_5090_, v_fact_5088_, v___x_5113_, v___y_5103_, v___y_5104_, v___y_5105_, v___y_5106_, v___y_5107_, v___y_5108_, v___y_5109_, v___y_5110_, v___y_5111_, v___y_5112_);
return v___x_5114_;
}
v___jp_5115_:
{
lean_object* v___x_5126_; uint8_t v___x_5127_; 
v___x_5126_ = l_Lean_Expr_cleanupAnnotations(v_fact_5088_);
v___x_5127_ = l_Lean_Expr_isApp(v___x_5126_);
if (v___x_5127_ == 0)
{
lean_dec_ref(v___x_5126_);
v___y_5103_ = v___y_5116_;
v___y_5104_ = v___y_5117_;
v___y_5105_ = v___y_5118_;
v___y_5106_ = v___y_5119_;
v___y_5107_ = v___y_5120_;
v___y_5108_ = v___y_5121_;
v___y_5109_ = v___y_5122_;
v___y_5110_ = v___y_5123_;
v___y_5111_ = v___y_5124_;
v___y_5112_ = v___y_5125_;
goto v___jp_5102_;
}
else
{
lean_object* v___x_5128_; lean_object* v___x_5129_; uint8_t v___x_5130_; 
v___x_5128_ = l_Lean_Expr_appFnCleanup___redArg(v___x_5126_);
v___x_5129_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___closed__1));
v___x_5130_ = l_Lean_Expr_isConstOf(v___x_5128_, v___x_5129_);
lean_dec_ref(v___x_5128_);
if (v___x_5130_ == 0)
{
lean_dec_ref(v___x_5126_);
v___y_5103_ = v___y_5116_;
v___y_5104_ = v___y_5117_;
v___y_5105_ = v___y_5118_;
v___y_5106_ = v___y_5119_;
v___y_5107_ = v___y_5120_;
v___y_5108_ = v___y_5121_;
v___y_5109_ = v___y_5122_;
v___y_5110_ = v___y_5123_;
v___y_5111_ = v___y_5124_;
v___y_5112_ = v___y_5125_;
goto v___jp_5102_;
}
else
{
lean_object* v_arg_5131_; lean_object* v___x_5132_; 
lean_dec_ref(v_fact_5088_);
v_arg_5131_ = lean_ctor_get(v___x_5126_, 1);
lean_inc_ref(v_arg_5131_);
lean_dec_ref(v___x_5126_);
v___x_5132_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep_go(v_proof_5089_, v_generation_5090_, v_arg_5131_, v___x_5130_, v___y_5116_, v___y_5117_, v___y_5118_, v___y_5119_, v___y_5120_, v___y_5121_, v___y_5122_, v___y_5123_, v___y_5124_, v___y_5125_);
return v___x_5132_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep___boxed(lean_object* v_fact_5144_, lean_object* v_proof_5145_, lean_object* v_generation_5146_, lean_object* v_a_5147_, lean_object* v_a_5148_, lean_object* v_a_5149_, lean_object* v_a_5150_, lean_object* v_a_5151_, lean_object* v_a_5152_, lean_object* v_a_5153_, lean_object* v_a_5154_, lean_object* v_a_5155_, lean_object* v_a_5156_, lean_object* v_a_5157_){
_start:
{
lean_object* v_res_5158_; 
v_res_5158_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_fact_5144_, v_proof_5145_, v_generation_5146_, v_a_5147_, v_a_5148_, v_a_5149_, v_a_5150_, v_a_5151_, v_a_5152_, v_a_5153_, v_a_5154_, v_a_5155_, v_a_5156_);
lean_dec(v_a_5156_);
lean_dec_ref(v_a_5155_);
lean_dec(v_a_5154_);
lean_dec_ref(v_a_5153_);
lean_dec(v_a_5152_);
lean_dec_ref(v_a_5151_);
lean_dec(v_a_5150_);
lean_dec_ref(v_a_5149_);
lean_dec(v_a_5148_);
lean_dec(v_a_5147_);
return v_res_5158_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(lean_object* v___y_5162_, lean_object* v___y_5163_, lean_object* v___y_5164_, lean_object* v___y_5165_, lean_object* v___y_5166_, lean_object* v___y_5167_, lean_object* v___y_5168_, lean_object* v___y_5169_, lean_object* v___y_5170_, lean_object* v___y_5171_){
_start:
{
lean_object* v___x_5173_; 
v___x_5173_ = l_Lean_Meta_Grind_isInconsistent___redArg(v___y_5162_);
if (lean_obj_tag(v___x_5173_) == 0)
{
lean_object* v_a_5174_; uint8_t v___x_5175_; 
v_a_5174_ = lean_ctor_get(v___x_5173_, 0);
lean_inc(v_a_5174_);
lean_dec_ref_known(v___x_5173_, 1);
v___x_5175_ = lean_unbox(v_a_5174_);
if (v___x_5175_ == 0)
{
lean_object* v___x_5176_; lean_object* v___x_5177_; 
v___x_5176_ = ((lean_object*)(l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_removeParents_spec__2___redArg___closed__0));
v___x_5177_ = l_Lean_Core_checkSystem(v___x_5176_, v___y_5170_, v___y_5171_);
if (lean_obj_tag(v___x_5177_) == 0)
{
lean_object* v___x_5178_; 
lean_dec_ref_known(v___x_5177_, 1);
v___x_5178_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_popToProcess_x3f___redArg(v___y_5162_);
if (lean_obj_tag(v___x_5178_) == 0)
{
lean_object* v_a_5179_; lean_object* v___x_5181_; uint8_t v_isShared_5182_; uint8_t v_isSharedCheck_5277_; 
v_a_5179_ = lean_ctor_get(v___x_5178_, 0);
v_isSharedCheck_5277_ = !lean_is_exclusive(v___x_5178_);
if (v_isSharedCheck_5277_ == 0)
{
v___x_5181_ = v___x_5178_;
v_isShared_5182_ = v_isSharedCheck_5277_;
goto v_resetjp_5180_;
}
else
{
lean_inc(v_a_5179_);
lean_dec(v___x_5178_);
v___x_5181_ = lean_box(0);
v_isShared_5182_ = v_isSharedCheck_5277_;
goto v_resetjp_5180_;
}
v_resetjp_5180_:
{
if (lean_obj_tag(v_a_5179_) == 1)
{
lean_object* v_val_5183_; 
lean_del_object(v___x_5181_);
v_val_5183_ = lean_ctor_get(v_a_5179_, 0);
lean_inc(v_val_5183_);
lean_dec_ref_known(v_a_5179_, 1);
switch(lean_obj_tag(v_val_5183_))
{
case 0:
{
lean_object* v_lhs_5184_; lean_object* v_rhs_5185_; lean_object* v_proof_5186_; uint8_t v_isHEq_5187_; lean_object* v___x_5188_; 
lean_dec(v_a_5174_);
v_lhs_5184_ = lean_ctor_get(v_val_5183_, 0);
lean_inc_ref(v_lhs_5184_);
v_rhs_5185_ = lean_ctor_get(v_val_5183_, 1);
lean_inc_ref(v_rhs_5185_);
v_proof_5186_ = lean_ctor_get(v_val_5183_, 2);
lean_inc_ref(v_proof_5186_);
v_isHEq_5187_ = lean_ctor_get_uint8(v_val_5183_, sizeof(void*)*3);
lean_dec_ref_known(v_val_5183_, 3);
v___x_5188_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_5184_, v_rhs_5185_, v_proof_5186_, v_isHEq_5187_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
if (lean_obj_tag(v___x_5188_) == 0)
{
lean_dec_ref_known(v___x_5188_, 1);
goto _start;
}
else
{
lean_object* v_a_5190_; lean_object* v___x_5192_; uint8_t v_isShared_5193_; uint8_t v_isSharedCheck_5197_; 
v_a_5190_ = lean_ctor_get(v___x_5188_, 0);
v_isSharedCheck_5197_ = !lean_is_exclusive(v___x_5188_);
if (v_isSharedCheck_5197_ == 0)
{
v___x_5192_ = v___x_5188_;
v_isShared_5193_ = v_isSharedCheck_5197_;
goto v_resetjp_5191_;
}
else
{
lean_inc(v_a_5190_);
lean_dec(v___x_5188_);
v___x_5192_ = lean_box(0);
v_isShared_5193_ = v_isSharedCheck_5197_;
goto v_resetjp_5191_;
}
v_resetjp_5191_:
{
lean_object* v___x_5195_; 
if (v_isShared_5193_ == 0)
{
v___x_5195_ = v___x_5192_;
goto v_reusejp_5194_;
}
else
{
lean_object* v_reuseFailAlloc_5196_; 
v_reuseFailAlloc_5196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5196_, 0, v_a_5190_);
v___x_5195_ = v_reuseFailAlloc_5196_;
goto v_reusejp_5194_;
}
v_reusejp_5194_:
{
return v___x_5195_;
}
}
}
}
case 1:
{
lean_object* v_prop_5198_; lean_object* v_proof_5199_; lean_object* v_generation_5200_; lean_object* v___x_5201_; 
lean_dec(v_a_5174_);
v_prop_5198_ = lean_ctor_get(v_val_5183_, 0);
lean_inc_ref(v_prop_5198_);
v_proof_5199_ = lean_ctor_get(v_val_5183_, 1);
lean_inc_ref(v_proof_5199_);
v_generation_5200_ = lean_ctor_get(v_val_5183_, 2);
lean_inc(v_generation_5200_);
lean_dec_ref_known(v_val_5183_, 3);
v___x_5201_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_prop_5198_, v_proof_5199_, v_generation_5200_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
if (lean_obj_tag(v___x_5201_) == 0)
{
lean_dec_ref_known(v___x_5201_, 1);
goto _start;
}
else
{
lean_object* v_a_5203_; lean_object* v___x_5205_; uint8_t v_isShared_5206_; uint8_t v_isSharedCheck_5210_; 
v_a_5203_ = lean_ctor_get(v___x_5201_, 0);
v_isSharedCheck_5210_ = !lean_is_exclusive(v___x_5201_);
if (v_isSharedCheck_5210_ == 0)
{
v___x_5205_ = v___x_5201_;
v_isShared_5206_ = v_isSharedCheck_5210_;
goto v_resetjp_5204_;
}
else
{
lean_inc(v_a_5203_);
lean_dec(v___x_5201_);
v___x_5205_ = lean_box(0);
v_isShared_5206_ = v_isSharedCheck_5210_;
goto v_resetjp_5204_;
}
v_resetjp_5204_:
{
lean_object* v___x_5208_; 
if (v_isShared_5206_ == 0)
{
v___x_5208_ = v___x_5205_;
goto v_reusejp_5207_;
}
else
{
lean_object* v_reuseFailAlloc_5209_; 
v_reuseFailAlloc_5209_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5209_, 0, v_a_5203_);
v___x_5208_ = v_reuseFailAlloc_5209_;
goto v_reusejp_5207_;
}
v_reusejp_5207_:
{
return v___x_5208_;
}
}
}
}
case 2:
{
lean_object* v_e_5211_; lean_object* v___x_5212_; 
lean_dec(v_a_5174_);
v_e_5211_ = lean_ctor_get(v_val_5183_, 0);
lean_inc_ref(v_e_5211_);
lean_dec_ref_known(v_val_5183_, 1);
v___x_5212_ = l_Lean_Meta_Grind_propagateUp(v_e_5211_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
if (lean_obj_tag(v___x_5212_) == 0)
{
lean_dec_ref_known(v___x_5212_, 1);
goto _start;
}
else
{
lean_object* v_a_5214_; lean_object* v___x_5216_; uint8_t v_isShared_5217_; uint8_t v_isSharedCheck_5221_; 
v_a_5214_ = lean_ctor_get(v___x_5212_, 0);
v_isSharedCheck_5221_ = !lean_is_exclusive(v___x_5212_);
if (v_isSharedCheck_5221_ == 0)
{
v___x_5216_ = v___x_5212_;
v_isShared_5217_ = v_isSharedCheck_5221_;
goto v_resetjp_5215_;
}
else
{
lean_inc(v_a_5214_);
lean_dec(v___x_5212_);
v___x_5216_ = lean_box(0);
v_isShared_5217_ = v_isSharedCheck_5221_;
goto v_resetjp_5215_;
}
v_resetjp_5215_:
{
lean_object* v___x_5219_; 
if (v_isShared_5217_ == 0)
{
v___x_5219_ = v___x_5216_;
goto v_reusejp_5218_;
}
else
{
lean_object* v_reuseFailAlloc_5220_; 
v_reuseFailAlloc_5220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5220_, 0, v_a_5214_);
v___x_5219_ = v_reuseFailAlloc_5220_;
goto v_reusejp_5218_;
}
v_reusejp_5218_:
{
return v___x_5219_;
}
}
}
}
case 3:
{
lean_object* v_lhs_5222_; lean_object* v_rhs_5223_; lean_object* v_proof_5224_; lean_object* v_generation_5225_; lean_object* v___x_5226_; lean_object* v___x_5227_; 
v_lhs_5222_ = lean_ctor_get(v_val_5183_, 0);
lean_inc_ref(v_lhs_5222_);
v_rhs_5223_ = lean_ctor_get(v_val_5183_, 1);
lean_inc_ref_n(v_rhs_5223_, 2);
v_proof_5224_ = lean_ctor_get(v_val_5183_, 2);
lean_inc_ref(v_proof_5224_);
v_generation_5225_ = lean_ctor_get(v_val_5183_, 3);
lean_inc(v_generation_5225_);
lean_dec_ref_known(v_val_5183_, 4);
v___x_5226_ = lean_box(0);
v___x_5227_ = lean_grind_internalize(v_rhs_5223_, v_generation_5225_, v___x_5226_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
if (lean_obj_tag(v___x_5227_) == 0)
{
uint8_t v___x_5228_; lean_object* v___x_5229_; 
lean_dec_ref_known(v___x_5227_, 1);
v___x_5228_ = lean_unbox(v_a_5174_);
lean_dec(v_a_5174_);
v___x_5229_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addEqStep(v_lhs_5222_, v_rhs_5223_, v_proof_5224_, v___x_5228_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
if (lean_obj_tag(v___x_5229_) == 0)
{
lean_dec_ref_known(v___x_5229_, 1);
goto _start;
}
else
{
lean_object* v_a_5231_; lean_object* v___x_5233_; uint8_t v_isShared_5234_; uint8_t v_isSharedCheck_5238_; 
v_a_5231_ = lean_ctor_get(v___x_5229_, 0);
v_isSharedCheck_5238_ = !lean_is_exclusive(v___x_5229_);
if (v_isSharedCheck_5238_ == 0)
{
v___x_5233_ = v___x_5229_;
v_isShared_5234_ = v_isSharedCheck_5238_;
goto v_resetjp_5232_;
}
else
{
lean_inc(v_a_5231_);
lean_dec(v___x_5229_);
v___x_5233_ = lean_box(0);
v_isShared_5234_ = v_isSharedCheck_5238_;
goto v_resetjp_5232_;
}
v_resetjp_5232_:
{
lean_object* v___x_5236_; 
if (v_isShared_5234_ == 0)
{
v___x_5236_ = v___x_5233_;
goto v_reusejp_5235_;
}
else
{
lean_object* v_reuseFailAlloc_5237_; 
v_reuseFailAlloc_5237_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5237_, 0, v_a_5231_);
v___x_5236_ = v_reuseFailAlloc_5237_;
goto v_reusejp_5235_;
}
v_reusejp_5235_:
{
return v___x_5236_;
}
}
}
}
else
{
lean_object* v_a_5239_; lean_object* v___x_5241_; uint8_t v_isShared_5242_; uint8_t v_isSharedCheck_5246_; 
lean_dec_ref(v_proof_5224_);
lean_dec_ref(v_rhs_5223_);
lean_dec_ref(v_lhs_5222_);
lean_dec(v_a_5174_);
v_a_5239_ = lean_ctor_get(v___x_5227_, 0);
v_isSharedCheck_5246_ = !lean_is_exclusive(v___x_5227_);
if (v_isSharedCheck_5246_ == 0)
{
v___x_5241_ = v___x_5227_;
v_isShared_5242_ = v_isSharedCheck_5246_;
goto v_resetjp_5240_;
}
else
{
lean_inc(v_a_5239_);
lean_dec(v___x_5227_);
v___x_5241_ = lean_box(0);
v_isShared_5242_ = v_isSharedCheck_5246_;
goto v_resetjp_5240_;
}
v_resetjp_5240_:
{
lean_object* v___x_5244_; 
if (v_isShared_5242_ == 0)
{
v___x_5244_ = v___x_5241_;
goto v_reusejp_5243_;
}
else
{
lean_object* v_reuseFailAlloc_5245_; 
v_reuseFailAlloc_5245_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5245_, 0, v_a_5239_);
v___x_5244_ = v_reuseFailAlloc_5245_;
goto v_reusejp_5243_;
}
v_reusejp_5243_:
{
return v___x_5244_;
}
}
}
}
case 4:
{
lean_object* v_solverId_5247_; lean_object* v_lhs_5248_; lean_object* v_rhs_5249_; lean_object* v___x_5250_; 
lean_dec(v_a_5174_);
v_solverId_5247_ = lean_ctor_get(v_val_5183_, 0);
lean_inc(v_solverId_5247_);
v_lhs_5248_ = lean_ctor_get(v_val_5183_, 1);
lean_inc_ref(v_lhs_5248_);
v_rhs_5249_ = lean_ctor_get(v_val_5183_, 2);
lean_inc_ref(v_rhs_5249_);
lean_dec_ref_known(v_val_5183_, 3);
v___x_5250_ = l_Lean_Meta_Grind_Solvers_newEq(v_solverId_5247_, v_lhs_5248_, v_rhs_5249_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
lean_dec(v_solverId_5247_);
if (lean_obj_tag(v___x_5250_) == 0)
{
lean_dec_ref_known(v___x_5250_, 1);
goto _start;
}
else
{
lean_object* v_a_5252_; lean_object* v___x_5254_; uint8_t v_isShared_5255_; uint8_t v_isSharedCheck_5259_; 
v_a_5252_ = lean_ctor_get(v___x_5250_, 0);
v_isSharedCheck_5259_ = !lean_is_exclusive(v___x_5250_);
if (v_isSharedCheck_5259_ == 0)
{
v___x_5254_ = v___x_5250_;
v_isShared_5255_ = v_isSharedCheck_5259_;
goto v_resetjp_5253_;
}
else
{
lean_inc(v_a_5252_);
lean_dec(v___x_5250_);
v___x_5254_ = lean_box(0);
v_isShared_5255_ = v_isSharedCheck_5259_;
goto v_resetjp_5253_;
}
v_resetjp_5253_:
{
lean_object* v___x_5257_; 
if (v_isShared_5255_ == 0)
{
v___x_5257_ = v___x_5254_;
goto v_reusejp_5256_;
}
else
{
lean_object* v_reuseFailAlloc_5258_; 
v_reuseFailAlloc_5258_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5258_, 0, v_a_5252_);
v___x_5257_ = v_reuseFailAlloc_5258_;
goto v_reusejp_5256_;
}
v_reusejp_5256_:
{
return v___x_5257_;
}
}
}
}
default: 
{
lean_object* v_solverId_5260_; lean_object* v_lhs_5261_; lean_object* v_rhs_5262_; lean_object* v___x_5263_; 
lean_dec(v_a_5174_);
v_solverId_5260_ = lean_ctor_get(v_val_5183_, 0);
lean_inc(v_solverId_5260_);
v_lhs_5261_ = lean_ctor_get(v_val_5183_, 1);
lean_inc_ref(v_lhs_5261_);
v_rhs_5262_ = lean_ctor_get(v_val_5183_, 2);
lean_inc_ref(v_rhs_5262_);
lean_dec_ref_known(v_val_5183_, 3);
v___x_5263_ = l_Lean_Meta_Grind_Solvers_newDiseq(v_solverId_5260_, v_lhs_5261_, v_rhs_5262_, v___y_5162_, v___y_5163_, v___y_5164_, v___y_5165_, v___y_5166_, v___y_5167_, v___y_5168_, v___y_5169_, v___y_5170_, v___y_5171_);
lean_dec(v_solverId_5260_);
if (lean_obj_tag(v___x_5263_) == 0)
{
lean_dec_ref_known(v___x_5263_, 1);
goto _start;
}
else
{
lean_object* v_a_5265_; lean_object* v___x_5267_; uint8_t v_isShared_5268_; uint8_t v_isSharedCheck_5272_; 
v_a_5265_ = lean_ctor_get(v___x_5263_, 0);
v_isSharedCheck_5272_ = !lean_is_exclusive(v___x_5263_);
if (v_isSharedCheck_5272_ == 0)
{
v___x_5267_ = v___x_5263_;
v_isShared_5268_ = v_isSharedCheck_5272_;
goto v_resetjp_5266_;
}
else
{
lean_inc(v_a_5265_);
lean_dec(v___x_5263_);
v___x_5267_ = lean_box(0);
v_isShared_5268_ = v_isSharedCheck_5272_;
goto v_resetjp_5266_;
}
v_resetjp_5266_:
{
lean_object* v___x_5270_; 
if (v_isShared_5268_ == 0)
{
v___x_5270_ = v___x_5267_;
goto v_reusejp_5269_;
}
else
{
lean_object* v_reuseFailAlloc_5271_; 
v_reuseFailAlloc_5271_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5271_, 0, v_a_5265_);
v___x_5270_ = v_reuseFailAlloc_5271_;
goto v_reusejp_5269_;
}
v_reusejp_5269_:
{
return v___x_5270_;
}
}
}
}
}
}
else
{
lean_object* v___x_5273_; lean_object* v___x_5275_; 
lean_dec(v_a_5179_);
lean_dec(v_a_5174_);
v___x_5273_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0));
if (v_isShared_5182_ == 0)
{
lean_ctor_set(v___x_5181_, 0, v___x_5273_);
v___x_5275_ = v___x_5181_;
goto v_reusejp_5274_;
}
else
{
lean_object* v_reuseFailAlloc_5276_; 
v_reuseFailAlloc_5276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5276_, 0, v___x_5273_);
v___x_5275_ = v_reuseFailAlloc_5276_;
goto v_reusejp_5274_;
}
v_reusejp_5274_:
{
return v___x_5275_;
}
}
}
}
else
{
lean_object* v_a_5278_; lean_object* v___x_5280_; uint8_t v_isShared_5281_; uint8_t v_isSharedCheck_5285_; 
lean_dec(v_a_5174_);
v_a_5278_ = lean_ctor_get(v___x_5178_, 0);
v_isSharedCheck_5285_ = !lean_is_exclusive(v___x_5178_);
if (v_isSharedCheck_5285_ == 0)
{
v___x_5280_ = v___x_5178_;
v_isShared_5281_ = v_isSharedCheck_5285_;
goto v_resetjp_5279_;
}
else
{
lean_inc(v_a_5278_);
lean_dec(v___x_5178_);
v___x_5280_ = lean_box(0);
v_isShared_5281_ = v_isSharedCheck_5285_;
goto v_resetjp_5279_;
}
v_resetjp_5279_:
{
lean_object* v___x_5283_; 
if (v_isShared_5281_ == 0)
{
v___x_5283_ = v___x_5280_;
goto v_reusejp_5282_;
}
else
{
lean_object* v_reuseFailAlloc_5284_; 
v_reuseFailAlloc_5284_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5284_, 0, v_a_5278_);
v___x_5283_ = v_reuseFailAlloc_5284_;
goto v_reusejp_5282_;
}
v_reusejp_5282_:
{
return v___x_5283_;
}
}
}
}
else
{
lean_object* v_a_5286_; lean_object* v___x_5288_; uint8_t v_isShared_5289_; uint8_t v_isSharedCheck_5293_; 
lean_dec(v_a_5174_);
v_a_5286_ = lean_ctor_get(v___x_5177_, 0);
v_isSharedCheck_5293_ = !lean_is_exclusive(v___x_5177_);
if (v_isSharedCheck_5293_ == 0)
{
v___x_5288_ = v___x_5177_;
v_isShared_5289_ = v_isSharedCheck_5293_;
goto v_resetjp_5287_;
}
else
{
lean_inc(v_a_5286_);
lean_dec(v___x_5177_);
v___x_5288_ = lean_box(0);
v_isShared_5289_ = v_isSharedCheck_5293_;
goto v_resetjp_5287_;
}
v_resetjp_5287_:
{
lean_object* v___x_5291_; 
if (v_isShared_5289_ == 0)
{
v___x_5291_ = v___x_5288_;
goto v_reusejp_5290_;
}
else
{
lean_object* v_reuseFailAlloc_5292_; 
v_reuseFailAlloc_5292_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5292_, 0, v_a_5286_);
v___x_5291_ = v_reuseFailAlloc_5292_;
goto v_reusejp_5290_;
}
v_reusejp_5290_:
{
return v___x_5291_;
}
}
}
}
else
{
lean_object* v___x_5294_; 
lean_dec(v_a_5174_);
v___x_5294_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_resetToProcess___redArg(v___y_5162_);
if (lean_obj_tag(v___x_5294_) == 0)
{
lean_object* v___x_5296_; uint8_t v_isShared_5297_; uint8_t v_isSharedCheck_5302_; 
v_isSharedCheck_5302_ = !lean_is_exclusive(v___x_5294_);
if (v_isSharedCheck_5302_ == 0)
{
lean_object* v_unused_5303_; 
v_unused_5303_ = lean_ctor_get(v___x_5294_, 0);
lean_dec(v_unused_5303_);
v___x_5296_ = v___x_5294_;
v_isShared_5297_ = v_isSharedCheck_5302_;
goto v_resetjp_5295_;
}
else
{
lean_dec(v___x_5294_);
v___x_5296_ = lean_box(0);
v_isShared_5297_ = v_isSharedCheck_5302_;
goto v_resetjp_5295_;
}
v_resetjp_5295_:
{
lean_object* v___x_5298_; lean_object* v___x_5300_; 
v___x_5298_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___closed__0));
if (v_isShared_5297_ == 0)
{
lean_ctor_set(v___x_5296_, 0, v___x_5298_);
v___x_5300_ = v___x_5296_;
goto v_reusejp_5299_;
}
else
{
lean_object* v_reuseFailAlloc_5301_; 
v_reuseFailAlloc_5301_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5301_, 0, v___x_5298_);
v___x_5300_ = v_reuseFailAlloc_5301_;
goto v_reusejp_5299_;
}
v_reusejp_5299_:
{
return v___x_5300_;
}
}
}
else
{
lean_object* v_a_5304_; lean_object* v___x_5306_; uint8_t v_isShared_5307_; uint8_t v_isSharedCheck_5311_; 
v_a_5304_ = lean_ctor_get(v___x_5294_, 0);
v_isSharedCheck_5311_ = !lean_is_exclusive(v___x_5294_);
if (v_isSharedCheck_5311_ == 0)
{
v___x_5306_ = v___x_5294_;
v_isShared_5307_ = v_isSharedCheck_5311_;
goto v_resetjp_5305_;
}
else
{
lean_inc(v_a_5304_);
lean_dec(v___x_5294_);
v___x_5306_ = lean_box(0);
v_isShared_5307_ = v_isSharedCheck_5311_;
goto v_resetjp_5305_;
}
v_resetjp_5305_:
{
lean_object* v___x_5309_; 
if (v_isShared_5307_ == 0)
{
v___x_5309_ = v___x_5306_;
goto v_reusejp_5308_;
}
else
{
lean_object* v_reuseFailAlloc_5310_; 
v_reuseFailAlloc_5310_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5310_, 0, v_a_5304_);
v___x_5309_ = v_reuseFailAlloc_5310_;
goto v_reusejp_5308_;
}
v_reusejp_5308_:
{
return v___x_5309_;
}
}
}
}
}
else
{
lean_object* v_a_5312_; lean_object* v___x_5314_; uint8_t v_isShared_5315_; uint8_t v_isSharedCheck_5319_; 
v_a_5312_ = lean_ctor_get(v___x_5173_, 0);
v_isSharedCheck_5319_ = !lean_is_exclusive(v___x_5173_);
if (v_isSharedCheck_5319_ == 0)
{
v___x_5314_ = v___x_5173_;
v_isShared_5315_ = v_isSharedCheck_5319_;
goto v_resetjp_5313_;
}
else
{
lean_inc(v_a_5312_);
lean_dec(v___x_5173_);
v___x_5314_ = lean_box(0);
v_isShared_5315_ = v_isSharedCheck_5319_;
goto v_resetjp_5313_;
}
v_resetjp_5313_:
{
lean_object* v___x_5317_; 
if (v_isShared_5315_ == 0)
{
v___x_5317_ = v___x_5314_;
goto v_reusejp_5316_;
}
else
{
lean_object* v_reuseFailAlloc_5318_; 
v_reuseFailAlloc_5318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5318_, 0, v_a_5312_);
v___x_5317_ = v_reuseFailAlloc_5318_;
goto v_reusejp_5316_;
}
v_reusejp_5316_:
{
return v___x_5317_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg___boxed(lean_object* v___y_5320_, lean_object* v___y_5321_, lean_object* v___y_5322_, lean_object* v___y_5323_, lean_object* v___y_5324_, lean_object* v___y_5325_, lean_object* v___y_5326_, lean_object* v___y_5327_, lean_object* v___y_5328_, lean_object* v___y_5329_, lean_object* v___y_5330_){
_start:
{
lean_object* v_res_5331_; 
v_res_5331_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v___y_5320_, v___y_5321_, v___y_5322_, v___y_5323_, v___y_5324_, v___y_5325_, v___y_5326_, v___y_5327_, v___y_5328_, v___y_5329_);
lean_dec(v___y_5329_);
lean_dec_ref(v___y_5328_);
lean_dec(v___y_5327_);
lean_dec_ref(v___y_5326_);
lean_dec(v___y_5325_);
lean_dec_ref(v___y_5324_);
lean_dec(v___y_5323_);
lean_dec_ref(v___y_5322_);
lean_dec(v___y_5321_);
lean_dec(v___y_5320_);
return v_res_5331_;
}
}
LEAN_EXPORT lean_object* lean_grind_process_to_do(lean_object* v_a_5332_, lean_object* v_a_5333_, lean_object* v_a_5334_, lean_object* v_a_5335_, lean_object* v_a_5336_, lean_object* v_a_5337_, lean_object* v_a_5338_, lean_object* v_a_5339_, lean_object* v_a_5340_, lean_object* v_a_5341_){
_start:
{
lean_object* v___x_5343_; lean_object* v___x_5344_; 
v___x_5343_ = lean_box(0);
v___x_5344_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v_a_5332_, v_a_5333_, v_a_5334_, v_a_5335_, v_a_5336_, v_a_5337_, v_a_5338_, v_a_5339_, v_a_5340_, v_a_5341_);
if (lean_obj_tag(v___x_5344_) == 0)
{
lean_object* v_a_5345_; lean_object* v___x_5347_; uint8_t v_isShared_5348_; uint8_t v_isSharedCheck_5357_; 
v_a_5345_ = lean_ctor_get(v___x_5344_, 0);
v_isSharedCheck_5357_ = !lean_is_exclusive(v___x_5344_);
if (v_isSharedCheck_5357_ == 0)
{
v___x_5347_ = v___x_5344_;
v_isShared_5348_ = v_isSharedCheck_5357_;
goto v_resetjp_5346_;
}
else
{
lean_inc(v_a_5345_);
lean_dec(v___x_5344_);
v___x_5347_ = lean_box(0);
v_isShared_5348_ = v_isSharedCheck_5357_;
goto v_resetjp_5346_;
}
v_resetjp_5346_:
{
lean_object* v_fst_5349_; 
v_fst_5349_ = lean_ctor_get(v_a_5345_, 0);
lean_inc(v_fst_5349_);
lean_dec(v_a_5345_);
if (lean_obj_tag(v_fst_5349_) == 0)
{
lean_object* v___x_5351_; 
if (v_isShared_5348_ == 0)
{
lean_ctor_set(v___x_5347_, 0, v___x_5343_);
v___x_5351_ = v___x_5347_;
goto v_reusejp_5350_;
}
else
{
lean_object* v_reuseFailAlloc_5352_; 
v_reuseFailAlloc_5352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5352_, 0, v___x_5343_);
v___x_5351_ = v_reuseFailAlloc_5352_;
goto v_reusejp_5350_;
}
v_reusejp_5350_:
{
return v___x_5351_;
}
}
else
{
lean_object* v_val_5353_; lean_object* v___x_5355_; 
v_val_5353_ = lean_ctor_get(v_fst_5349_, 0);
lean_inc(v_val_5353_);
lean_dec_ref_known(v_fst_5349_, 1);
if (v_isShared_5348_ == 0)
{
lean_ctor_set(v___x_5347_, 0, v_val_5353_);
v___x_5355_ = v___x_5347_;
goto v_reusejp_5354_;
}
else
{
lean_object* v_reuseFailAlloc_5356_; 
v_reuseFailAlloc_5356_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5356_, 0, v_val_5353_);
v___x_5355_ = v_reuseFailAlloc_5356_;
goto v_reusejp_5354_;
}
v_reusejp_5354_:
{
return v___x_5355_;
}
}
}
}
else
{
lean_object* v_a_5358_; lean_object* v___x_5360_; uint8_t v_isShared_5361_; uint8_t v_isSharedCheck_5365_; 
v_a_5358_ = lean_ctor_get(v___x_5344_, 0);
v_isSharedCheck_5365_ = !lean_is_exclusive(v___x_5344_);
if (v_isSharedCheck_5365_ == 0)
{
v___x_5360_ = v___x_5344_;
v_isShared_5361_ = v_isSharedCheck_5365_;
goto v_resetjp_5359_;
}
else
{
lean_inc(v_a_5358_);
lean_dec(v___x_5344_);
v___x_5360_ = lean_box(0);
v_isShared_5361_ = v_isSharedCheck_5365_;
goto v_resetjp_5359_;
}
v_resetjp_5359_:
{
lean_object* v___x_5363_; 
if (v_isShared_5361_ == 0)
{
v___x_5363_ = v___x_5360_;
goto v_reusejp_5362_;
}
else
{
lean_object* v_reuseFailAlloc_5364_; 
v_reuseFailAlloc_5364_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5364_, 0, v_a_5358_);
v___x_5363_ = v_reuseFailAlloc_5364_;
goto v_reusejp_5362_;
}
v_reusejp_5362_:
{
return v___x_5363_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl___boxed(lean_object* v_a_5366_, lean_object* v_a_5367_, lean_object* v_a_5368_, lean_object* v_a_5369_, lean_object* v_a_5370_, lean_object* v_a_5371_, lean_object* v_a_5372_, lean_object* v_a_5373_, lean_object* v_a_5374_, lean_object* v_a_5375_, lean_object* v_a_5376_){
_start:
{
lean_object* v_res_5377_; 
v_res_5377_ = lean_grind_process_to_do(v_a_5366_, v_a_5367_, v_a_5368_, v_a_5369_, v_a_5370_, v_a_5371_, v_a_5372_, v_a_5373_, v_a_5374_, v_a_5375_);
lean_dec(v_a_5375_);
lean_dec_ref(v_a_5374_);
lean_dec(v_a_5373_);
lean_dec_ref(v_a_5372_);
lean_dec(v_a_5371_);
lean_dec_ref(v_a_5370_);
lean_dec(v_a_5369_);
lean_dec_ref(v_a_5368_);
lean_dec(v_a_5367_);
lean_dec(v_a_5366_);
return v_res_5377_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0(lean_object* v_inst_5378_, lean_object* v_a_5379_, lean_object* v___y_5380_, lean_object* v___y_5381_, lean_object* v___y_5382_, lean_object* v___y_5383_, lean_object* v___y_5384_, lean_object* v___y_5385_, lean_object* v___y_5386_, lean_object* v___y_5387_, lean_object* v___y_5388_, lean_object* v___y_5389_){
_start:
{
lean_object* v___x_5391_; 
v___x_5391_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___redArg(v___y_5380_, v___y_5381_, v___y_5382_, v___y_5383_, v___y_5384_, v___y_5385_, v___y_5386_, v___y_5387_, v___y_5388_, v___y_5389_);
return v___x_5391_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0___boxed(lean_object* v_inst_5392_, lean_object* v_a_5393_, lean_object* v___y_5394_, lean_object* v___y_5395_, lean_object* v___y_5396_, lean_object* v___y_5397_, lean_object* v___y_5398_, lean_object* v___y_5399_, lean_object* v___y_5400_, lean_object* v___y_5401_, lean_object* v___y_5402_, lean_object* v___y_5403_, lean_object* v___y_5404_){
_start:
{
lean_object* v_res_5405_; 
v_res_5405_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_processToDoImpl_spec__0(v_inst_5392_, v_a_5393_, v___y_5394_, v___y_5395_, v___y_5396_, v___y_5397_, v___y_5398_, v___y_5399_, v___y_5400_, v___y_5401_, v___y_5402_, v___y_5403_);
lean_dec(v___y_5403_);
lean_dec_ref(v___y_5402_);
lean_dec(v___y_5401_);
lean_dec_ref(v___y_5400_);
lean_dec(v___y_5399_);
lean_dec_ref(v___y_5398_);
lean_dec(v___y_5397_);
lean_dec_ref(v___y_5396_);
lean_dec(v___y_5395_);
lean_dec(v___y_5394_);
lean_dec_ref(v_a_5393_);
return v_res_5405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_add(lean_object* v_fact_5406_, lean_object* v_proof_5407_, lean_object* v_generation_5408_, lean_object* v_a_5409_, lean_object* v_a_5410_, lean_object* v_a_5411_, lean_object* v_a_5412_, lean_object* v_a_5413_, lean_object* v_a_5414_, lean_object* v_a_5415_, lean_object* v_a_5416_, lean_object* v_a_5417_, lean_object* v_a_5418_){
_start:
{
uint8_t v___x_5420_; 
v___x_5420_ = l_Lean_Expr_isTrue(v_fact_5406_);
if (v___x_5420_ == 0)
{
lean_object* v___x_5421_; 
v___x_5421_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_5409_);
if (lean_obj_tag(v___x_5421_) == 0)
{
lean_object* v_a_5422_; lean_object* v___x_5424_; uint8_t v_isShared_5425_; uint8_t v_isSharedCheck_5452_; 
v_a_5422_ = lean_ctor_get(v___x_5421_, 0);
v_isSharedCheck_5452_ = !lean_is_exclusive(v___x_5421_);
if (v_isSharedCheck_5452_ == 0)
{
v___x_5424_ = v___x_5421_;
v_isShared_5425_ = v_isSharedCheck_5452_;
goto v_resetjp_5423_;
}
else
{
lean_inc(v_a_5422_);
lean_dec(v___x_5421_);
v___x_5424_ = lean_box(0);
v_isShared_5425_ = v_isSharedCheck_5452_;
goto v_resetjp_5423_;
}
v_resetjp_5423_:
{
uint8_t v___x_5426_; 
v___x_5426_ = lean_unbox(v_a_5422_);
lean_dec(v_a_5422_);
if (v___x_5426_ == 0)
{
lean_object* v___x_5427_; 
lean_del_object(v___x_5424_);
v___x_5427_ = lean_grind_process_to_do(v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_, v_a_5413_, v_a_5414_, v_a_5415_, v_a_5416_, v_a_5417_, v_a_5418_);
if (lean_obj_tag(v___x_5427_) == 0)
{
lean_object* v___x_5428_; 
lean_dec_ref_known(v___x_5427_, 1);
v___x_5428_ = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_5409_);
if (lean_obj_tag(v___x_5428_) == 0)
{
lean_object* v_a_5429_; lean_object* v___x_5431_; uint8_t v_isShared_5432_; uint8_t v_isSharedCheck_5439_; 
v_a_5429_ = lean_ctor_get(v___x_5428_, 0);
v_isSharedCheck_5439_ = !lean_is_exclusive(v___x_5428_);
if (v_isSharedCheck_5439_ == 0)
{
v___x_5431_ = v___x_5428_;
v_isShared_5432_ = v_isSharedCheck_5439_;
goto v_resetjp_5430_;
}
else
{
lean_inc(v_a_5429_);
lean_dec(v___x_5428_);
v___x_5431_ = lean_box(0);
v_isShared_5432_ = v_isSharedCheck_5439_;
goto v_resetjp_5430_;
}
v_resetjp_5430_:
{
uint8_t v___x_5433_; 
v___x_5433_ = lean_unbox(v_a_5429_);
lean_dec(v_a_5429_);
if (v___x_5433_ == 0)
{
lean_object* v___x_5434_; 
lean_del_object(v___x_5431_);
v___x_5434_ = l___private_Lean_Meta_Tactic_Grind_Core_0__Lean_Meta_Grind_addFactStep(v_fact_5406_, v_proof_5407_, v_generation_5408_, v_a_5409_, v_a_5410_, v_a_5411_, v_a_5412_, v_a_5413_, v_a_5414_, v_a_5415_, v_a_5416_, v_a_5417_, v_a_5418_);
return v___x_5434_;
}
else
{
lean_object* v___x_5435_; lean_object* v___x_5437_; 
lean_dec(v_generation_5408_);
lean_dec_ref(v_proof_5407_);
lean_dec_ref(v_fact_5406_);
v___x_5435_ = lean_box(0);
if (v_isShared_5432_ == 0)
{
lean_ctor_set(v___x_5431_, 0, v___x_5435_);
v___x_5437_ = v___x_5431_;
goto v_reusejp_5436_;
}
else
{
lean_object* v_reuseFailAlloc_5438_; 
v_reuseFailAlloc_5438_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5438_, 0, v___x_5435_);
v___x_5437_ = v_reuseFailAlloc_5438_;
goto v_reusejp_5436_;
}
v_reusejp_5436_:
{
return v___x_5437_;
}
}
}
}
else
{
lean_object* v_a_5440_; lean_object* v___x_5442_; uint8_t v_isShared_5443_; uint8_t v_isSharedCheck_5447_; 
lean_dec(v_generation_5408_);
lean_dec_ref(v_proof_5407_);
lean_dec_ref(v_fact_5406_);
v_a_5440_ = lean_ctor_get(v___x_5428_, 0);
v_isSharedCheck_5447_ = !lean_is_exclusive(v___x_5428_);
if (v_isSharedCheck_5447_ == 0)
{
v___x_5442_ = v___x_5428_;
v_isShared_5443_ = v_isSharedCheck_5447_;
goto v_resetjp_5441_;
}
else
{
lean_inc(v_a_5440_);
lean_dec(v___x_5428_);
v___x_5442_ = lean_box(0);
v_isShared_5443_ = v_isSharedCheck_5447_;
goto v_resetjp_5441_;
}
v_resetjp_5441_:
{
lean_object* v___x_5445_; 
if (v_isShared_5443_ == 0)
{
v___x_5445_ = v___x_5442_;
goto v_reusejp_5444_;
}
else
{
lean_object* v_reuseFailAlloc_5446_; 
v_reuseFailAlloc_5446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5446_, 0, v_a_5440_);
v___x_5445_ = v_reuseFailAlloc_5446_;
goto v_reusejp_5444_;
}
v_reusejp_5444_:
{
return v___x_5445_;
}
}
}
}
else
{
lean_dec(v_generation_5408_);
lean_dec_ref(v_proof_5407_);
lean_dec_ref(v_fact_5406_);
return v___x_5427_;
}
}
else
{
lean_object* v___x_5448_; lean_object* v___x_5450_; 
lean_dec(v_generation_5408_);
lean_dec_ref(v_proof_5407_);
lean_dec_ref(v_fact_5406_);
v___x_5448_ = lean_box(0);
if (v_isShared_5425_ == 0)
{
lean_ctor_set(v___x_5424_, 0, v___x_5448_);
v___x_5450_ = v___x_5424_;
goto v_reusejp_5449_;
}
else
{
lean_object* v_reuseFailAlloc_5451_; 
v_reuseFailAlloc_5451_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5451_, 0, v___x_5448_);
v___x_5450_ = v_reuseFailAlloc_5451_;
goto v_reusejp_5449_;
}
v_reusejp_5449_:
{
return v___x_5450_;
}
}
}
}
else
{
lean_object* v_a_5453_; lean_object* v___x_5455_; uint8_t v_isShared_5456_; uint8_t v_isSharedCheck_5460_; 
lean_dec(v_generation_5408_);
lean_dec_ref(v_proof_5407_);
lean_dec_ref(v_fact_5406_);
v_a_5453_ = lean_ctor_get(v___x_5421_, 0);
v_isSharedCheck_5460_ = !lean_is_exclusive(v___x_5421_);
if (v_isSharedCheck_5460_ == 0)
{
v___x_5455_ = v___x_5421_;
v_isShared_5456_ = v_isSharedCheck_5460_;
goto v_resetjp_5454_;
}
else
{
lean_inc(v_a_5453_);
lean_dec(v___x_5421_);
v___x_5455_ = lean_box(0);
v_isShared_5456_ = v_isSharedCheck_5460_;
goto v_resetjp_5454_;
}
v_resetjp_5454_:
{
lean_object* v___x_5458_; 
if (v_isShared_5456_ == 0)
{
v___x_5458_ = v___x_5455_;
goto v_reusejp_5457_;
}
else
{
lean_object* v_reuseFailAlloc_5459_; 
v_reuseFailAlloc_5459_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5459_, 0, v_a_5453_);
v___x_5458_ = v_reuseFailAlloc_5459_;
goto v_reusejp_5457_;
}
v_reusejp_5457_:
{
return v___x_5458_;
}
}
}
}
else
{
lean_object* v___x_5461_; lean_object* v___x_5462_; 
lean_dec(v_generation_5408_);
lean_dec_ref(v_proof_5407_);
lean_dec_ref(v_fact_5406_);
v___x_5461_ = lean_box(0);
v___x_5462_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5462_, 0, v___x_5461_);
return v___x_5462_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_add___boxed(lean_object* v_fact_5463_, lean_object* v_proof_5464_, lean_object* v_generation_5465_, lean_object* v_a_5466_, lean_object* v_a_5467_, lean_object* v_a_5468_, lean_object* v_a_5469_, lean_object* v_a_5470_, lean_object* v_a_5471_, lean_object* v_a_5472_, lean_object* v_a_5473_, lean_object* v_a_5474_, lean_object* v_a_5475_, lean_object* v_a_5476_){
_start:
{
lean_object* v_res_5477_; 
v_res_5477_ = l_Lean_Meta_Grind_add(v_fact_5463_, v_proof_5464_, v_generation_5465_, v_a_5466_, v_a_5467_, v_a_5468_, v_a_5469_, v_a_5470_, v_a_5471_, v_a_5472_, v_a_5473_, v_a_5474_, v_a_5475_);
lean_dec(v_a_5475_);
lean_dec_ref(v_a_5474_);
lean_dec(v_a_5473_);
lean_dec_ref(v_a_5472_);
lean_dec(v_a_5471_);
lean_dec_ref(v_a_5470_);
lean_dec(v_a_5469_);
lean_dec_ref(v_a_5468_);
lean_dec(v_a_5467_);
lean_dec(v_a_5466_);
return v_res_5477_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addHypothesis(lean_object* v_fvarId_5478_, lean_object* v_generation_5479_, lean_object* v_a_5480_, lean_object* v_a_5481_, lean_object* v_a_5482_, lean_object* v_a_5483_, lean_object* v_a_5484_, lean_object* v_a_5485_, lean_object* v_a_5486_, lean_object* v_a_5487_, lean_object* v_a_5488_, lean_object* v_a_5489_){
_start:
{
lean_object* v___x_5491_; 
lean_inc(v_fvarId_5478_);
v___x_5491_ = l_Lean_FVarId_getType___redArg(v_fvarId_5478_, v_a_5486_, v_a_5488_, v_a_5489_);
if (lean_obj_tag(v___x_5491_) == 0)
{
lean_object* v_a_5492_; lean_object* v___x_5493_; lean_object* v___x_5494_; 
v_a_5492_ = lean_ctor_get(v___x_5491_, 0);
lean_inc(v_a_5492_);
lean_dec_ref_known(v___x_5491_, 1);
v___x_5493_ = l_Lean_mkFVar(v_fvarId_5478_);
v___x_5494_ = l_Lean_Meta_Grind_add(v_a_5492_, v___x_5493_, v_generation_5479_, v_a_5480_, v_a_5481_, v_a_5482_, v_a_5483_, v_a_5484_, v_a_5485_, v_a_5486_, v_a_5487_, v_a_5488_, v_a_5489_);
return v___x_5494_;
}
else
{
lean_object* v_a_5495_; lean_object* v___x_5497_; uint8_t v_isShared_5498_; uint8_t v_isSharedCheck_5502_; 
lean_dec(v_generation_5479_);
lean_dec(v_fvarId_5478_);
v_a_5495_ = lean_ctor_get(v___x_5491_, 0);
v_isSharedCheck_5502_ = !lean_is_exclusive(v___x_5491_);
if (v_isSharedCheck_5502_ == 0)
{
v___x_5497_ = v___x_5491_;
v_isShared_5498_ = v_isSharedCheck_5502_;
goto v_resetjp_5496_;
}
else
{
lean_inc(v_a_5495_);
lean_dec(v___x_5491_);
v___x_5497_ = lean_box(0);
v_isShared_5498_ = v_isSharedCheck_5502_;
goto v_resetjp_5496_;
}
v_resetjp_5496_:
{
lean_object* v___x_5500_; 
if (v_isShared_5498_ == 0)
{
v___x_5500_ = v___x_5497_;
goto v_reusejp_5499_;
}
else
{
lean_object* v_reuseFailAlloc_5501_; 
v_reuseFailAlloc_5501_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5501_, 0, v_a_5495_);
v___x_5500_ = v_reuseFailAlloc_5501_;
goto v_reusejp_5499_;
}
v_reusejp_5499_:
{
return v___x_5500_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_addHypothesis___boxed(lean_object* v_fvarId_5503_, lean_object* v_generation_5504_, lean_object* v_a_5505_, lean_object* v_a_5506_, lean_object* v_a_5507_, lean_object* v_a_5508_, lean_object* v_a_5509_, lean_object* v_a_5510_, lean_object* v_a_5511_, lean_object* v_a_5512_, lean_object* v_a_5513_, lean_object* v_a_5514_, lean_object* v_a_5515_){
_start:
{
lean_object* v_res_5516_; 
v_res_5516_ = l_Lean_Meta_Grind_addHypothesis(v_fvarId_5503_, v_generation_5504_, v_a_5505_, v_a_5506_, v_a_5507_, v_a_5508_, v_a_5509_, v_a_5510_, v_a_5511_, v_a_5512_, v_a_5513_, v_a_5514_);
lean_dec(v_a_5514_);
lean_dec_ref(v_a_5513_);
lean_dec(v_a_5512_);
lean_dec_ref(v_a_5511_);
lean_dec(v_a_5510_);
lean_dec_ref(v_a_5509_);
lean_dec(v_a_5508_);
lean_dec_ref(v_a_5507_);
lean_dec(v_a_5506_);
lean_dec(v_a_5505_);
return v_res_5516_;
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
