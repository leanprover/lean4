// Lean compiler output
// Module: Lean.Meta.Tactic.Contradiction
// Imports: public import Lean.Meta.Tactic.Assumption public import Lean.Meta.Tactic.Cases public import Lean.Meta.Tactic.Apply import Lean.Meta.HasNotBit import Lean.Meta.Tactic.Simp.Rewrite import Lean.Meta.LitValues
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
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
lean_object* l_Lean_stringToMessageData(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_matchHEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_get_size(lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
struct lean_results_1 l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
uint8_t l_Lean_Meta_Simp_isEqnThmHypothesis(lean_object*);
size_t lean_array_size(lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* l_Lean_LocalDecl_fvarId(lean_object*);
struct lean_results_1 l_Lean_MVarId_exfalso(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_apply(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescope(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isEq(lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_hasAssignableMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFalseElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkAbsurd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_refutableHasNotBit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchNe_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_matchNot_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_findLocalDeclWithType_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_floatLitValuesEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
struct lean_results_1 l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
struct lean_results_1 l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
struct lean_results_1 l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Meta_saveState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_StateRefT_x27_lift___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elim"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__1_value),LEAN_SCALAR_PTR_LITERAL(51, 114, 54, 50, 40, 156, 62, 47)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__2_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0___boxed, .m_arity = 7, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__0 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__0_value;
static const lean_closure_object l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_saveState___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__1 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__1_value;
static const lean_closure_object l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*5, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_StateRefT_x27_lift___boxed, .m_arity = 6, .m_num_fixed = 5, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__1_value)} };
static const lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__2 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__2_value;
static const lean_ctor_object l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__2_value),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__0_value)}};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__3 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__3_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___closed__3_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0_value;
static const lean_array_object l_Lean_Meta_ElimEmptyInductive_elim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__0 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed__const__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ElimEmptyInductive_elim___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "contradiction"};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__3 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__3_value;
static const lean_string_object l_Lean_Meta_ElimEmptyInductive_elim___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__2 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__2_value;
static const lean_string_object l_Lean_Meta_ElimEmptyInductive_elim___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__1 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__1_value;
static const lean_ctor_object l_Lean_Meta_ElimEmptyInductive_elim___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__1_value),LEAN_SCALAR_PTR_LITERAL(211, 174, 49, 251, 64, 24, 251, 1)}};
static const lean_ctor_object l_Lean_Meta_ElimEmptyInductive_elim___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__2_value),LEAN_SCALAR_PTR_LITERAL(194, 95, 140, 15, 16, 100, 236, 219)}};
static const lean_ctor_object l_Lean_Meta_ElimEmptyInductive_elim___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__3_value),LEAN_SCALAR_PTR_LITERAL(100, 147, 90, 76, 177, 67, 155, 92)}};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__4 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__4_value;
static const lean_string_object l_Lean_Meta_ElimEmptyInductive_elim___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__5 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__5_value;
static const lean_ctor_object l_Lean_Meta_ElimEmptyInductive_elim___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__5_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__6 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__6_value;
static lean_once_cell_t l_Lean_Meta_ElimEmptyInductive_elim___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__7;
static const lean_string_object l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 38, .m_capacity = 38, .m_length = 37, .m_data = "elimEmptyInductive, number subgoals: "};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ElimEmptyInductive_elim___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ElimEmptyInductive_elim___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "elimEmptyInductive out-of-fuel"};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__8 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__8_value;
static lean_once_cell_t l_Lean_Meta_ElimEmptyInductive_elim___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ElimEmptyInductive_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimEmptyInductive___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimEmptyInductive___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimEmptyInductive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isGenDiseq(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isGenDiseq___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go___boxed(lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_mkGenDiseqMask___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_mkGenDiseqMask___closed__0 = (const lean_object*)&l_Lean_Meta_mkGenDiseqMask___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqMask(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqMask___boxed(lean_object*);
static const lean_closure_object l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___closed__0 = (const lean_object*)&l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.Tactic.Contradiction"};
static const lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.mkGenDiseqFalseProof\?"};
static const lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "assertion violation: isGenDiseq type\n  "};
static const lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkGenDiseqFalseProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_processGenDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_processGenDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_closeIfDistinctFloatLits___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_closeIfDistinctFloatLits(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Bool"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__1_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__1_value),LEAN_SCALAR_PTR_LITERAL(250, 44, 198, 216, 184, 195, 199, 178)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__2_value),LEAN_SCALAR_PTR_LITERAL(117, 151, 161, 190, 111, 237, 188, 218)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "of_decide_eq_false"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__4_value),LEAN_SCALAR_PTR_LITERAL(101, 242, 48, 138, 187, 4, 117, 248)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__5_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_contradictionCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_MVarId_contradictionCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__3_value),LEAN_SCALAR_PTR_LITERAL(177, 42, 230, 185, 74, 16, 247, 90)}};
static const lean_object* l_Lean_MVarId_contradictionCore___closed__0 = (const lean_object*)&l_Lean_MVarId_contradictionCore___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_contradictionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_contradiction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_contradiction___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "_private"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__0_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(103, 214, 75, 80, 34, 198, 193, 153)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__1_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(90, 18, 126, 130, 18, 214, 172, 143)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__3_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__1_value),LEAN_SCALAR_PTR_LITERAL(30, 196, 118, 96, 111, 225, 34, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__4_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__2_value),LEAN_SCALAR_PTR_LITERAL(195, 68, 87, 56, 63, 220, 109, 253)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "Contradiction"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__5_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(46, 99, 155, 115, 190, 254, 84, 130)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__7_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)(((size_t)(0) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(215, 241, 81, 7, 129, 11, 88, 1)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__8_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(234, 199, 235, 149, 198, 6, 20, 106)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__9_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__1_value),LEAN_SCALAR_PTR_LITERAL(78, 78, 37, 212, 63, 127, 41, 250)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "initFn"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__10_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__11_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(99, 88, 171, 83, 172, 77, 248, 159)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "_@"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__12_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__13_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(86, 220, 174, 134, 139, 23, 35, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__14_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__2_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(255, 173, 142, 211, 165, 86, 65, 180)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__15_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__1_value),LEAN_SCALAR_PTR_LITERAL(63, 154, 136, 66, 43, 95, 3, 203)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__16_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__2_value),LEAN_SCALAR_PTR_LITERAL(142, 18, 4, 159, 144, 239, 124, 55)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__17_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__6_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(215, 255, 49, 161, 212, 67, 91, 246)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__18_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)(((size_t)(911661800) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(54, 37, 52, 164, 114, 188, 198, 209)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "_hygCtx"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__19_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__20_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(17, 78, 196, 57, 182, 60, 174, 81)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_string_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "_hyg"};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__21_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__22_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),LEAN_SCALAR_PTR_LITERAL(41, 112, 60, 29, 144, 20, 193, 203)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 2}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__23_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value),((lean_object*)(((size_t)(2) << 1) | 1)),LEAN_SCALAR_PTR_LITERAL(84, 54, 65, 98, 52, 12, 188, 139)}};
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_ = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2__value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2____boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0(lean_object* v_e_6_){
_start:
{
lean_object* v___x_7_; lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_7_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___closed__2));
v___x_8_ = lean_unsigned_to_nat(2u);
v___x_9_ = l_Lean_Expr_isAppOfArity(v_e_6_, v___x_7_, v___x_8_);
if (v___x_9_ == 0)
{
return v___x_9_;
}
else
{
lean_object* v___x_10_; uint8_t v___x_11_; 
v___x_10_ = l_Lean_Expr_appArg_x21(v_e_6_);
v___x_11_ = l_Lean_Expr_hasLooseBVars(v___x_10_);
lean_dec_ref(v___x_10_);
if (v___x_11_ == 0)
{
return v___x_9_;
}
else
{
uint8_t v___x_12_; 
v___x_12_ = 0;
return v___x_12_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___boxed(lean_object* v_e_13_){
_start:
{
uint8_t v_res_14_; lean_object* v_r_15_; 
v_res_14_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0(v_e_13_);
lean_dec_ref(v_e_13_);
v_r_15_ = lean_box(v_res_14_);
return v_r_15_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(lean_object* v_x_16_, lean_object* v_x_17_, lean_object* v_x_18_, lean_object* v_x_19_){
_start:
{
lean_object* v_ks_20_; lean_object* v_vs_21_; lean_object* v___x_23_; uint8_t v_isShared_24_; uint8_t v_isSharedCheck_45_; 
v_ks_20_ = lean_ctor_get(v_x_16_, 0);
v_vs_21_ = lean_ctor_get(v_x_16_, 1);
v_isSharedCheck_45_ = !lean_is_exclusive(v_x_16_);
if (v_isSharedCheck_45_ == 0)
{
v___x_23_ = v_x_16_;
v_isShared_24_ = v_isSharedCheck_45_;
goto v_resetjp_22_;
}
else
{
lean_inc(v_vs_21_);
lean_inc(v_ks_20_);
lean_dec(v_x_16_);
v___x_23_ = lean_box(0);
v_isShared_24_ = v_isSharedCheck_45_;
goto v_resetjp_22_;
}
v_resetjp_22_:
{
lean_object* v___x_25_; uint8_t v___x_26_; 
v___x_25_ = lean_array_get_size(v_ks_20_);
v___x_26_ = lean_nat_dec_lt(v_x_17_, v___x_25_);
if (v___x_26_ == 0)
{
lean_object* v___x_27_; lean_object* v___x_28_; lean_object* v___x_30_; 
lean_dec(v_x_17_);
v___x_27_ = lean_array_push(v_ks_20_, v_x_18_);
v___x_28_ = lean_array_push(v_vs_21_, v_x_19_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 1, v___x_28_);
lean_ctor_set(v___x_23_, 0, v___x_27_);
v___x_30_ = v___x_23_;
goto v_reusejp_29_;
}
else
{
lean_object* v_reuseFailAlloc_31_; 
v_reuseFailAlloc_31_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_31_, 0, v___x_27_);
lean_ctor_set(v_reuseFailAlloc_31_, 1, v___x_28_);
v___x_30_ = v_reuseFailAlloc_31_;
goto v_reusejp_29_;
}
v_reusejp_29_:
{
return v___x_30_;
}
}
else
{
lean_object* v_k_x27_32_; uint8_t v___x_33_; 
v_k_x27_32_ = lean_array_fget_borrowed(v_ks_20_, v_x_17_);
v___x_33_ = l_Lean_instBEqMVarId_beq(v_x_18_, v_k_x27_32_);
if (v___x_33_ == 0)
{
lean_object* v___x_35_; 
if (v_isShared_24_ == 0)
{
v___x_35_ = v___x_23_;
goto v_reusejp_34_;
}
else
{
lean_object* v_reuseFailAlloc_39_; 
v_reuseFailAlloc_39_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_39_, 0, v_ks_20_);
lean_ctor_set(v_reuseFailAlloc_39_, 1, v_vs_21_);
v___x_35_ = v_reuseFailAlloc_39_;
goto v_reusejp_34_;
}
v_reusejp_34_:
{
lean_object* v___x_36_; lean_object* v___x_37_; 
v___x_36_ = lean_unsigned_to_nat(1u);
v___x_37_ = lean_nat_add(v_x_17_, v___x_36_);
lean_dec(v_x_17_);
v_x_16_ = v___x_35_;
v_x_17_ = v___x_37_;
goto _start;
}
}
else
{
lean_object* v___x_40_; lean_object* v___x_41_; lean_object* v___x_43_; 
v___x_40_ = lean_array_fset(v_ks_20_, v_x_17_, v_x_18_);
v___x_41_ = lean_array_fset(v_vs_21_, v_x_17_, v_x_19_);
lean_dec(v_x_17_);
if (v_isShared_24_ == 0)
{
lean_ctor_set(v___x_23_, 1, v___x_41_);
lean_ctor_set(v___x_23_, 0, v___x_40_);
v___x_43_ = v___x_23_;
goto v_reusejp_42_;
}
else
{
lean_object* v_reuseFailAlloc_44_; 
v_reuseFailAlloc_44_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_44_, 0, v___x_40_);
lean_ctor_set(v_reuseFailAlloc_44_, 1, v___x_41_);
v___x_43_ = v_reuseFailAlloc_44_;
goto v_reusejp_42_;
}
v_reusejp_42_:
{
return v___x_43_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_n_46_, lean_object* v_k_47_, lean_object* v_v_48_){
_start:
{
lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_49_ = lean_unsigned_to_nat(0u);
v___x_50_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_n_46_, v___x_49_, v_k_47_, v_v_48_);
return v___x_50_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_51_; 
v___x_51_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_51_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg(lean_object* v_x_52_, size_t v_x_53_, size_t v_x_54_, lean_object* v_x_55_, lean_object* v_x_56_){
_start:
{
if (lean_ptr_tag(v_x_52_) == 0)
{
lean_object* v_es_57_; size_t v___x_58_; size_t v___x_59_; lean_object* v_j_60_; lean_object* v___x_61_; uint8_t v___x_62_; 
v_es_57_ = lean_ctor_get(v_x_52_, 0);
v___x_58_ = ((size_t)31ULL);
v___x_59_ = lean_usize_land(v_x_53_, v___x_58_);
v_j_60_ = lean_usize_to_nat(v___x_59_);
v___x_61_ = lean_array_get_size(v_es_57_);
v___x_62_ = lean_nat_dec_lt(v_j_60_, v___x_61_);
if (v___x_62_ == 0)
{
lean_dec(v_j_60_);
lean_dec(v_x_56_);
lean_dec(v_x_55_);
return v_x_52_;
}
else
{
lean_object* v___x_64_; uint8_t v_isShared_65_; uint8_t v_isSharedCheck_102_; 
lean_inc_ref(v_es_57_);
v_isSharedCheck_102_ = !lean_is_exclusive(v_x_52_);
if (v_isSharedCheck_102_ == 0)
{
lean_object* v_unused_103_; 
v_unused_103_ = lean_ctor_get(v_x_52_, 0);
lean_dec(v_unused_103_);
v___x_64_ = v_x_52_;
v_isShared_65_ = v_isSharedCheck_102_;
goto v_resetjp_63_;
}
else
{
lean_dec(v_x_52_);
v___x_64_ = lean_box(0);
v_isShared_65_ = v_isSharedCheck_102_;
goto v_resetjp_63_;
}
v_resetjp_63_:
{
lean_object* v_xs_66_; lean_object* v_v_67_; lean_object* v___x_68_; lean_object* v_xs_x27_69_; lean_object* v___y_71_; 
v_xs_66_ = lean_ensure_exclusive_array(v_es_57_);
v_v_67_ = lean_array_fget_borrowed(v_xs_66_, v_j_60_);
v___x_68_ = lean_box(0);
v_xs_x27_69_ = lean_array_fset_exclusive_no_dec(v_xs_66_, v_j_60_, v___x_68_);
switch(lean_obj_tag(v_v_67_))
{
case 0:
{
lean_object* v_key_76_; lean_object* v_val_77_; lean_object* v___x_79_; uint8_t v_isShared_80_; uint8_t v_isSharedCheck_87_; 
v_key_76_ = lean_ctor_get(v_v_67_, 0);
v_val_77_ = lean_ctor_get(v_v_67_, 1);
v_isSharedCheck_87_ = !lean_is_exclusive(v_v_67_);
if (v_isSharedCheck_87_ == 0)
{
v___x_79_ = v_v_67_;
v_isShared_80_ = v_isSharedCheck_87_;
goto v_resetjp_78_;
}
else
{
lean_inc(v_val_77_);
lean_inc(v_key_76_);
lean_dec(v_v_67_);
v___x_79_ = lean_box(0);
v_isShared_80_ = v_isSharedCheck_87_;
goto v_resetjp_78_;
}
v_resetjp_78_:
{
uint8_t v___x_81_; 
v___x_81_ = l_Lean_instBEqMVarId_beq(v_x_55_, v_key_76_);
if (v___x_81_ == 0)
{
lean_object* v___x_82_; lean_object* v___x_83_; 
lean_del_object(v___x_79_);
v___x_82_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_76_, v_val_77_, v_x_55_, v_x_56_);
v___x_83_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_83_, 0, v___x_82_);
v___y_71_ = v___x_83_;
goto v___jp_70_;
}
else
{
lean_object* v___x_85_; 
lean_dec(v_val_77_);
lean_dec(v_key_76_);
if (v_isShared_80_ == 0)
{
lean_ctor_set(v___x_79_, 1, v_x_56_);
lean_ctor_set(v___x_79_, 0, v_x_55_);
v___x_85_ = v___x_79_;
goto v_reusejp_84_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v_x_55_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v_x_56_);
v___x_85_ = v_reuseFailAlloc_86_;
goto v_reusejp_84_;
}
v_reusejp_84_:
{
v___y_71_ = v___x_85_;
goto v___jp_70_;
}
}
}
}
case 1:
{
lean_object* v_node_88_; lean_object* v___x_90_; uint8_t v_isShared_91_; uint8_t v_isSharedCheck_100_; 
v_node_88_ = lean_ctor_get(v_v_67_, 0);
v_isSharedCheck_100_ = !lean_is_exclusive(v_v_67_);
if (v_isSharedCheck_100_ == 0)
{
v___x_90_ = v_v_67_;
v_isShared_91_ = v_isSharedCheck_100_;
goto v_resetjp_89_;
}
else
{
lean_inc(v_node_88_);
lean_dec(v_v_67_);
v___x_90_ = lean_box(0);
v_isShared_91_ = v_isSharedCheck_100_;
goto v_resetjp_89_;
}
v_resetjp_89_:
{
size_t v___x_92_; size_t v___x_93_; size_t v___x_94_; size_t v___x_95_; lean_object* v___x_96_; lean_object* v___x_98_; 
v___x_92_ = ((size_t)5ULL);
v___x_93_ = lean_usize_shift_right(v_x_53_, v___x_92_);
v___x_94_ = ((size_t)1ULL);
v___x_95_ = lean_usize_add(v_x_54_, v___x_94_);
v___x_96_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg(v_node_88_, v___x_93_, v___x_95_, v_x_55_, v_x_56_);
if (v_isShared_91_ == 0)
{
lean_ctor_set(v___x_90_, 0, v___x_96_);
v___x_98_ = v___x_90_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_99_; 
v_reuseFailAlloc_99_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_99_, 0, v___x_96_);
v___x_98_ = v_reuseFailAlloc_99_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
v___y_71_ = v___x_98_;
goto v___jp_70_;
}
}
}
case 2:
{
lean_object* v___x_101_; 
v___x_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_101_, 0, v_x_55_);
lean_ctor_set(v___x_101_, 1, v_x_56_);
v___y_71_ = v___x_101_;
goto v___jp_70_;
}
default: LEAN_UNREACHABLE();
}
v___jp_70_:
{
lean_object* v___x_72_; lean_object* v___x_74_; 
v___x_72_ = lean_array_fset(v_xs_x27_69_, v_j_60_, v___y_71_);
lean_dec(v_j_60_);
if (v_isShared_65_ == 0)
{
lean_ctor_set(v___x_64_, 0, v___x_72_);
v___x_74_ = v___x_64_;
goto v_reusejp_73_;
}
else
{
lean_object* v_reuseFailAlloc_75_; 
v_reuseFailAlloc_75_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_75_, 0, v___x_72_);
v___x_74_ = v_reuseFailAlloc_75_;
goto v_reusejp_73_;
}
v_reusejp_73_:
{
return v___x_74_;
}
}
}
}
}
else
{
lean_object* v_ks_104_; lean_object* v_vs_105_; lean_object* v___x_107_; uint8_t v_isShared_108_; uint8_t v_isSharedCheck_123_; 
v_ks_104_ = lean_ctor_get(v_x_52_, 0);
v_vs_105_ = lean_ctor_get(v_x_52_, 1);
v_isSharedCheck_123_ = !lean_is_exclusive(v_x_52_);
if (v_isSharedCheck_123_ == 0)
{
v___x_107_ = v_x_52_;
v_isShared_108_ = v_isSharedCheck_123_;
goto v_resetjp_106_;
}
else
{
lean_inc(v_vs_105_);
lean_inc(v_ks_104_);
lean_dec(v_x_52_);
v___x_107_ = lean_box(0);
v_isShared_108_ = v_isSharedCheck_123_;
goto v_resetjp_106_;
}
v_resetjp_106_:
{
lean_object* v___x_110_; 
if (v_isShared_108_ == 0)
{
v___x_110_ = v___x_107_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_122_; 
v_reuseFailAlloc_122_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_122_, 0, v_ks_104_);
lean_ctor_set(v_reuseFailAlloc_122_, 1, v_vs_105_);
v___x_110_ = v_reuseFailAlloc_122_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
lean_object* v_newNode_111_; size_t v___x_112_; uint8_t v___x_113_; 
v_newNode_111_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2___redArg(v___x_110_, v_x_55_, v_x_56_);
v___x_112_ = ((size_t)7ULL);
v___x_113_ = lean_usize_dec_le(v___x_112_, v_x_54_);
if (v___x_113_ == 0)
{
lean_object* v___x_114_; lean_object* v___x_115_; uint8_t v___x_116_; 
v___x_114_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_111_);
v___x_115_ = lean_unsigned_to_nat(4u);
v___x_116_ = lean_nat_dec_lt(v___x_114_, v___x_115_);
lean_dec(v___x_114_);
if (v___x_116_ == 0)
{
lean_object* v_ks_117_; lean_object* v_vs_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; 
v_ks_117_ = lean_ctor_get(v_newNode_111_, 0);
lean_inc_ref(v_ks_117_);
v_vs_118_ = lean_ctor_get(v_newNode_111_, 1);
lean_inc_ref(v_vs_118_);
lean_dec_ref(v_newNode_111_);
v___x_119_ = lean_unsigned_to_nat(0u);
v___x_120_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg___closed__0);
v___x_121_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___redArg(v_x_54_, v_ks_117_, v_vs_118_, v___x_119_, v___x_120_);
lean_dec_ref(v_vs_118_);
lean_dec_ref(v_ks_117_);
return v___x_121_;
}
else
{
return v_newNode_111_;
}
}
else
{
return v_newNode_111_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___redArg(size_t v_depth_124_, lean_object* v_keys_125_, lean_object* v_vals_126_, lean_object* v_i_127_, lean_object* v_entries_128_){
_start:
{
lean_object* v___x_129_; uint8_t v___x_130_; 
v___x_129_ = lean_array_get_size(v_keys_125_);
v___x_130_ = lean_nat_dec_lt(v_i_127_, v___x_129_);
if (v___x_130_ == 0)
{
lean_dec(v_i_127_);
return v_entries_128_;
}
else
{
lean_object* v_k_131_; lean_object* v_v_132_; uint64_t v___x_133_; size_t v_h_134_; size_t v___x_135_; lean_object* v___x_136_; size_t v___x_137_; size_t v___x_138_; size_t v___x_139_; size_t v_h_140_; lean_object* v___x_141_; lean_object* v___x_142_; 
v_k_131_ = lean_array_fget_borrowed(v_keys_125_, v_i_127_);
v_v_132_ = lean_array_fget_borrowed(v_vals_126_, v_i_127_);
v___x_133_ = l_Lean_instHashableMVarId_hash(v_k_131_);
v_h_134_ = lean_uint64_to_usize(v___x_133_);
v___x_135_ = ((size_t)5ULL);
v___x_136_ = lean_unsigned_to_nat(1u);
v___x_137_ = ((size_t)1ULL);
v___x_138_ = lean_usize_sub(v_depth_124_, v___x_137_);
v___x_139_ = lean_usize_mul(v___x_135_, v___x_138_);
v_h_140_ = lean_usize_shift_right(v_h_134_, v___x_139_);
v___x_141_ = lean_nat_add(v_i_127_, v___x_136_);
lean_dec(v_i_127_);
lean_inc(v_v_132_);
lean_inc(v_k_131_);
v___x_142_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg(v_entries_128_, v_h_140_, v_depth_124_, v_k_131_, v_v_132_);
v_i_127_ = v___x_141_;
v_entries_128_ = v___x_142_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_depth_144_, lean_object* v_keys_145_, lean_object* v_vals_146_, lean_object* v_i_147_, lean_object* v_entries_148_){
_start:
{
size_t v_depth_boxed_149_; lean_object* v_res_150_; 
v_depth_boxed_149_ = lean_unbox_usize(v_depth_144_);
lean_dec(v_depth_144_);
v_res_150_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_boxed_149_, v_keys_145_, v_vals_146_, v_i_147_, v_entries_148_);
lean_dec_ref(v_vals_146_);
lean_dec_ref(v_keys_145_);
return v_res_150_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_x_151_, lean_object* v_x_152_, lean_object* v_x_153_, lean_object* v_x_154_, lean_object* v_x_155_){
_start:
{
size_t v_x_947__boxed_156_; size_t v_x_948__boxed_157_; lean_object* v_res_158_; 
v_x_947__boxed_156_ = lean_unbox_usize(v_x_152_);
lean_dec(v_x_152_);
v_x_948__boxed_157_ = lean_unbox_usize(v_x_153_);
lean_dec(v_x_153_);
v_res_158_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg(v_x_151_, v_x_947__boxed_156_, v_x_948__boxed_157_, v_x_154_, v_x_155_);
return v_res_158_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0___redArg(lean_object* v_x_159_, lean_object* v_x_160_, lean_object* v_x_161_){
_start:
{
uint64_t v___x_162_; size_t v___x_163_; size_t v___x_164_; lean_object* v___x_165_; 
v___x_162_ = l_Lean_instHashableMVarId_hash(v_x_160_);
v___x_163_ = lean_uint64_to_usize(v___x_162_);
v___x_164_ = ((size_t)1ULL);
v___x_165_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg(v_x_159_, v___x_163_, v___x_164_, v_x_160_, v_x_161_);
return v___x_165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(lean_object* v_mvarId_166_, lean_object* v_val_167_, lean_object* v___y_168_){
_start:
{
lean_object* v___x_170_; lean_object* v_mctx_171_; lean_object* v_cache_172_; lean_object* v_zetaDeltaFVarIds_173_; lean_object* v_postponed_174_; lean_object* v_diag_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_204_; 
v___x_170_ = lean_st_ref_take(v___y_168_);
v_mctx_171_ = lean_ctor_get(v___x_170_, 0);
v_cache_172_ = lean_ctor_get(v___x_170_, 1);
v_zetaDeltaFVarIds_173_ = lean_ctor_get(v___x_170_, 2);
v_postponed_174_ = lean_ctor_get(v___x_170_, 3);
v_diag_175_ = lean_ctor_get(v___x_170_, 4);
v_isSharedCheck_204_ = !lean_is_exclusive(v___x_170_);
if (v_isSharedCheck_204_ == 0)
{
v___x_177_ = v___x_170_;
v_isShared_178_ = v_isSharedCheck_204_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_diag_175_);
lean_inc(v_postponed_174_);
lean_inc(v_zetaDeltaFVarIds_173_);
lean_inc(v_cache_172_);
lean_inc(v_mctx_171_);
lean_dec(v___x_170_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_204_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v_depth_179_; lean_object* v_levelAssignDepth_180_; lean_object* v_lmvarCounter_181_; lean_object* v_mvarCounter_182_; lean_object* v_lDecls_183_; lean_object* v_decls_184_; lean_object* v_userNames_185_; lean_object* v_lAssignment_186_; lean_object* v_eAssignment_187_; lean_object* v_dAssignment_188_; lean_object* v_instanceTypedMVars_189_; lean_object* v___x_191_; uint8_t v_isShared_192_; uint8_t v_isSharedCheck_203_; 
v_depth_179_ = lean_ctor_get(v_mctx_171_, 0);
v_levelAssignDepth_180_ = lean_ctor_get(v_mctx_171_, 1);
v_lmvarCounter_181_ = lean_ctor_get(v_mctx_171_, 2);
v_mvarCounter_182_ = lean_ctor_get(v_mctx_171_, 3);
v_lDecls_183_ = lean_ctor_get(v_mctx_171_, 4);
v_decls_184_ = lean_ctor_get(v_mctx_171_, 5);
v_userNames_185_ = lean_ctor_get(v_mctx_171_, 6);
v_lAssignment_186_ = lean_ctor_get(v_mctx_171_, 7);
v_eAssignment_187_ = lean_ctor_get(v_mctx_171_, 8);
v_dAssignment_188_ = lean_ctor_get(v_mctx_171_, 9);
v_instanceTypedMVars_189_ = lean_ctor_get(v_mctx_171_, 10);
v_isSharedCheck_203_ = !lean_is_exclusive(v_mctx_171_);
if (v_isSharedCheck_203_ == 0)
{
v___x_191_ = v_mctx_171_;
v_isShared_192_ = v_isSharedCheck_203_;
goto v_resetjp_190_;
}
else
{
lean_inc(v_instanceTypedMVars_189_);
lean_inc(v_dAssignment_188_);
lean_inc(v_eAssignment_187_);
lean_inc(v_lAssignment_186_);
lean_inc(v_userNames_185_);
lean_inc(v_decls_184_);
lean_inc(v_lDecls_183_);
lean_inc(v_mvarCounter_182_);
lean_inc(v_lmvarCounter_181_);
lean_inc(v_levelAssignDepth_180_);
lean_inc(v_depth_179_);
lean_dec(v_mctx_171_);
v___x_191_ = lean_box(0);
v_isShared_192_ = v_isSharedCheck_203_;
goto v_resetjp_190_;
}
v_resetjp_190_:
{
lean_object* v___x_193_; lean_object* v___x_194_; lean_object* v___x_196_; 
v___x_193_ = lean_box(0);
v___x_194_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0___redArg(v_eAssignment_187_, v_mvarId_166_, v_val_167_);
if (v_isShared_192_ == 0)
{
lean_ctor_set(v___x_191_, 8, v___x_194_);
v___x_196_ = v___x_191_;
goto v_reusejp_195_;
}
else
{
lean_object* v_reuseFailAlloc_202_; 
v_reuseFailAlloc_202_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_202_, 0, v_depth_179_);
lean_ctor_set(v_reuseFailAlloc_202_, 1, v_levelAssignDepth_180_);
lean_ctor_set(v_reuseFailAlloc_202_, 2, v_lmvarCounter_181_);
lean_ctor_set(v_reuseFailAlloc_202_, 3, v_mvarCounter_182_);
lean_ctor_set(v_reuseFailAlloc_202_, 4, v_lDecls_183_);
lean_ctor_set(v_reuseFailAlloc_202_, 5, v_decls_184_);
lean_ctor_set(v_reuseFailAlloc_202_, 6, v_userNames_185_);
lean_ctor_set(v_reuseFailAlloc_202_, 7, v_lAssignment_186_);
lean_ctor_set(v_reuseFailAlloc_202_, 8, v___x_194_);
lean_ctor_set(v_reuseFailAlloc_202_, 9, v_dAssignment_188_);
lean_ctor_set(v_reuseFailAlloc_202_, 10, v_instanceTypedMVars_189_);
v___x_196_ = v_reuseFailAlloc_202_;
goto v_reusejp_195_;
}
v_reusejp_195_:
{
lean_object* v___x_198_; 
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 0, v___x_196_);
v___x_198_ = v___x_177_;
goto v_reusejp_197_;
}
else
{
lean_object* v_reuseFailAlloc_201_; 
v_reuseFailAlloc_201_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_201_, 0, v___x_196_);
lean_ctor_set(v_reuseFailAlloc_201_, 1, v_cache_172_);
lean_ctor_set(v_reuseFailAlloc_201_, 2, v_zetaDeltaFVarIds_173_);
lean_ctor_set(v_reuseFailAlloc_201_, 3, v_postponed_174_);
lean_ctor_set(v_reuseFailAlloc_201_, 4, v_diag_175_);
v___x_198_ = v_reuseFailAlloc_201_;
goto v_reusejp_197_;
}
v_reusejp_197_:
{
lean_object* v___x_199_; uint8_t v_tag_200_; 
v___x_199_ = lean_st_ref_put(v___y_168_, v___x_198_);
v_tag_200_ = 0;
struct lean_results_1 _res = {v___x_193_, v_tag_200_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg___boxed(lean_object* v_mvarId_205_, lean_object* v_val_206_, lean_object* v___y_207_, lean_object* v___y_208_){
_start:
{
lean_object* v_res_209_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_205_, v_val_206_, v___y_207_);
v_res_209_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_209_, 0, _res.v0);
}
lean_dec(v___y_207_);
return v_res_209_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim(lean_object* v_mvarId_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___f_217_; lean_object* v___y_218_; uint8_t v___y_219_; 
v___f_217_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___closed__0));
lean_inc(v_mvarId_211_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
if (v___y_219_ == 0)
{
lean_object* v___x_220_; 
v___x_220_ = lean_find_expr(v___f_217_, v___y_218_);
lean_dec(v___y_218_);
if (lean_obj_tag(v___x_220_) == 1)
{
lean_object* v_val_221_; lean_object* v___x_222_; lean_object* v___y_223_; uint8_t v___y_224_; 
v_val_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc(v_val_221_);
lean_dec_ref_known(v___x_220_, 1);
v___x_222_ = l_Lean_Expr_appArg_x21(v_val_221_);
lean_dec(v_val_221_);
lean_inc(v_mvarId_211_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_);
v___y_223_ = _res.v0;
v___y_224_ = _res.v1;
}
if (v___y_224_ == 0)
{
lean_object* v___y_225_; uint8_t v___y_226_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v___y_223_, v___x_222_, v_a_212_, v_a_213_, v_a_214_, v_a_215_);
v___y_225_ = _res.v0;
v___y_226_ = _res.v1;
}
if (v___y_226_ == 0)
{
lean_object* v___y_227_; uint8_t v___y_228_; uint8_t v___x_229_; uint8_t v_tag_230_; lean_object* v___x_231_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_211_, v___y_225_, v_a_213_);
v___y_227_ = _res.v0;
v___y_228_ = _res.v1;
}
lean_dec(v___y_227_);
v___x_229_ = 1;
v_tag_230_ = 0;
v___x_231_ = lean_box(v___x_229_);
struct lean_results_1 _res = {v___x_231_, v_tag_230_};
return _res;
}
else
{
uint8_t v_tag_232_; 
lean_dec(v_mvarId_211_);
v_tag_232_ = 1;
struct lean_results_1 _res = {v___y_225_, v_tag_232_};
return _res;
}
}
else
{
uint8_t v_tag_233_; 
lean_dec_ref(v___x_222_);
lean_dec(v_mvarId_211_);
v_tag_233_ = 1;
struct lean_results_1 _res = {v___y_223_, v_tag_233_};
return _res;
}
}
else
{
uint8_t v___x_234_; uint8_t v_tag_235_; lean_object* v___x_236_; 
lean_dec(v___x_220_);
lean_dec(v_mvarId_211_);
v___x_234_ = 0;
v_tag_235_ = 0;
v___x_236_ = lean_box(v___x_234_);
struct lean_results_1 _res = {v___x_236_, v_tag_235_};
return _res;
}
}
else
{
uint8_t v_tag_237_; 
lean_dec(v_mvarId_211_);
v_tag_237_ = 1;
struct lean_results_1 _res = {v___y_218_, v_tag_237_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___boxed(lean_object* v_mvarId_238_, lean_object* v_a_239_, lean_object* v_a_240_, lean_object* v_a_241_, lean_object* v_a_242_, lean_object* v_a_243_){
_start:
{
lean_object* v_res_244_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim(v_mvarId_238_, v_a_239_, v_a_240_, v_a_241_, v_a_242_);
v_res_244_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_244_, 0, _res.v0);
}
lean_dec(v_a_242_);
lean_dec_ref(v_a_241_);
lean_dec(v_a_240_);
lean_dec_ref(v_a_239_);
return v_res_244_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0(lean_object* v_mvarId_245_, lean_object* v_val_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_245_, v_val_246_, v___y_248_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___boxed(lean_object* v_mvarId_254_, lean_object* v_val_255_, lean_object* v___y_256_, lean_object* v___y_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_){
_start:
{
lean_object* v_res_261_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0(v_mvarId_254_, v_val_255_, v___y_256_, v___y_257_, v___y_258_, v___y_259_);
v_res_261_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_261_, 0, _res.v0);
}
lean_dec(v___y_259_);
lean_dec_ref(v___y_258_);
lean_dec(v___y_257_);
lean_dec_ref(v___y_256_);
return v_res_261_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0(lean_object* v_00_u03b2_262_, lean_object* v_x_263_, lean_object* v_x_264_, lean_object* v_x_265_){
_start:
{
lean_object* v___x_266_; 
v___x_266_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0___redArg(v_x_263_, v_x_264_, v_x_265_);
return v___x_266_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_267_, lean_object* v_x_268_, size_t v_x_269_, size_t v_x_270_, lean_object* v_x_271_, lean_object* v_x_272_){
_start:
{
lean_object* v___x_273_; 
v___x_273_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg(v_x_268_, v_x_269_, v_x_270_, v_x_271_, v_x_272_);
return v___x_273_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_274_, lean_object* v_x_275_, lean_object* v_x_276_, lean_object* v_x_277_, lean_object* v_x_278_, lean_object* v_x_279_){
_start:
{
size_t v_x_1250__boxed_280_; size_t v_x_1251__boxed_281_; lean_object* v_res_282_; 
v_x_1250__boxed_280_ = lean_unbox_usize(v_x_276_);
lean_dec(v_x_276_);
v_x_1251__boxed_281_ = lean_unbox_usize(v_x_277_);
lean_dec(v_x_277_);
v_res_282_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1(v_00_u03b2_274_, v_x_275_, v_x_1250__boxed_280_, v_x_1251__boxed_281_, v_x_278_, v_x_279_);
return v_res_282_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_283_, lean_object* v_n_284_, lean_object* v_k_285_, lean_object* v_v_286_){
_start:
{
lean_object* v___x_287_; 
v___x_287_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2___redArg(v_n_284_, v_k_285_, v_v_286_);
return v___x_287_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_288_, size_t v_depth_289_, lean_object* v_keys_290_, lean_object* v_vals_291_, lean_object* v_heq_292_, lean_object* v_i_293_, lean_object* v_entries_294_){
_start:
{
lean_object* v___x_295_; 
v___x_295_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_289_, v_keys_290_, v_vals_291_, v_i_293_, v_entries_294_);
return v___x_295_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_296_, lean_object* v_depth_297_, lean_object* v_keys_298_, lean_object* v_vals_299_, lean_object* v_heq_300_, lean_object* v_i_301_, lean_object* v_entries_302_){
_start:
{
size_t v_depth_boxed_303_; lean_object* v_res_304_; 
v_depth_boxed_303_ = lean_unbox_usize(v_depth_297_);
lean_dec(v_depth_297_);
v_res_304_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_296_, v_depth_boxed_303_, v_keys_298_, v_vals_299_, v_heq_300_, v_i_301_, v_entries_302_);
lean_dec_ref(v_vals_299_);
lean_dec_ref(v_keys_298_);
return v_res_304_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_305_, lean_object* v_x_306_, lean_object* v_x_307_, lean_object* v_x_308_, lean_object* v_x_309_){
_start:
{
lean_object* v___x_310_; 
v___x_310_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_x_306_, v_x_307_, v_x_308_, v_x_309_);
return v___x_310_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(lean_object* v_fvarId_311_, lean_object* v_a_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_){
_start:
{
lean_object* v___y_321_; uint8_t v___y_322_; 
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_311_, v_a_312_, v_a_314_, v_a_315_);
v___y_321_ = _res.v0;
v___y_322_ = _res.v1;
}
if (v___y_322_ == 0)
{
lean_object* v___y_323_; uint8_t v___y_324_; 
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v___y_321_, v_a_312_, v_a_313_, v_a_314_, v_a_315_);
v___y_323_ = _res.v0;
v___y_324_ = _res.v1;
}
if (v___y_324_ == 0)
{
lean_object* v___x_325_; 
v___x_325_ = l_Lean_Expr_getAppFn(v___y_323_);
lean_dec(v___y_323_);
if (lean_ptr_tag(v___x_325_) == 4)
{
lean_object* v_declName_326_; lean_object* v___x_327_; lean_object* v_env_328_; uint8_t v___x_329_; lean_object* v___x_330_; 
v_declName_326_ = lean_ctor_get(v___x_325_, 0);
lean_inc(v_declName_326_);
lean_dec_ref_known(v___x_325_, 2);
v___x_327_ = lean_st_ref_get(v_a_315_);
v_env_328_ = lean_ctor_get(v___x_327_, 0);
lean_inc_ref(v_env_328_);
lean_dec(v___x_327_);
v___x_329_ = 0;
v___x_330_ = l_Lean_Environment_find_x3f(v_env_328_, v_declName_326_, v___x_329_);
lean_dec(v_declName_326_);
lean_dec_ref(v_env_328_);
if (!lean_is_scalar(v___x_330_))
{
lean_object* v_val_331_; 
v_val_331_ = lean_ctor_get(v___x_330_, 0);
lean_inc(v_val_331_);
lean_dec_ref_known(v___x_330_, 1);
if (lean_obj_tag(v_val_331_) == 5)
{
lean_object* v_val_332_; lean_object* v_numIndices_333_; lean_object* v_ctors_334_; lean_object* v___x_335_; lean_object* v___x_336_; uint8_t v___x_337_; 
v_val_332_ = lean_ctor_get(v_val_331_, 0);
lean_inc_ref(v_val_332_);
lean_dec_ref_known(v_val_331_, 1);
v_numIndices_333_ = lean_ctor_get(v_val_332_, 2);
lean_inc(v_numIndices_333_);
v_ctors_334_ = lean_ctor_get(v_val_332_, 4);
lean_inc(v_ctors_334_);
lean_dec_ref(v_val_332_);
v___x_335_ = l_List_lengthTR___redArg(v_ctors_334_);
lean_dec(v_ctors_334_);
v___x_336_ = lean_unsigned_to_nat(0u);
v___x_337_ = lean_nat_dec_eq(v___x_335_, v___x_336_);
lean_dec(v___x_335_);
if (v___x_337_ == 0)
{
uint8_t v___x_338_; uint8_t v_tag_339_; lean_object* v___x_340_; 
v___x_338_ = lean_nat_dec_lt(v___x_336_, v_numIndices_333_);
lean_dec(v_numIndices_333_);
v_tag_339_ = 0;
v___x_340_ = lean_box(v___x_338_);
struct lean_results_1 _res = {v___x_340_, v_tag_339_};
return _res;
}
else
{
uint8_t v_tag_341_; lean_object* v___x_342_; 
lean_dec(v_numIndices_333_);
v_tag_341_ = 0;
v___x_342_ = lean_box(v___x_337_);
struct lean_results_1 _res = {v___x_342_, v_tag_341_};
return _res;
}
}
else
{
lean_dec(v_val_331_);
goto v___jp_317_;
}
}
else
{
goto v___jp_317_;
}
}
else
{
lean_dec_ref(v___x_325_);
goto v___jp_317_;
}
}
else
{
uint8_t v_tag_343_; 
v_tag_343_ = 1;
struct lean_results_1 _res = {v___y_323_, v_tag_343_};
return _res;
}
}
else
{
uint8_t v_tag_344_; 
v_tag_344_ = 1;
struct lean_results_1 _res = {v___y_321_, v_tag_344_};
return _res;
}
v___jp_317_:
{
uint8_t v___x_318_; uint8_t v_tag_319_; lean_object* v___x_320_; 
v___x_318_ = 0;
v_tag_319_ = 0;
v___x_320_ = lean_box(v___x_318_);
struct lean_results_1 _res = {v___x_320_, v_tag_319_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate___boxed(lean_object* v_fvarId_345_, lean_object* v_a_346_, lean_object* v_a_347_, lean_object* v_a_348_, lean_object* v_a_349_, lean_object* v_a_350_){
_start:
{
lean_object* v_res_351_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(v_fvarId_345_, v_a_346_, v_a_347_, v_a_348_, v_a_349_);
v_res_351_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_351_, 0, _res.v0);
}
lean_dec(v_a_349_);
lean_dec_ref(v_a_348_);
lean_dec(v_a_347_);
lean_dec_ref(v_a_346_);
return v_res_351_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0(lean_object* v_s_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_, lean_object* v___y_357_){
_start:
{
return l_Lean_Meta_SavedState_restore___redArg(v_s_352_, v___y_355_, v___y_357_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0___boxed(lean_object* v_s_361_, lean_object* v___y_362_, lean_object* v___y_363_, lean_object* v___y_364_, lean_object* v___y_365_, lean_object* v___y_366_, lean_object* v___y_367_){
_start:
{
lean_object* v_res_368_; 
{
struct lean_results_1 _res = l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0(v_s_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_, v___y_366_);
v_res_368_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_368_, 0, _res.v0);
}
lean_dec(v___y_366_);
lean_dec_ref(v___y_365_);
lean_dec(v___y_364_);
lean_dec_ref(v___y_363_);
lean_dec(v___y_362_);
return v_res_368_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0(lean_object* v_x_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_, lean_object* v___y_382_){
_start:
{
lean_object* v___x_384_; 
lean_inc(v___y_378_);
v___x_384_ = lean_apply_6(v_x_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_384_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_384_);
lean_dec_ref(v___x_384_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0___boxed(lean_object* v_x_385_, lean_object* v___y_386_, lean_object* v___y_387_, lean_object* v___y_388_, lean_object* v___y_389_, lean_object* v___y_390_, lean_object* v___y_391_){
_start:
{
lean_object* v_res_392_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0(v_x_385_, v___y_386_, v___y_387_, v___y_388_, v___y_389_, v___y_390_);
v_res_392_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_392_, 0, _res.v0);
}
lean_dec(v___y_386_);
return v_res_392_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(lean_object* v_mvarId_393_, lean_object* v_x_394_, lean_object* v___y_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_){
_start:
{
lean_object* v___f_401_; lean_object* v___y_402_; uint8_t v___y_403_; 
lean_inc(v___y_395_);
v___f_401_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_401_, 0, v_x_394_);
lean_closure_set(v___f_401_, 1, v___y_395_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_393_, v___f_401_, v___y_396_, v___y_397_, v___y_398_, v___y_399_);
v___y_402_ = _res.v0;
v___y_403_ = _res.v1;
}
if (v___y_403_ == 0)
{
struct lean_results_1 _res = {v___y_402_, v___y_403_};
return _res;
}
else
{
uint8_t v_tag_404_; 
v_tag_404_ = 1;
struct lean_results_1 _res = {v___y_402_, v_tag_404_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___boxed(lean_object* v_mvarId_405_, lean_object* v_x_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_, lean_object* v___y_412_){
_start:
{
lean_object* v_res_413_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(v_mvarId_405_, v_x_406_, v___y_407_, v___y_408_, v___y_409_, v___y_410_, v___y_411_);
v_res_413_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_413_, 0, _res.v0);
}
lean_dec(v___y_411_);
lean_dec_ref(v___y_410_);
lean_dec(v___y_409_);
lean_dec_ref(v___y_408_);
lean_dec(v___y_407_);
return v_res_413_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1(lean_object* v_00_u03b1_414_, lean_object* v_mvarId_415_, lean_object* v_x_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_, lean_object* v___y_421_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(v_mvarId_415_, v_x_416_, v___y_417_, v___y_418_, v___y_419_, v___y_420_, v___y_421_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___boxed(lean_object* v_00_u03b1_425_, lean_object* v_mvarId_426_, lean_object* v_x_427_, lean_object* v___y_428_, lean_object* v___y_429_, lean_object* v___y_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_){
_start:
{
lean_object* v_res_434_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1(v_00_u03b1_425_, v_mvarId_426_, v_x_427_, v___y_428_, v___y_429_, v___y_430_, v___y_431_, v___y_432_);
v_res_434_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_434_, 0, _res.v0);
}
lean_dec(v___y_432_);
lean_dec_ref(v___y_431_);
lean_dec(v___y_430_);
lean_dec_ref(v___y_429_);
lean_dec(v___y_428_);
return v_res_434_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4(lean_object* v_x_435_, lean_object* v___y_436_, lean_object* v___y_437_, lean_object* v___y_438_, lean_object* v___y_439_, lean_object* v___y_440_){
_start:
{
lean_object* v___y_442_; uint8_t v___y_443_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_438_, v___y_440_);
v___y_442_ = _res.v0;
v___y_443_ = _res.v1;
}
if (v___y_443_ == 0)
{
lean_object* v___y_445_; lean_object* v_a_446_; lean_object* v___x_453_; 
lean_inc(v___y_440_);
lean_inc_ref(v___y_439_);
lean_inc(v___y_438_);
lean_inc_ref(v___y_437_);
lean_inc(v___y_436_);
v___x_453_ = lean_apply_6(v_x_435_, v___y_436_, v___y_437_, v___y_438_, v___y_439_, v___y_440_, lean_box(0));
if (lean_ptr_tag(v___x_453_) == 0)
{
lean_object* v_a_454_; uint8_t v___x_455_; 
v_a_454_ = lean_ctor_get(v___x_453_, 0);
lean_inc(v_a_454_);
v___x_455_ = lean_unbox(v_a_454_);
if (v___x_455_ == 0)
{
lean_object* v___x_457_; uint8_t v_isShared_458_; uint8_t v_isSharedCheck_465_; 
v_isSharedCheck_465_ = !lean_is_exclusive(v___x_453_);
if (v_isSharedCheck_465_ == 0)
{
lean_object* v_unused_466_; 
v_unused_466_ = lean_ctor_get(v___x_453_, 0);
lean_dec(v_unused_466_);
v___x_457_ = v___x_453_;
v_isShared_458_ = v_isSharedCheck_465_;
goto v_resetjp_456_;
}
else
{
lean_dec(v___x_453_);
v___x_457_ = lean_box(0);
v_isShared_458_ = v_isSharedCheck_465_;
goto v_resetjp_456_;
}
v_resetjp_456_:
{
lean_object* v___y_459_; uint8_t v___y_460_; 
lean_inc(v___y_442_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_442_, v___y_438_, v___y_440_);
v___y_459_ = _res.v0;
v___y_460_ = _res.v1;
}
if (v___y_460_ == 0)
{
uint8_t v_tag_461_; 
lean_dec(v___y_459_);
lean_del_object(v___x_457_);
lean_dec(v___y_442_);
v_tag_461_ = 0;
struct lean_results_1 _res = {v_a_454_, v_tag_461_};
return _res;
}
else
{
lean_object* v___x_463_; 
lean_dec(v_a_454_);
lean_inc(v___y_459_);
if (v_isShared_458_ == 0)
{
lean_ctor_set_tag(v___x_457_, 1);
lean_ctor_set(v___x_457_, 0, v___y_459_);
v___x_463_ = v___x_457_;
goto v_reusejp_462_;
}
else
{
lean_object* v_reuseFailAlloc_464_; 
v_reuseFailAlloc_464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_464_, 0, v___y_459_);
v___x_463_ = v_reuseFailAlloc_464_;
goto v_reusejp_462_;
}
v_reusejp_462_:
{
v___y_445_ = v___x_463_;
v_a_446_ = v___y_459_;
goto v___jp_444_;
}
}
}
}
else
{
lean_dec(v_a_454_);
lean_dec(v___y_442_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_453_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_453_);
lean_dec_ref(v___x_453_);
return _res;
}
}
else
{
lean_object* v_a_467_; 
v_a_467_ = lean_ctor_get(v___x_453_, 0);
lean_inc(v_a_467_);
v___y_445_ = v___x_453_;
v_a_446_ = v_a_467_;
goto v___jp_444_;
}
v___jp_444_:
{
uint8_t v___x_447_; 
v___x_447_ = l_Lean_Exception_isInterrupt(v_a_446_);
if (v___x_447_ == 0)
{
uint8_t v___x_448_; 
lean_inc_ref(v_a_446_);
v___x_448_ = l_Lean_Exception_isRuntime(v_a_446_);
if (v___x_448_ == 0)
{
lean_object* v___y_449_; uint8_t v___y_450_; 
lean_dec_ref(v___y_445_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_442_, v___y_438_, v___y_440_);
v___y_449_ = _res.v0;
v___y_450_ = _res.v1;
}
if (v___y_450_ == 0)
{
uint8_t v_tag_451_; 
lean_dec(v___y_449_);
v_tag_451_ = 1;
struct lean_results_1 _res = {v_a_446_, v_tag_451_};
return _res;
}
else
{
uint8_t v_tag_452_; 
lean_dec_ref(v_a_446_);
v_tag_452_ = 1;
struct lean_results_1 _res = {v___y_449_, v_tag_452_};
return _res;
}
}
else
{
lean_dec_ref(v_a_446_);
lean_dec(v___y_442_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_445_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_445_);
lean_dec_ref(v___y_445_);
return _res;
}
}
else
{
lean_dec_ref(v_a_446_);
lean_dec(v___y_442_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_445_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_445_);
lean_dec_ref(v___y_445_);
return _res;
}
}
}
else
{
uint8_t v_tag_468_; 
lean_dec_ref(v_x_435_);
v_tag_468_ = 1;
struct lean_results_1 _res = {v___y_442_, v_tag_468_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4___boxed(lean_object* v_x_469_, lean_object* v___y_470_, lean_object* v___y_471_, lean_object* v___y_472_, lean_object* v___y_473_, lean_object* v___y_474_, lean_object* v___y_475_){
_start:
{
lean_object* v_res_476_; 
{
struct lean_results_1 _res = l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4(v_x_469_, v___y_470_, v___y_471_, v___y_472_, v___y_473_, v___y_474_);
v_res_476_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_476_, 0, _res.v0);
}
lean_dec(v___y_474_);
lean_dec_ref(v___y_473_);
lean_dec(v___y_472_);
lean_dec_ref(v___y_471_);
lean_dec(v___y_470_);
return v_res_476_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(lean_object* v_msgData_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_, lean_object* v___y_481_){
_start:
{
lean_object* v___x_483_; lean_object* v_env_484_; uint8_t v___x_485_; lean_object* v_env_486_; lean_object* v___x_487_; lean_object* v_toCold_488_; lean_object* v_mctx_489_; lean_object* v_lctx_490_; lean_object* v_options_491_; lean_object* v___x_492_; lean_object* v___x_493_; uint8_t v_tag_494_; 
v___x_483_ = lean_st_ref_get(v___y_481_);
v_env_484_ = lean_ctor_get(v___x_483_, 0);
lean_inc_ref(v_env_484_);
lean_dec(v___x_483_);
v___x_485_ = 0;
v_env_486_ = l_Lean_Environment_setRecordingDeps(v_env_484_, v___x_485_);
v___x_487_ = lean_st_ref_get(v___y_479_);
v_toCold_488_ = lean_ctor_get(v___y_480_, 0);
v_mctx_489_ = lean_ctor_get(v___x_487_, 0);
lean_inc_ref(v_mctx_489_);
lean_dec(v___x_487_);
v_lctx_490_ = lean_ctor_get(v___y_478_, 2);
v_options_491_ = lean_ctor_get(v_toCold_488_, 2);
lean_inc_ref(v_options_491_);
lean_inc_ref(v_lctx_490_);
v___x_492_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_492_, 0, v_env_486_);
lean_ctor_set(v___x_492_, 1, v_mctx_489_);
lean_ctor_set(v___x_492_, 2, v_lctx_490_);
lean_ctor_set(v___x_492_, 3, v_options_491_);
v___x_493_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_493_, 0, v___x_492_);
lean_ctor_set(v___x_493_, 1, v_msgData_477_);
v_tag_494_ = 0;
struct lean_results_1 _res = {v___x_493_, v_tag_494_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3___boxed(lean_object* v_msgData_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
lean_object* v_res_501_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(v_msgData_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
return v_res_501_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(lean_object* v_cls_505_, lean_object* v_msg_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_){
_start:
{
lean_object* v_ref_512_; lean_object* v___y_513_; uint8_t v___y_514_; lean_object* v___x_515_; lean_object* v_traceState_516_; lean_object* v_env_517_; lean_object* v_nextMacroScope_518_; lean_object* v_ngen_519_; lean_object* v_auxDeclNGen_520_; lean_object* v_cache_521_; lean_object* v_recordedDeps_522_; lean_object* v_messages_523_; lean_object* v_infoState_524_; lean_object* v_snapshotTasks_525_; lean_object* v___x_527_; uint8_t v_isShared_528_; uint8_t v_isSharedCheck_553_; 
v_ref_512_ = lean_ctor_get(v___y_509_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(v_msg_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_);
v___y_513_ = _res.v0;
v___y_514_ = _res.v1;
}
v___x_515_ = lean_st_ref_take(v___y_510_);
v_traceState_516_ = lean_ctor_get(v___x_515_, 4);
v_env_517_ = lean_ctor_get(v___x_515_, 0);
v_nextMacroScope_518_ = lean_ctor_get(v___x_515_, 1);
v_ngen_519_ = lean_ctor_get(v___x_515_, 2);
v_auxDeclNGen_520_ = lean_ctor_get(v___x_515_, 3);
v_cache_521_ = lean_ctor_get(v___x_515_, 5);
v_recordedDeps_522_ = lean_ctor_get(v___x_515_, 6);
v_messages_523_ = lean_ctor_get(v___x_515_, 7);
v_infoState_524_ = lean_ctor_get(v___x_515_, 8);
v_snapshotTasks_525_ = lean_ctor_get(v___x_515_, 9);
v_isSharedCheck_553_ = !lean_is_exclusive(v___x_515_);
if (v_isSharedCheck_553_ == 0)
{
v___x_527_ = v___x_515_;
v_isShared_528_ = v_isSharedCheck_553_;
goto v_resetjp_526_;
}
else
{
lean_inc(v_snapshotTasks_525_);
lean_inc(v_infoState_524_);
lean_inc(v_messages_523_);
lean_inc(v_recordedDeps_522_);
lean_inc(v_cache_521_);
lean_inc(v_traceState_516_);
lean_inc(v_auxDeclNGen_520_);
lean_inc(v_ngen_519_);
lean_inc(v_nextMacroScope_518_);
lean_inc(v_env_517_);
lean_dec(v___x_515_);
v___x_527_ = lean_box(0);
v_isShared_528_ = v_isSharedCheck_553_;
goto v_resetjp_526_;
}
v_resetjp_526_:
{
uint64_t v_tid_529_; lean_object* v_traces_530_; lean_object* v___x_532_; uint8_t v_isShared_533_; uint8_t v_isSharedCheck_552_; 
v_tid_529_ = lean_ctor_get_uint64(v_traceState_516_, sizeof(void*)*1);
v_traces_530_ = lean_ctor_get(v_traceState_516_, 0);
v_isSharedCheck_552_ = !lean_is_exclusive(v_traceState_516_);
if (v_isSharedCheck_552_ == 0)
{
v___x_532_ = v_traceState_516_;
v_isShared_533_ = v_isSharedCheck_552_;
goto v_resetjp_531_;
}
else
{
lean_inc(v_traces_530_);
lean_dec(v_traceState_516_);
v___x_532_ = lean_box(0);
v_isShared_533_ = v_isSharedCheck_552_;
goto v_resetjp_531_;
}
v_resetjp_531_:
{
lean_object* v___x_534_; lean_object* v___x_535_; double v___x_536_; uint8_t v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; lean_object* v___x_540_; lean_object* v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; lean_object* v___x_545_; 
v___x_534_ = lean_box(0);
v___x_535_ = lean_box(0);
v___x_536_ = lean_float_of_bits(0ULL);
v___x_537_ = 0;
v___x_538_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__0));
v___x_539_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_539_, 0, v_cls_505_);
lean_ctor_set(v___x_539_, 1, v___x_535_);
lean_ctor_set(v___x_539_, 2, v___x_538_);
lean_ctor_set_float(v___x_539_, sizeof(void*)*3, v___x_536_);
lean_ctor_set_float(v___x_539_, sizeof(void*)*3 + 8, v___x_536_);
lean_ctor_set_uint8(v___x_539_, sizeof(void*)*3 + 16, v___x_537_);
v___x_540_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__1));
v___x_541_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_541_, 0, v___x_539_);
lean_ctor_set(v___x_541_, 1, v___y_513_);
lean_ctor_set(v___x_541_, 2, v___x_540_);
lean_inc(v_ref_512_);
v___x_542_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_542_, 0, v_ref_512_);
lean_ctor_set(v___x_542_, 1, v___x_541_);
v___x_543_ = l_Lean_PersistentArray_push___redArg(v_traces_530_, v___x_542_);
if (v_isShared_533_ == 0)
{
lean_ctor_set(v___x_532_, 0, v___x_543_);
v___x_545_ = v___x_532_;
goto v_reusejp_544_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v___x_543_);
lean_ctor_set_uint64(v_reuseFailAlloc_551_, sizeof(void*)*1, v_tid_529_);
v___x_545_ = v_reuseFailAlloc_551_;
goto v_reusejp_544_;
}
v_reusejp_544_:
{
lean_object* v___x_547_; 
if (v_isShared_528_ == 0)
{
lean_ctor_set(v___x_527_, 4, v___x_545_);
v___x_547_ = v___x_527_;
goto v_reusejp_546_;
}
else
{
lean_object* v_reuseFailAlloc_550_; 
v_reuseFailAlloc_550_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_550_, 0, v_env_517_);
lean_ctor_set(v_reuseFailAlloc_550_, 1, v_nextMacroScope_518_);
lean_ctor_set(v_reuseFailAlloc_550_, 2, v_ngen_519_);
lean_ctor_set(v_reuseFailAlloc_550_, 3, v_auxDeclNGen_520_);
lean_ctor_set(v_reuseFailAlloc_550_, 4, v___x_545_);
lean_ctor_set(v_reuseFailAlloc_550_, 5, v_cache_521_);
lean_ctor_set(v_reuseFailAlloc_550_, 6, v_recordedDeps_522_);
lean_ctor_set(v_reuseFailAlloc_550_, 7, v_messages_523_);
lean_ctor_set(v_reuseFailAlloc_550_, 8, v_infoState_524_);
lean_ctor_set(v_reuseFailAlloc_550_, 9, v_snapshotTasks_525_);
v___x_547_ = v_reuseFailAlloc_550_;
goto v_reusejp_546_;
}
v_reusejp_546_:
{
lean_object* v___x_548_; uint8_t v_tag_549_; 
v___x_548_ = lean_st_ref_put(v___y_510_, v___x_547_);
v_tag_549_ = 0;
struct lean_results_1 _res = {v___x_534_, v_tag_549_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___boxed(lean_object* v_cls_554_, lean_object* v_msg_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
lean_object* v_res_561_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v_cls_554_, v_msg_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_);
v_res_561_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_561_, 0, _res.v0);
}
lean_dec(v___y_559_);
lean_dec_ref(v___y_558_);
lean_dec(v___y_557_);
lean_dec_ref(v___y_556_);
return v_res_561_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0___boxed(lean_object* v_toInductionSubgoal_569_, lean_object* v_mvarId_570_, lean_object* v_fields_571_, lean_object* v_sz_572_, lean_object* v___x_573_, lean_object* v___x_574_, lean_object* v___x_575_, lean_object* v___y_576_, lean_object* v___y_577_, lean_object* v___y_578_, lean_object* v___y_579_, lean_object* v___y_580_, lean_object* v___y_581_){
_start:
{
size_t v_sz_boxed_582_; size_t v___x_13431__boxed_583_; uint8_t v___x_13433__boxed_584_; lean_object* v_res_585_; 
v_sz_boxed_582_ = lean_unbox_usize(v_sz_572_);
lean_dec(v_sz_572_);
v___x_13431__boxed_583_ = lean_unbox_usize(v___x_573_);
lean_dec(v___x_573_);
v___x_13433__boxed_584_ = lean_unbox(v___x_575_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0(v_toInductionSubgoal_569_, v_mvarId_570_, v_fields_571_, v_sz_boxed_582_, v___x_13431__boxed_583_, v___x_574_, v___x_13433__boxed_584_, v___y_576_, v___y_577_, v___y_578_, v___y_579_, v___y_580_);
v_res_585_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_585_, 0, _res.v0);
}
lean_dec(v___y_580_);
lean_dec_ref(v___y_579_);
lean_dec(v___y_578_);
lean_dec_ref(v___y_577_);
lean_dec(v___y_576_);
lean_dec_ref(v_fields_571_);
return v_res_585_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2(lean_object* v_val_586_, lean_object* v_as_587_, size_t v_sz_588_, size_t v_i_589_, lean_object* v_b_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_){
_start:
{
uint8_t v___x_597_; 
v___x_597_ = lean_usize_dec_lt(v_i_589_, v_sz_588_);
if (v___x_597_ == 0)
{
uint8_t v_tag_598_; 
v_tag_598_ = 0;
struct lean_results_1 _res = {v_b_590_, v_tag_598_};
return _res;
}
else
{
lean_object* v_a_599_; lean_object* v_toInductionSubgoal_600_; lean_object* v___x_602_; uint8_t v_isShared_603_; uint8_t v_isSharedCheck_629_; 
lean_dec_ref(v_b_590_);
v_a_599_ = lean_array_uget(v_as_587_, v_i_589_);
v_toInductionSubgoal_600_ = lean_ctor_get(v_a_599_, 0);
v_isSharedCheck_629_ = !lean_is_exclusive(v_a_599_);
if (v_isSharedCheck_629_ == 0)
{
lean_object* v_unused_630_; 
v_unused_630_ = lean_ctor_get(v_a_599_, 1);
lean_dec(v_unused_630_);
v___x_602_ = v_a_599_;
v_isShared_603_ = v_isSharedCheck_629_;
goto v_resetjp_601_;
}
else
{
lean_inc(v_toInductionSubgoal_600_);
lean_dec(v_a_599_);
v___x_602_ = lean_box(0);
v_isShared_603_ = v_isSharedCheck_629_;
goto v_resetjp_601_;
}
v_resetjp_601_:
{
lean_object* v_mvarId_604_; lean_object* v_fields_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; uint8_t v___x_609_; size_t v_sz_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___f_614_; lean_object* v___y_615_; uint8_t v___y_616_; 
v_mvarId_604_ = lean_ctor_get(v_toInductionSubgoal_600_, 0);
lean_inc_n(v_mvarId_604_, 2);
v_fields_605_ = lean_ctor_get(v_toInductionSubgoal_600_, 1);
lean_inc_ref(v_fields_605_);
v___x_606_ = lean_box(0);
v___x_607_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0));
v___x_608_ = lean_unsigned_to_nat(0u);
v___x_609_ = lean_nat_dec_eq(v_val_586_, v___x_608_);
v_sz_610_ = lean_array_size(v_fields_605_);
v___x_611_ = lean_box_usize(v_sz_610_);
v___x_612_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed__const__1));
v___x_613_ = lean_box(v___x_609_);
v___f_614_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0___boxed), 13, 7);
lean_closure_set(v___f_614_, 0, v_toInductionSubgoal_600_);
lean_closure_set(v___f_614_, 1, v_mvarId_604_);
lean_closure_set(v___f_614_, 2, v_fields_605_);
lean_closure_set(v___f_614_, 3, v___x_611_);
lean_closure_set(v___f_614_, 4, v___x_612_);
lean_closure_set(v___f_614_, 5, v___x_607_);
lean_closure_set(v___f_614_, 6, v___x_613_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(v_mvarId_604_, v___f_614_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_);
v___y_615_ = _res.v0;
v___y_616_ = _res.v1;
}
if (v___y_616_ == 0)
{
uint8_t v___x_617_; 
v___x_617_ = lean_unbox(v___y_615_);
lean_dec(v___y_615_);
if (v___x_617_ == 0)
{
lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_621_; 
v___x_618_ = lean_box(v___x_609_);
v___x_619_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_619_, 0, v___x_618_);
if (v_isShared_603_ == 0)
{
lean_ctor_set(v___x_602_, 1, v___x_606_);
lean_ctor_set(v___x_602_, 0, v___x_619_);
v___x_621_ = v___x_602_;
goto v_reusejp_620_;
}
else
{
lean_object* v_reuseFailAlloc_623_; 
v_reuseFailAlloc_623_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_623_, 0, v___x_619_);
lean_ctor_set(v_reuseFailAlloc_623_, 1, v___x_606_);
v___x_621_ = v_reuseFailAlloc_623_;
goto v_reusejp_620_;
}
v_reusejp_620_:
{
uint8_t v_tag_622_; 
v_tag_622_ = 0;
struct lean_results_1 _res = {v___x_621_, v_tag_622_};
return _res;
}
}
else
{
size_t v___x_624_; size_t v___x_625_; 
lean_del_object(v___x_602_);
v___x_624_ = ((size_t)1ULL);
v___x_625_ = lean_usize_add(v_i_589_, v___x_624_);
v_i_589_ = v___x_625_;
v_b_590_ = v___x_607_;
goto _start;
}
}
else
{
uint8_t v_tag_628_; 
lean_del_object(v___x_602_);
v_tag_628_ = 1;
struct lean_results_1 _res = {v___y_615_, v_tag_628_};
return _res;
}
}
}
}
}
static lean_object* _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__7(void){
_start:
{
lean_object* v___x_641_; lean_object* v___x_642_; lean_object* v___x_643_; 
v___x_641_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_642_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__6));
v___x_643_ = l_Lean_Name_append(v___x_642_, v___x_641_);
return v___x_643_;
}
}
static lean_object* _init_l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1(void){
_start:
{
lean_object* v___x_645_; lean_object* v___x_646_; 
v___x_645_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__0));
v___x_646_ = l_Lean_stringToMessageData(v___x_645_);
return v___x_646_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ElimEmptyInductive_elim___lam__0(lean_object* v_mvarId_647_, lean_object* v_fvarId_648_, lean_object* v___x_649_, uint8_t v___x_650_, lean_object* v___x_651_, lean_object* v_val_652_, uint8_t v___x_653_, lean_object* v___y_654_, lean_object* v___y_655_, lean_object* v___y_656_, lean_object* v___y_657_, lean_object* v___y_658_){
_start:
{
lean_object* v___y_660_; uint8_t v___y_661_; 
{
struct lean_results_1 _res = l_Lean_MVarId_cases(v_mvarId_647_, v_fvarId_648_, v___x_649_, v___x_650_, v___x_651_, v___x_650_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
v___y_660_ = _res.v0;
v___y_661_ = _res.v1;
}
if (v___y_661_ == 0)
{
lean_object* v___y_663_; lean_object* v___y_664_; lean_object* v___y_665_; lean_object* v___y_666_; lean_object* v___y_667_; lean_object* v_toCold_679_; lean_object* v_options_680_; uint8_t v_hasTrace_681_; 
v_toCold_679_ = lean_ctor_get(v___y_657_, 0);
v_options_680_ = lean_ctor_get(v_toCold_679_, 2);
v_hasTrace_681_ = lean_ctor_get_uint8(v_options_680_, sizeof(void*)*1);
if (v_hasTrace_681_ == 0)
{
v___y_663_ = v___y_654_;
v___y_664_ = v___y_655_;
v___y_665_ = v___y_656_;
v___y_666_ = v___y_657_;
v___y_667_ = v___y_658_;
goto v___jp_662_;
}
else
{
lean_object* v_inheritedTraceOptions_682_; lean_object* v___x_683_; lean_object* v___x_684_; uint8_t v___x_685_; 
v_inheritedTraceOptions_682_ = lean_ctor_get(v_toCold_679_, 11);
v___x_683_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_684_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___closed__7, &l_Lean_Meta_ElimEmptyInductive_elim___closed__7_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__7);
v___x_685_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_682_, v_options_680_, v___x_684_);
if (v___x_685_ == 0)
{
v___y_663_ = v___y_654_;
v___y_664_ = v___y_655_;
v___y_665_ = v___y_656_;
v___y_666_ = v___y_657_;
v___y_667_ = v___y_658_;
goto v___jp_662_;
}
else
{
lean_object* v___x_686_; lean_object* v___x_687_; lean_object* v___x_688_; lean_object* v___x_689_; lean_object* v___x_690_; lean_object* v___x_691_; lean_object* v___y_692_; uint8_t v___y_693_; 
v___x_686_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1, &l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1);
v___x_687_ = lean_array_get_size(v___y_660_);
v___x_688_ = l_Nat_reprFast(v___x_687_);
v___x_689_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_689_, 0, v___x_688_);
v___x_690_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_690_, 0, v___x_689_);
v___x_691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_691_, 0, v___x_686_);
lean_ctor_set(v___x_691_, 1, v___x_690_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v___x_683_, v___x_691_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
if (v___y_693_ == 0)
{
lean_dec(v___y_692_);
v___y_663_ = v___y_654_;
v___y_664_ = v___y_655_;
v___y_665_ = v___y_656_;
v___y_666_ = v___y_657_;
v___y_667_ = v___y_658_;
goto v___jp_662_;
}
else
{
uint8_t v_tag_694_; 
lean_dec(v___y_660_);
v_tag_694_ = 1;
struct lean_results_1 _res = {v___y_692_, v_tag_694_};
return _res;
}
}
}
v___jp_662_:
{
lean_object* v___x_668_; size_t v_sz_669_; size_t v___x_670_; lean_object* v___y_671_; uint8_t v___y_672_; 
v___x_668_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0));
v_sz_669_ = lean_array_size(v___y_660_);
v___x_670_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2(v_val_652_, v___y_660_, v_sz_669_, v___x_670_, v___x_668_, v___y_663_, v___y_664_, v___y_665_, v___y_666_, v___y_667_);
v___y_671_ = _res.v0;
v___y_672_ = _res.v1;
}
lean_dec(v___y_660_);
if (v___y_672_ == 0)
{
lean_object* v_fst_673_; 
v_fst_673_ = lean_ctor_get(v___y_671_, 0);
lean_inc(v_fst_673_);
lean_dec(v___y_671_);
if (!lean_is_scalar(v_fst_673_))
{
lean_object* v_val_676_; uint8_t v_tag_677_; 
v_val_676_ = lean_ctor_get(v_fst_673_, 0);
lean_inc(v_val_676_);
lean_dec_ref_known(v_fst_673_, 1);
v_tag_677_ = 0;
struct lean_results_1 _res = {v_val_676_, v_tag_677_};
return _res;
}
else
{
uint8_t v_tag_674_; lean_object* v___x_675_; 
v_tag_674_ = 0;
v___x_675_ = lean_box(v___x_653_);
struct lean_results_1 _res = {v___x_675_, v_tag_674_};
return _res;
}
}
else
{
uint8_t v_tag_678_; 
v_tag_678_ = 1;
struct lean_results_1 _res = {v___y_671_, v_tag_678_};
return _res;
}
}
}
else
{
uint8_t v___x_695_; 
v___x_695_ = l_Lean_Exception_isInterrupt(v___y_660_);
if (v___x_695_ == 0)
{
uint8_t v___x_696_; 
lean_inc(v___y_660_);
v___x_696_ = l_Lean_Exception_isRuntime(v___y_660_);
if (v___x_696_ == 0)
{
lean_object* v_toCold_697_; lean_object* v_options_698_; uint8_t v_hasTrace_699_; 
v_toCold_697_ = lean_ctor_get(v___y_657_, 0);
v_options_698_ = lean_ctor_get(v_toCold_697_, 2);
v_hasTrace_699_ = lean_ctor_get_uint8(v_options_698_, sizeof(void*)*1);
if (v_hasTrace_699_ == 0)
{
uint8_t v_tag_700_; lean_object* v___x_701_; 
lean_dec(v___y_660_);
v_tag_700_ = 0;
v___x_701_ = lean_box(v___x_650_);
struct lean_results_1 _res = {v___x_701_, v_tag_700_};
return _res;
}
else
{
lean_object* v_inheritedTraceOptions_702_; lean_object* v___x_703_; lean_object* v___x_704_; uint8_t v___x_705_; 
v_inheritedTraceOptions_702_ = lean_ctor_get(v_toCold_697_, 11);
v___x_703_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_704_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___closed__7, &l_Lean_Meta_ElimEmptyInductive_elim___closed__7_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__7);
v___x_705_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_702_, v_options_698_, v___x_704_);
if (v___x_705_ == 0)
{
uint8_t v_tag_706_; lean_object* v___x_707_; 
lean_dec(v___y_660_);
v_tag_706_ = 0;
v___x_707_ = lean_box(v___x_650_);
struct lean_results_1 _res = {v___x_707_, v_tag_706_};
return _res;
}
else
{
lean_object* v___x_708_; lean_object* v___y_709_; uint8_t v___y_710_; 
v___x_708_ = l_Lean_Exception_toMessageData(v___y_660_);
lean_dec(v___y_660_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v___x_703_, v___x_708_, v___y_655_, v___y_656_, v___y_657_, v___y_658_);
v___y_709_ = _res.v0;
v___y_710_ = _res.v1;
}
if (v___y_710_ == 0)
{
uint8_t v_tag_711_; lean_object* v___x_712_; 
lean_dec(v___y_709_);
v_tag_711_ = 0;
v___x_712_ = lean_box(v___x_650_);
struct lean_results_1 _res = {v___x_712_, v_tag_711_};
return _res;
}
else
{
uint8_t v_tag_713_; 
v_tag_713_ = 1;
struct lean_results_1 _res = {v___y_709_, v_tag_713_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_714_; 
v_tag_714_ = 1;
struct lean_results_1 _res = {v___y_660_, v_tag_714_};
return _res;
}
}
else
{
uint8_t v_tag_715_; 
v_tag_715_ = 1;
struct lean_results_1 _res = {v___y_660_, v_tag_715_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___lam__0___boxed(lean_object* v_mvarId_716_, lean_object* v_fvarId_717_, lean_object* v___x_718_, lean_object* v___x_719_, lean_object* v___x_720_, lean_object* v_val_721_, lean_object* v___x_722_, lean_object* v___y_723_, lean_object* v___y_724_, lean_object* v___y_725_, lean_object* v___y_726_, lean_object* v___y_727_, lean_object* v___y_728_){
_start:
{
uint8_t v___x_13551__boxed_729_; uint8_t v___x_13554__boxed_730_; lean_object* v_res_731_; 
v___x_13551__boxed_729_ = lean_unbox(v___x_719_);
v___x_13554__boxed_730_ = lean_unbox(v___x_722_);
{
struct lean_results_1 _res = l_Lean_Meta_ElimEmptyInductive_elim___lam__0(v_mvarId_716_, v_fvarId_717_, v___x_718_, v___x_13551__boxed_729_, v___x_720_, v_val_721_, v___x_13554__boxed_730_, v___y_723_, v___y_724_, v___y_725_, v___y_726_, v___y_727_);
v_res_731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_731_, 0, _res.v0);
}
lean_dec(v___y_727_);
lean_dec_ref(v___y_726_);
lean_dec(v___y_725_);
lean_dec_ref(v___y_724_);
lean_dec(v___y_723_);
lean_dec(v_val_721_);
return v_res_731_;
}
}
static lean_object* _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__9(void){
_start:
{
lean_object* v___x_733_; lean_object* v___x_734_; 
v___x_733_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__8));
v___x_734_ = l_Lean_stringToMessageData(v___x_733_);
return v___x_734_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_ElimEmptyInductive_elim(lean_object* v_mvarId_735_, lean_object* v_fvarId_736_, lean_object* v_a_737_, lean_object* v_a_738_, lean_object* v_a_739_, lean_object* v_a_740_, lean_object* v_a_741_){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; uint8_t v___x_749_; 
v___x_747_ = lean_st_ref_get(v_a_737_);
v___x_748_ = lean_unsigned_to_nat(0u);
v___x_749_ = lean_nat_dec_eq(v___x_747_, v___x_748_);
if (v___x_749_ == 0)
{
uint8_t v___x_750_; lean_object* v___x_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v___x_754_; lean_object* v___x_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; lean_object* v___f_759_; 
v___x_750_ = 1;
v___x_751_ = lean_st_ref_take(v_a_737_);
v___x_752_ = lean_unsigned_to_nat(1u);
v___x_753_ = lean_nat_sub(v___x_751_, v___x_752_);
lean_dec(v___x_751_);
v___x_754_ = lean_st_ref_put(v_a_737_, v___x_753_);
v___x_755_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__0));
v___x_756_ = lean_box(0);
v___x_757_ = lean_box(v___x_749_);
v___x_758_ = lean_box(v___x_750_);
v___f_759_ = lean_alloc_closure((void*)(l_Lean_Meta_ElimEmptyInductive_elim___lam__0___boxed), 13, 7);
lean_closure_set(v___f_759_, 0, v_mvarId_735_);
lean_closure_set(v___f_759_, 1, v_fvarId_736_);
lean_closure_set(v___f_759_, 2, v___x_755_);
lean_closure_set(v___f_759_, 3, v___x_757_);
lean_closure_set(v___f_759_, 4, v___x_756_);
lean_closure_set(v___f_759_, 5, v___x_747_);
lean_closure_set(v___f_759_, 6, v___x_758_);
return l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4(v___f_759_, v_a_737_, v_a_738_, v_a_739_, v_a_740_, v_a_741_);
}
else
{
lean_object* v_toCold_762_; lean_object* v_options_763_; uint8_t v_hasTrace_764_; 
lean_dec(v___x_747_);
lean_dec(v_fvarId_736_);
lean_dec(v_mvarId_735_);
v_toCold_762_ = lean_ctor_get(v_a_740_, 0);
v_options_763_ = lean_ctor_get(v_toCold_762_, 2);
v_hasTrace_764_ = lean_ctor_get_uint8(v_options_763_, sizeof(void*)*1);
if (v_hasTrace_764_ == 0)
{
goto v___jp_743_;
}
else
{
lean_object* v_inheritedTraceOptions_765_; lean_object* v___x_766_; lean_object* v___x_767_; uint8_t v___x_768_; 
v_inheritedTraceOptions_765_ = lean_ctor_get(v_toCold_762_, 11);
v___x_766_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_767_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___closed__7, &l_Lean_Meta_ElimEmptyInductive_elim___closed__7_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__7);
v___x_768_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_765_, v_options_763_, v___x_767_);
if (v___x_768_ == 0)
{
goto v___jp_743_;
}
else
{
lean_object* v___x_769_; lean_object* v___y_770_; uint8_t v___y_771_; 
v___x_769_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___closed__9, &l_Lean_Meta_ElimEmptyInductive_elim___closed__9_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__9);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v___x_766_, v___x_769_, v_a_738_, v_a_739_, v_a_740_, v_a_741_);
v___y_770_ = _res.v0;
v___y_771_ = _res.v1;
}
if (v___y_771_ == 0)
{
lean_dec(v___y_770_);
goto v___jp_743_;
}
else
{
uint8_t v_tag_772_; 
v_tag_772_ = 1;
struct lean_results_1 _res = {v___y_770_, v_tag_772_};
return _res;
}
}
}
}
v___jp_743_:
{
uint8_t v___x_744_; uint8_t v_tag_745_; lean_object* v___x_746_; 
v___x_744_ = 0;
v_tag_745_ = 0;
v___x_746_ = lean_box(v___x_744_);
struct lean_results_1 _res = {v___x_746_, v_tag_745_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0(lean_object* v___x_773_, lean_object* v___x_774_, lean_object* v_as_775_, size_t v_sz_776_, size_t v_i_777_, lean_object* v_b_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_){
_start:
{
lean_object* v_a_786_; uint8_t v___x_791_; 
v___x_791_ = lean_usize_dec_lt(v_i_777_, v_sz_776_);
if (v___x_791_ == 0)
{
uint8_t v_tag_792_; 
lean_dec(v___x_774_);
lean_dec_ref(v___x_773_);
v_tag_792_ = 0;
struct lean_results_1 _res = {v_b_778_, v_tag_792_};
return _res;
}
else
{
lean_object* v_subst_793_; lean_object* v___x_794_; lean_object* v___x_795_; lean_object* v_a_796_; lean_object* v___x_797_; uint8_t v___x_798_; 
lean_dec_ref(v_b_778_);
v_subst_793_ = lean_ctor_get(v___x_773_, 2);
v___x_794_ = lean_box(0);
v___x_795_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0));
v_a_796_ = lean_array_uget_borrowed(v_as_775_, v_i_777_);
lean_inc(v_subst_793_);
v___x_797_ = l_Lean_Meta_FVarSubst_apply(v_subst_793_, v_a_796_);
v___x_798_ = l_Lean_Expr_isFVar(v___x_797_);
if (v___x_798_ == 0)
{
lean_dec_ref(v___x_797_);
v_a_786_ = v___x_795_;
goto v___jp_785_;
}
else
{
lean_object* v___x_799_; lean_object* v___y_800_; uint8_t v___y_801_; 
v___x_799_ = l_Lean_Expr_fvarId_x21(v___x_797_);
lean_dec_ref(v___x_797_);
lean_inc(v___x_799_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(v___x_799_, v___y_780_, v___y_781_, v___y_782_, v___y_783_);
v___y_800_ = _res.v0;
v___y_801_ = _res.v1;
}
if (v___y_801_ == 0)
{
uint8_t v___x_802_; 
v___x_802_ = lean_unbox(v___y_800_);
lean_dec(v___y_800_);
if (v___x_802_ == 0)
{
lean_dec(v___x_799_);
v_a_786_ = v___x_795_;
goto v___jp_785_;
}
else
{
lean_object* v___y_803_; uint8_t v___y_804_; 
lean_inc(v___x_774_);
{
struct lean_results_1 _res = l_Lean_Meta_ElimEmptyInductive_elim(v___x_774_, v___x_799_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_);
v___y_803_ = _res.v0;
v___y_804_ = _res.v1;
}
if (v___y_804_ == 0)
{
uint8_t v___x_805_; 
v___x_805_ = lean_unbox(v___y_803_);
lean_dec(v___y_803_);
if (v___x_805_ == 0)
{
v_a_786_ = v___x_795_;
goto v___jp_785_;
}
else
{
lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; uint8_t v_tag_809_; 
lean_dec(v___x_774_);
lean_dec_ref(v___x_773_);
v___x_806_ = lean_box(v___x_798_);
v___x_807_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_807_, 0, v___x_806_);
v___x_808_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_808_, 0, v___x_807_);
lean_ctor_set(v___x_808_, 1, v___x_794_);
v_tag_809_ = 0;
struct lean_results_1 _res = {v___x_808_, v_tag_809_};
return _res;
}
}
else
{
uint8_t v_tag_810_; 
lean_dec(v___x_774_);
lean_dec_ref(v___x_773_);
v_tag_810_ = 1;
struct lean_results_1 _res = {v___y_803_, v_tag_810_};
return _res;
}
}
}
else
{
uint8_t v_tag_811_; 
lean_dec(v___x_799_);
lean_dec(v___x_774_);
lean_dec_ref(v___x_773_);
v_tag_811_ = 1;
struct lean_results_1 _res = {v___y_800_, v_tag_811_};
return _res;
}
}
}
v___jp_785_:
{
size_t v___x_787_; size_t v___x_788_; 
v___x_787_ = ((size_t)1ULL);
v___x_788_ = lean_usize_add(v_i_777_, v___x_787_);
lean_inc_ref(v_a_786_);
v_i_777_ = v___x_788_;
v_b_778_ = v_a_786_;
goto _start;
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0(lean_object* v_toInductionSubgoal_812_, lean_object* v_mvarId_813_, lean_object* v_fields_814_, size_t v_sz_815_, size_t v___x_816_, lean_object* v___x_817_, uint8_t v___x_818_, lean_object* v___y_819_, lean_object* v___y_820_, lean_object* v___y_821_, lean_object* v___y_822_, lean_object* v___y_823_){
_start:
{
lean_object* v___y_825_; uint8_t v___y_826_; 
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0(v_toInductionSubgoal_812_, v_mvarId_813_, v_fields_814_, v_sz_815_, v___x_816_, v___x_817_, v___y_819_, v___y_820_, v___y_821_, v___y_822_, v___y_823_);
v___y_825_ = _res.v0;
v___y_826_ = _res.v1;
}
if (v___y_826_ == 0)
{
lean_object* v_fst_827_; 
v_fst_827_ = lean_ctor_get(v___y_825_, 0);
lean_inc(v_fst_827_);
lean_dec(v___y_825_);
if (!lean_is_scalar(v_fst_827_))
{
lean_object* v_val_830_; uint8_t v_tag_831_; 
v_val_830_ = lean_ctor_get(v_fst_827_, 0);
lean_inc(v_val_830_);
lean_dec_ref_known(v_fst_827_, 1);
v_tag_831_ = 0;
struct lean_results_1 _res = {v_val_830_, v_tag_831_};
return _res;
}
else
{
uint8_t v_tag_828_; lean_object* v___x_829_; 
v_tag_828_ = 0;
v___x_829_ = lean_box(v___x_818_);
struct lean_results_1 _res = {v___x_829_, v_tag_828_};
return _res;
}
}
else
{
uint8_t v_tag_832_; 
v_tag_832_ = 1;
struct lean_results_1 _res = {v___y_825_, v_tag_832_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed(lean_object* v_val_833_, lean_object* v_as_834_, lean_object* v_sz_835_, lean_object* v_i_836_, lean_object* v_b_837_, lean_object* v___y_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v___y_841_, lean_object* v___y_842_, lean_object* v___y_843_){
_start:
{
size_t v_sz_boxed_844_; size_t v_i_boxed_845_; lean_object* v_res_846_; 
v_sz_boxed_844_ = lean_unbox_usize(v_sz_835_);
lean_dec(v_sz_835_);
v_i_boxed_845_ = lean_unbox_usize(v_i_836_);
lean_dec(v_i_836_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2(v_val_833_, v_as_834_, v_sz_boxed_844_, v_i_boxed_845_, v_b_837_, v___y_838_, v___y_839_, v___y_840_, v___y_841_, v___y_842_);
v_res_846_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_846_, 0, _res.v0);
}
lean_dec(v___y_842_);
lean_dec_ref(v___y_841_);
lean_dec(v___y_840_);
lean_dec_ref(v___y_839_);
lean_dec(v___y_838_);
lean_dec_ref(v_as_834_);
lean_dec(v_val_833_);
return v_res_846_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0___boxed(lean_object* v___x_847_, lean_object* v___x_848_, lean_object* v_as_849_, lean_object* v_sz_850_, lean_object* v_i_851_, lean_object* v_b_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_, lean_object* v___y_857_, lean_object* v___y_858_){
_start:
{
size_t v_sz_boxed_859_; size_t v_i_boxed_860_; lean_object* v_res_861_; 
v_sz_boxed_859_ = lean_unbox_usize(v_sz_850_);
lean_dec(v_sz_850_);
v_i_boxed_860_ = lean_unbox_usize(v_i_851_);
lean_dec(v_i_851_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0(v___x_847_, v___x_848_, v_as_849_, v_sz_boxed_859_, v_i_boxed_860_, v_b_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_, v___y_857_);
v_res_861_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_861_, 0, _res.v0);
}
lean_dec(v___y_857_);
lean_dec_ref(v___y_856_);
lean_dec(v___y_855_);
lean_dec_ref(v___y_854_);
lean_dec(v___y_853_);
lean_dec_ref(v_as_849_);
return v_res_861_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___boxed(lean_object* v_mvarId_862_, lean_object* v_fvarId_863_, lean_object* v_a_864_, lean_object* v_a_865_, lean_object* v_a_866_, lean_object* v_a_867_, lean_object* v_a_868_, lean_object* v_a_869_){
_start:
{
lean_object* v_res_870_; 
{
struct lean_results_1 _res = l_Lean_Meta_ElimEmptyInductive_elim(v_mvarId_862_, v_fvarId_863_, v_a_864_, v_a_865_, v_a_866_, v_a_867_, v_a_868_);
v_res_870_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_870_, 0, _res.v0);
}
lean_dec(v_a_868_);
lean_dec_ref(v_a_867_);
lean_dec(v_a_866_);
lean_dec_ref(v_a_865_);
lean_dec(v_a_864_);
return v_res_870_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3(lean_object* v_cls_871_, lean_object* v_msg_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
return l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v_cls_871_, v_msg_872_, v___y_874_, v___y_875_, v___y_876_, v___y_877_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___boxed(lean_object* v_cls_881_, lean_object* v_msg_882_, lean_object* v___y_883_, lean_object* v___y_884_, lean_object* v___y_885_, lean_object* v___y_886_, lean_object* v___y_887_, lean_object* v___y_888_){
_start:
{
lean_object* v_res_889_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3(v_cls_881_, v_msg_882_, v___y_883_, v___y_884_, v___y_885_, v___y_886_, v___y_887_);
v_res_889_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_889_, 0, _res.v0);
}
lean_dec(v___y_887_);
lean_dec_ref(v___y_886_);
lean_dec(v___y_885_);
lean_dec_ref(v___y_884_);
lean_dec(v___y_883_);
return v_res_889_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0(lean_object* v_x_890_, lean_object* v___y_891_, lean_object* v___y_892_, lean_object* v___y_893_, lean_object* v___y_894_){
_start:
{
lean_object* v___y_896_; uint8_t v___y_897_; 
{
struct lean_results_1 _res = l_Lean_Meta_saveState___redArg(v___y_892_, v___y_894_);
v___y_896_ = _res.v0;
v___y_897_ = _res.v1;
}
if (v___y_897_ == 0)
{
lean_object* v___y_899_; lean_object* v_a_900_; lean_object* v___x_907_; 
lean_inc(v___y_894_);
lean_inc_ref(v___y_893_);
lean_inc(v___y_892_);
lean_inc_ref(v___y_891_);
v___x_907_ = lean_apply_5(v_x_890_, v___y_891_, v___y_892_, v___y_893_, v___y_894_, lean_box(0));
if (lean_ptr_tag(v___x_907_) == 0)
{
lean_object* v_a_908_; uint8_t v___x_909_; 
v_a_908_ = lean_ctor_get(v___x_907_, 0);
lean_inc(v_a_908_);
v___x_909_ = lean_unbox(v_a_908_);
if (v___x_909_ == 0)
{
lean_object* v___x_911_; uint8_t v_isShared_912_; uint8_t v_isSharedCheck_919_; 
v_isSharedCheck_919_ = !lean_is_exclusive(v___x_907_);
if (v_isSharedCheck_919_ == 0)
{
lean_object* v_unused_920_; 
v_unused_920_ = lean_ctor_get(v___x_907_, 0);
lean_dec(v_unused_920_);
v___x_911_ = v___x_907_;
v_isShared_912_ = v_isSharedCheck_919_;
goto v_resetjp_910_;
}
else
{
lean_dec(v___x_907_);
v___x_911_ = lean_box(0);
v_isShared_912_ = v_isSharedCheck_919_;
goto v_resetjp_910_;
}
v_resetjp_910_:
{
lean_object* v___y_913_; uint8_t v___y_914_; 
lean_inc(v___y_896_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_896_, v___y_892_, v___y_894_);
v___y_913_ = _res.v0;
v___y_914_ = _res.v1;
}
if (v___y_914_ == 0)
{
uint8_t v_tag_915_; 
lean_dec(v___y_913_);
lean_del_object(v___x_911_);
lean_dec(v___y_896_);
v_tag_915_ = 0;
struct lean_results_1 _res = {v_a_908_, v_tag_915_};
return _res;
}
else
{
lean_object* v___x_917_; 
lean_dec(v_a_908_);
lean_inc(v___y_913_);
if (v_isShared_912_ == 0)
{
lean_ctor_set_tag(v___x_911_, 1);
lean_ctor_set(v___x_911_, 0, v___y_913_);
v___x_917_ = v___x_911_;
goto v_reusejp_916_;
}
else
{
lean_object* v_reuseFailAlloc_918_; 
v_reuseFailAlloc_918_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_918_, 0, v___y_913_);
v___x_917_ = v_reuseFailAlloc_918_;
goto v_reusejp_916_;
}
v_reusejp_916_:
{
v___y_899_ = v___x_917_;
v_a_900_ = v___y_913_;
goto v___jp_898_;
}
}
}
}
else
{
lean_dec(v_a_908_);
lean_dec(v___y_896_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_907_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_907_);
lean_dec_ref(v___x_907_);
return _res;
}
}
else
{
lean_object* v_a_921_; 
v_a_921_ = lean_ctor_get(v___x_907_, 0);
lean_inc(v_a_921_);
v___y_899_ = v___x_907_;
v_a_900_ = v_a_921_;
goto v___jp_898_;
}
v___jp_898_:
{
uint8_t v___x_901_; 
v___x_901_ = l_Lean_Exception_isInterrupt(v_a_900_);
if (v___x_901_ == 0)
{
uint8_t v___x_902_; 
lean_inc_ref(v_a_900_);
v___x_902_ = l_Lean_Exception_isRuntime(v_a_900_);
if (v___x_902_ == 0)
{
lean_object* v___y_903_; uint8_t v___y_904_; 
lean_dec_ref(v___y_899_);
{
struct lean_results_1 _res = l_Lean_Meta_SavedState_restore___redArg(v___y_896_, v___y_892_, v___y_894_);
v___y_903_ = _res.v0;
v___y_904_ = _res.v1;
}
if (v___y_904_ == 0)
{
uint8_t v_tag_905_; 
lean_dec(v___y_903_);
v_tag_905_ = 1;
struct lean_results_1 _res = {v_a_900_, v_tag_905_};
return _res;
}
else
{
uint8_t v_tag_906_; 
lean_dec_ref(v_a_900_);
v_tag_906_ = 1;
struct lean_results_1 _res = {v___y_903_, v_tag_906_};
return _res;
}
}
else
{
lean_dec_ref(v_a_900_);
lean_dec(v___y_896_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_899_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_899_);
lean_dec_ref(v___y_899_);
return _res;
}
}
else
{
lean_dec_ref(v_a_900_);
lean_dec(v___y_896_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___y_899_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___y_899_);
lean_dec_ref(v___y_899_);
return _res;
}
}
}
else
{
uint8_t v_tag_922_; 
lean_dec_ref(v_x_890_);
v_tag_922_ = 1;
struct lean_results_1 _res = {v___y_896_, v_tag_922_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0___boxed(lean_object* v_x_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_){
_start:
{
lean_object* v_res_929_; 
{
struct lean_results_1 _res = l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0(v_x_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_);
v_res_929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_929_, 0, _res.v0);
}
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
return v_res_929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(lean_object* v_mvarId_930_, lean_object* v_x_931_, lean_object* v___y_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_){
_start:
{
lean_object* v___y_937_; uint8_t v___y_938_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_930_, v_x_931_, v___y_932_, v___y_933_, v___y_934_, v___y_935_);
v___y_937_ = _res.v0;
v___y_938_ = _res.v1;
}
if (v___y_938_ == 0)
{
uint8_t v_tag_939_; 
v_tag_939_ = 0;
struct lean_results_1 _res = {v___y_937_, v_tag_939_};
return _res;
}
else
{
uint8_t v_tag_940_; 
v_tag_940_ = 1;
struct lean_results_1 _res = {v___y_937_, v_tag_940_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg___boxed(lean_object* v_mvarId_941_, lean_object* v_x_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_){
_start:
{
lean_object* v_res_948_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_941_, v_x_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_);
v_res_948_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_948_, 0, _res.v0);
}
lean_dec(v___y_946_);
lean_dec_ref(v___y_945_);
lean_dec(v___y_944_);
lean_dec_ref(v___y_943_);
return v_res_948_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1(lean_object* v_00_u03b1_949_, lean_object* v_mvarId_950_, lean_object* v_x_951_, lean_object* v___y_952_, lean_object* v___y_953_, lean_object* v___y_954_, lean_object* v___y_955_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_950_, v_x_951_, v___y_952_, v___y_953_, v___y_954_, v___y_955_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___boxed(lean_object* v_00_u03b1_959_, lean_object* v_mvarId_960_, lean_object* v_x_961_, lean_object* v___y_962_, lean_object* v___y_963_, lean_object* v___y_964_, lean_object* v___y_965_, lean_object* v___y_966_){
_start:
{
lean_object* v_res_967_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1(v_00_u03b1_959_, v_mvarId_960_, v_x_961_, v___y_962_, v___y_963_, v___y_964_, v___y_965_);
v_res_967_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_967_, 0, _res.v0);
}
lean_dec(v___y_965_);
lean_dec_ref(v___y_964_);
lean_dec(v___y_963_);
lean_dec_ref(v___y_962_);
return v_res_967_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimEmptyInductive___lam__0(lean_object* v_mvarId_968_, lean_object* v_fuel_969_, lean_object* v_fvarId_970_, lean_object* v___y_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_){
_start:
{
lean_object* v___y_976_; uint8_t v___y_977_; 
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_mvarId_968_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
v___y_976_ = _res.v0;
v___y_977_ = _res.v1;
}
if (v___y_977_ == 0)
{
lean_object* v___x_978_; lean_object* v___y_979_; uint8_t v___y_980_; 
v___x_978_ = lean_st_mk_ref(v_fuel_969_);
{
struct lean_results_1 _res = l_Lean_Meta_ElimEmptyInductive_elim(v___y_976_, v_fvarId_970_, v___x_978_, v___y_971_, v___y_972_, v___y_973_, v___y_974_);
v___y_979_ = _res.v0;
v___y_980_ = _res.v1;
}
if (v___y_980_ == 0)
{
lean_object* v___x_981_; uint8_t v_tag_982_; 
v___x_981_ = lean_st_ref_get(v___x_978_);
lean_dec(v___x_978_);
lean_dec(v___x_981_);
v_tag_982_ = 0;
struct lean_results_1 _res = {v___y_979_, v_tag_982_};
return _res;
}
else
{
lean_dec(v___x_978_);
struct lean_results_1 _res = {v___y_979_, v___y_980_};
return _res;
}
}
else
{
uint8_t v_tag_983_; 
lean_dec(v_fvarId_970_);
lean_dec(v_fuel_969_);
v_tag_983_ = 1;
struct lean_results_1 _res = {v___y_976_, v_tag_983_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__0___boxed(lean_object* v_mvarId_984_, lean_object* v_fuel_985_, lean_object* v_fvarId_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_){
_start:
{
lean_object* v_res_992_; 
{
struct lean_results_1 _res = l_Lean_Meta_elimEmptyInductive___lam__0(v_mvarId_984_, v_fuel_985_, v_fvarId_986_, v___y_987_, v___y_988_, v___y_989_, v___y_990_);
v_res_992_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_992_, 0, _res.v0);
}
lean_dec(v___y_990_);
lean_dec_ref(v___y_989_);
lean_dec(v___y_988_);
lean_dec_ref(v___y_987_);
return v_res_992_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimEmptyInductive___lam__1(lean_object* v_fvarId_993_, lean_object* v___f_994_, lean_object* v___y_995_, lean_object* v___y_996_, lean_object* v___y_997_, lean_object* v___y_998_){
_start:
{
lean_object* v___y_1000_; uint8_t v___y_1001_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(v_fvarId_993_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
v___y_1000_ = _res.v0;
v___y_1001_ = _res.v1;
}
if (v___y_1001_ == 0)
{
uint8_t v___x_1002_; 
v___x_1002_ = lean_unbox(v___y_1000_);
if (v___x_1002_ == 0)
{
lean_dec_ref(v___f_994_);
struct lean_results_1 _res = {v___y_1000_, v___y_1001_};
return _res;
}
else
{
lean_dec(v___y_1000_);
return l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0(v___f_994_, v___y_995_, v___y_996_, v___y_997_, v___y_998_);
}
}
else
{
lean_dec_ref(v___f_994_);
struct lean_results_1 _res = {v___y_1000_, v___y_1001_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__1___boxed(lean_object* v_fvarId_1005_, lean_object* v___f_1006_, lean_object* v___y_1007_, lean_object* v___y_1008_, lean_object* v___y_1009_, lean_object* v___y_1010_, lean_object* v___y_1011_){
_start:
{
lean_object* v_res_1012_; 
{
struct lean_results_1 _res = l_Lean_Meta_elimEmptyInductive___lam__1(v_fvarId_1005_, v___f_1006_, v___y_1007_, v___y_1008_, v___y_1009_, v___y_1010_);
v_res_1012_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1012_, 0, _res.v0);
}
lean_dec(v___y_1010_);
lean_dec_ref(v___y_1009_);
lean_dec(v___y_1008_);
lean_dec_ref(v___y_1007_);
return v_res_1012_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_elimEmptyInductive(lean_object* v_mvarId_1013_, lean_object* v_fvarId_1014_, lean_object* v_fuel_1015_, lean_object* v_a_1016_, lean_object* v_a_1017_, lean_object* v_a_1018_, lean_object* v_a_1019_){
_start:
{
lean_object* v___f_1021_; lean_object* v___f_1022_; 
lean_inc(v_fvarId_1014_);
lean_inc(v_mvarId_1013_);
v___f_1021_ = lean_alloc_closure((void*)(l_Lean_Meta_elimEmptyInductive___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1021_, 0, v_mvarId_1013_);
lean_closure_set(v___f_1021_, 1, v_fuel_1015_);
lean_closure_set(v___f_1021_, 2, v_fvarId_1014_);
v___f_1022_ = lean_alloc_closure((void*)(l_Lean_Meta_elimEmptyInductive___lam__1___boxed), 7, 2);
lean_closure_set(v___f_1022_, 0, v_fvarId_1014_);
lean_closure_set(v___f_1022_, 1, v___f_1021_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_1013_, v___f_1022_, v_a_1016_, v_a_1017_, v_a_1018_, v_a_1019_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___boxed(lean_object* v_mvarId_1025_, lean_object* v_fvarId_1026_, lean_object* v_fuel_1027_, lean_object* v_a_1028_, lean_object* v_a_1029_, lean_object* v_a_1030_, lean_object* v_a_1031_, lean_object* v_a_1032_){
_start:
{
lean_object* v_res_1033_; 
{
struct lean_results_1 _res = l_Lean_Meta_elimEmptyInductive(v_mvarId_1025_, v_fvarId_1026_, v_fuel_1027_, v_a_1028_, v_a_1029_, v_a_1030_, v_a_1031_);
v_res_1033_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1033_, 0, _res.v0);
}
lean_dec(v_a_1031_);
lean_dec_ref(v_a_1030_);
lean_dec(v_a_1029_);
lean_dec_ref(v_a_1028_);
return v_res_1033_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isGenDiseq(lean_object* v_e_1034_){
_start:
{
uint8_t v___x_1035_; 
v___x_1035_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_e_1034_);
return v___x_1035_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isGenDiseq___boxed(lean_object* v_e_1036_){
_start:
{
uint8_t v_res_1037_; lean_object* v_r_1038_; 
v_res_1037_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isGenDiseq(v_e_1036_);
lean_dec_ref(v_e_1036_);
v_r_1038_ = lean_box(v_res_1037_);
return v_r_1038_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go(lean_object* v_e_1039_, lean_object* v_acc_1040_){
_start:
{
if (lean_ptr_tag(v_e_1039_) == 7)
{
lean_object* v_binderType_1041_; lean_object* v_body_1042_; uint8_t v___y_1044_; lean_object* v___x_1048_; uint8_t v___x_1049_; 
v_binderType_1041_ = lean_ctor_get(v_e_1039_, 1);
v_body_1042_ = lean_ctor_get(v_e_1039_, 2);
v___x_1048_ = lean_unsigned_to_nat(0u);
v___x_1049_ = lean_expr_has_loose_bvar(v_body_1042_, v___x_1048_);
if (v___x_1049_ == 0)
{
uint8_t v___x_1050_; 
v___x_1050_ = l_Lean_Expr_isEq(v_binderType_1041_);
if (v___x_1050_ == 0)
{
uint8_t v___x_1051_; 
v___x_1051_ = l_Lean_Expr_isHEq(v_binderType_1041_);
v___y_1044_ = v___x_1051_;
goto v___jp_1043_;
}
else
{
v___y_1044_ = v___x_1050_;
goto v___jp_1043_;
}
}
else
{
uint8_t v___x_1052_; 
v___x_1052_ = 0;
v___y_1044_ = v___x_1052_;
goto v___jp_1043_;
}
v___jp_1043_:
{
lean_object* v___x_1045_; lean_object* v___x_1046_; 
v___x_1045_ = lean_box(v___y_1044_);
v___x_1046_ = lean_array_push(v_acc_1040_, v___x_1045_);
v_e_1039_ = v_body_1042_;
v_acc_1040_ = v___x_1046_;
goto _start;
}
}
else
{
return v_acc_1040_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go___boxed(lean_object* v_e_1053_, lean_object* v_acc_1054_){
_start:
{
lean_object* v_res_1055_; 
v_res_1055_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go(v_e_1053_, v_acc_1054_);
lean_dec_ref(v_e_1053_);
return v_res_1055_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqMask(lean_object* v_e_1058_){
_start:
{
lean_object* v___x_1059_; lean_object* v___x_1060_; 
v___x_1059_ = ((lean_object*)(l_Lean_Meta_mkGenDiseqMask___closed__0));
v___x_1060_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go(v_e_1058_, v___x_1059_);
return v___x_1060_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqMask___boxed(lean_object* v_e_1061_){
_start:
{
lean_object* v_res_1062_; 
v_res_1062_ = l_Lean_Meta_mkGenDiseqMask(v_e_1061_);
lean_dec_ref(v_e_1061_);
return v_res_1062_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0(lean_object* v_msg_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_){
_start:
{
lean_object* v___f_1070_; lean_object* v___x_3073__overap_1071_; lean_object* v___x_1072_; 
v___f_1070_ = ((lean_object*)(l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___closed__0));
v___x_3073__overap_1071_ = lean_panic_fn_borrowed(v___f_1070_, v_msg_1064_);
lean_inc(v___y_1068_);
lean_inc_ref(v___y_1067_);
lean_inc(v___y_1066_);
lean_inc_ref(v___y_1065_);
v___x_1072_ = lean_apply_5(v___x_3073__overap_1071_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1072_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1072_);
lean_dec_ref(v___x_1072_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___boxed(lean_object* v_msg_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_, lean_object* v___y_1078_){
_start:
{
lean_object* v_res_1079_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0(v_msg_1073_, v___y_1074_, v___y_1075_, v___y_1076_, v___y_1077_);
v_res_1079_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1079_, 0, _res.v0);
}
lean_dec(v___y_1077_);
lean_dec_ref(v___y_1076_);
lean_dec(v___y_1075_);
lean_dec_ref(v___y_1074_);
return v_res_1079_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(lean_object* v_e_1080_, lean_object* v___y_1081_){
_start:
{
uint8_t v___x_1083_; 
v___x_1083_ = l_Lean_Expr_hasMVar(v_e_1080_);
if (v___x_1083_ == 0)
{
uint8_t v_tag_1084_; 
v_tag_1084_ = 0;
struct lean_results_1 _res = {v_e_1080_, v_tag_1084_};
return _res;
}
else
{
lean_object* v___x_1085_; lean_object* v_mctx_1086_; lean_object* v___x_1087_; lean_object* v_fst_1088_; lean_object* v_snd_1089_; lean_object* v___x_1090_; lean_object* v_cache_1091_; lean_object* v_zetaDeltaFVarIds_1092_; lean_object* v_postponed_1093_; lean_object* v_diag_1094_; lean_object* v___x_1096_; uint8_t v_isShared_1097_; uint8_t v_isSharedCheck_1103_; 
v___x_1085_ = lean_st_ref_get(v___y_1081_);
v_mctx_1086_ = lean_ctor_get(v___x_1085_, 0);
lean_inc_ref(v_mctx_1086_);
lean_dec(v___x_1085_);
v___x_1087_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1080_, v_mctx_1086_);
v_fst_1088_ = lean_ctor_get(v___x_1087_, 0);
lean_inc(v_fst_1088_);
v_snd_1089_ = lean_ctor_get(v___x_1087_, 1);
lean_inc(v_snd_1089_);
lean_dec_ref(v___x_1087_);
v___x_1090_ = lean_st_ref_take(v___y_1081_);
v_cache_1091_ = lean_ctor_get(v___x_1090_, 1);
v_zetaDeltaFVarIds_1092_ = lean_ctor_get(v___x_1090_, 2);
v_postponed_1093_ = lean_ctor_get(v___x_1090_, 3);
v_diag_1094_ = lean_ctor_get(v___x_1090_, 4);
v_isSharedCheck_1103_ = !lean_is_exclusive(v___x_1090_);
if (v_isSharedCheck_1103_ == 0)
{
lean_object* v_unused_1104_; 
v_unused_1104_ = lean_ctor_get(v___x_1090_, 0);
lean_dec(v_unused_1104_);
v___x_1096_ = v___x_1090_;
v_isShared_1097_ = v_isSharedCheck_1103_;
goto v_resetjp_1095_;
}
else
{
lean_inc(v_diag_1094_);
lean_inc(v_postponed_1093_);
lean_inc(v_zetaDeltaFVarIds_1092_);
lean_inc(v_cache_1091_);
lean_dec(v___x_1090_);
v___x_1096_ = lean_box(0);
v_isShared_1097_ = v_isSharedCheck_1103_;
goto v_resetjp_1095_;
}
v_resetjp_1095_:
{
lean_object* v___x_1099_; 
if (v_isShared_1097_ == 0)
{
lean_ctor_set(v___x_1096_, 0, v_snd_1089_);
v___x_1099_ = v___x_1096_;
goto v_reusejp_1098_;
}
else
{
lean_object* v_reuseFailAlloc_1102_; 
v_reuseFailAlloc_1102_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1102_, 0, v_snd_1089_);
lean_ctor_set(v_reuseFailAlloc_1102_, 1, v_cache_1091_);
lean_ctor_set(v_reuseFailAlloc_1102_, 2, v_zetaDeltaFVarIds_1092_);
lean_ctor_set(v_reuseFailAlloc_1102_, 3, v_postponed_1093_);
lean_ctor_set(v_reuseFailAlloc_1102_, 4, v_diag_1094_);
v___x_1099_ = v_reuseFailAlloc_1102_;
goto v_reusejp_1098_;
}
v_reusejp_1098_:
{
lean_object* v___x_1100_; uint8_t v_tag_1101_; 
v___x_1100_ = lean_st_ref_put(v___y_1081_, v___x_1099_);
v_tag_1101_ = 0;
struct lean_results_1 _res = {v_fst_1088_, v_tag_1101_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg___boxed(lean_object* v_e_1105_, lean_object* v___y_1106_, lean_object* v___y_1107_){
_start:
{
lean_object* v_res_1108_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v_e_1105_, v___y_1106_);
v_res_1108_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1108_, 0, _res.v0);
}
lean_dec(v___y_1106_);
return v_res_1108_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2(lean_object* v_e_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v_e_1109_, v___y_1111_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___boxed(lean_object* v_e_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
lean_object* v_res_1123_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2(v_e_1117_, v___y_1118_, v___y_1119_, v___y_1120_, v___y_1121_);
v_res_1123_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1123_, 0, _res.v0);
}
lean_dec(v___y_1121_);
lean_dec_ref(v___y_1120_);
lean_dec(v___y_1119_);
lean_dec_ref(v___y_1118_);
return v_res_1123_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(lean_object* v_k_1124_, uint8_t v_allowLevelAssignments_1125_, lean_object* v___y_1126_, lean_object* v___y_1127_, lean_object* v___y_1128_, lean_object* v___y_1129_){
_start:
{
lean_object* v___y_1131_; uint8_t v___y_1132_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_1125_, v_k_1124_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_);
v___y_1131_ = _res.v0;
v___y_1132_ = _res.v1;
}
if (v___y_1132_ == 0)
{
uint8_t v_tag_1133_; 
v_tag_1133_ = 0;
struct lean_results_1 _res = {v___y_1131_, v_tag_1133_};
return _res;
}
else
{
uint8_t v_tag_1134_; 
v_tag_1134_ = 1;
struct lean_results_1 _res = {v___y_1131_, v_tag_1134_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg___boxed(lean_object* v_k_1135_, lean_object* v_allowLevelAssignments_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1142_; lean_object* v_res_1143_; 
v_allowLevelAssignments_boxed_1142_ = lean_unbox(v_allowLevelAssignments_1136_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(v_k_1135_, v_allowLevelAssignments_boxed_1142_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_);
v_res_1143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1143_, 0, _res.v0);
}
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
return v_res_1143_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3(lean_object* v_00_u03b1_1144_, lean_object* v_k_1145_, uint8_t v_allowLevelAssignments_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(v_k_1145_, v_allowLevelAssignments_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___boxed(lean_object* v_00_u03b1_1154_, lean_object* v_k_1155_, lean_object* v_allowLevelAssignments_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1162_; lean_object* v_res_1163_; 
v_allowLevelAssignments_boxed_1162_ = lean_unbox(v_allowLevelAssignments_1156_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3(v_00_u03b1_1154_, v_k_1155_, v_allowLevelAssignments_boxed_1162_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_);
v_res_1163_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1163_, 0, _res.v0);
}
lean_dec(v___y_1160_);
lean_dec_ref(v___y_1159_);
lean_dec(v___y_1158_);
lean_dec_ref(v___y_1157_);
return v_res_1163_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1(lean_object* v_as_1166_, size_t v_sz_1167_, size_t v_i_1168_, lean_object* v_b_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
lean_object* v_a_1176_; uint8_t v___x_1181_; 
v___x_1181_ = lean_usize_dec_lt(v_i_1168_, v_sz_1167_);
if (v___x_1181_ == 0)
{
uint8_t v_tag_1182_; 
v_tag_1182_ = 0;
struct lean_results_1 _res = {v_b_1169_, v_tag_1182_};
return _res;
}
else
{
lean_object* v_snd_1183_; lean_object* v___x_1185_; uint8_t v_isShared_1186_; uint8_t v_isSharedCheck_1279_; 
v_snd_1183_ = lean_ctor_get(v_b_1169_, 1);
v_isSharedCheck_1279_ = !lean_is_exclusive(v_b_1169_);
if (v_isSharedCheck_1279_ == 0)
{
lean_object* v_unused_1280_; 
v_unused_1280_ = lean_ctor_get(v_b_1169_, 0);
lean_dec(v_unused_1280_);
v___x_1185_ = v_b_1169_;
v_isShared_1186_ = v_isSharedCheck_1279_;
goto v_resetjp_1184_;
}
else
{
lean_inc(v_snd_1183_);
lean_dec(v_b_1169_);
v___x_1185_ = lean_box(0);
v_isShared_1186_ = v_isSharedCheck_1279_;
goto v_resetjp_1184_;
}
v_resetjp_1184_:
{
lean_object* v_array_1187_; lean_object* v_start_1188_; lean_object* v_stop_1189_; lean_object* v___x_1190_; uint8_t v___x_1191_; 
v_array_1187_ = lean_ctor_get(v_snd_1183_, 0);
v_start_1188_ = lean_ctor_get(v_snd_1183_, 1);
v_stop_1189_ = lean_ctor_get(v_snd_1183_, 2);
v___x_1190_ = lean_box(0);
v___x_1191_ = lean_nat_dec_lt(v_start_1188_, v_stop_1189_);
if (v___x_1191_ == 0)
{
lean_object* v___x_1193_; 
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 0, v___x_1190_);
v___x_1193_ = v___x_1185_;
goto v_reusejp_1192_;
}
else
{
lean_object* v_reuseFailAlloc_1195_; 
v_reuseFailAlloc_1195_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1195_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1195_, 1, v_snd_1183_);
v___x_1193_ = v_reuseFailAlloc_1195_;
goto v_reusejp_1192_;
}
v_reusejp_1192_:
{
uint8_t v_tag_1194_; 
v_tag_1194_ = 0;
struct lean_results_1 _res = {v___x_1193_, v_tag_1194_};
return _res;
}
}
else
{
lean_object* v___x_1197_; uint8_t v_isShared_1198_; uint8_t v_isSharedCheck_1275_; 
lean_inc(v_stop_1189_);
lean_inc(v_start_1188_);
lean_inc_ref(v_array_1187_);
v_isSharedCheck_1275_ = !lean_is_exclusive(v_snd_1183_);
if (v_isSharedCheck_1275_ == 0)
{
lean_object* v_unused_1276_; lean_object* v_unused_1277_; lean_object* v_unused_1278_; 
v_unused_1276_ = lean_ctor_get(v_snd_1183_, 2);
lean_dec(v_unused_1276_);
v_unused_1277_ = lean_ctor_get(v_snd_1183_, 1);
lean_dec(v_unused_1277_);
v_unused_1278_ = lean_ctor_get(v_snd_1183_, 0);
lean_dec(v_unused_1278_);
v___x_1197_ = v_snd_1183_;
v_isShared_1198_ = v_isSharedCheck_1275_;
goto v_resetjp_1196_;
}
else
{
lean_dec(v_snd_1183_);
v___x_1197_ = lean_box(0);
v_isShared_1198_ = v_isSharedCheck_1275_;
goto v_resetjp_1196_;
}
v_resetjp_1196_:
{
lean_object* v___x_1199_; lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1203_; 
v___x_1199_ = lean_array_fget(v_array_1187_, v_start_1188_);
v___x_1200_ = lean_unsigned_to_nat(1u);
v___x_1201_ = lean_nat_add(v_start_1188_, v___x_1200_);
lean_dec(v_start_1188_);
if (v_isShared_1198_ == 0)
{
lean_ctor_set(v___x_1197_, 1, v___x_1201_);
v___x_1203_ = v___x_1197_;
goto v_reusejp_1202_;
}
else
{
lean_object* v_reuseFailAlloc_1274_; 
v_reuseFailAlloc_1274_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1274_, 0, v_array_1187_);
lean_ctor_set(v_reuseFailAlloc_1274_, 1, v___x_1201_);
lean_ctor_set(v_reuseFailAlloc_1274_, 2, v_stop_1189_);
v___x_1203_ = v_reuseFailAlloc_1274_;
goto v_reusejp_1202_;
}
v_reusejp_1202_:
{
uint8_t v___x_1204_; 
v___x_1204_ = lean_unbox(v___x_1199_);
lean_dec(v___x_1199_);
if (v___x_1204_ == 0)
{
lean_object* v___x_1206_; 
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 1, v___x_1203_);
lean_ctor_set(v___x_1185_, 0, v___x_1190_);
v___x_1206_ = v___x_1185_;
goto v_reusejp_1205_;
}
else
{
lean_object* v_reuseFailAlloc_1207_; 
v_reuseFailAlloc_1207_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1207_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1207_, 1, v___x_1203_);
v___x_1206_ = v_reuseFailAlloc_1207_;
goto v_reusejp_1205_;
}
v_reusejp_1205_:
{
v_a_1176_ = v___x_1206_;
goto v___jp_1175_;
}
}
else
{
lean_object* v_a_1208_; lean_object* v___y_1210_; lean_object* v___y_1211_; lean_object* v___y_1212_; lean_object* v___y_1213_; lean_object* v___x_1247_; 
v_a_1208_ = lean_array_uget_borrowed(v_as_1166_, v_i_1168_);
lean_inc(v_a_1208_);
v___x_1247_ = lean_infer_type(v_a_1208_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
if (lean_ptr_tag(v___x_1247_) == 0)
{
lean_object* v_a_1248_; lean_object* v___y_1249_; uint8_t v___y_1250_; 
v_a_1248_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_a_1248_);
lean_dec_ref_known(v___x_1247_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v_a_1248_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
v___y_1249_ = _res.v0;
v___y_1250_ = _res.v1;
}
if (v___y_1250_ == 0)
{
if (lean_obj_tag(v___y_1249_) == 1)
{
lean_object* v_val_1251_; lean_object* v_snd_1252_; lean_object* v_fst_1253_; lean_object* v___x_1255_; uint8_t v_isShared_1256_; uint8_t v_isSharedCheck_1269_; 
v_val_1251_ = lean_ctor_get(v___y_1249_, 0);
lean_inc(v_val_1251_);
lean_dec_ref_known(v___y_1249_, 1);
v_snd_1252_ = lean_ctor_get(v_val_1251_, 1);
lean_inc(v_snd_1252_);
lean_dec(v_val_1251_);
v_fst_1253_ = lean_ctor_get(v_snd_1252_, 0);
v_isSharedCheck_1269_ = !lean_is_exclusive(v_snd_1252_);
if (v_isSharedCheck_1269_ == 0)
{
lean_object* v_unused_1270_; 
v_unused_1270_ = lean_ctor_get(v_snd_1252_, 1);
lean_dec(v_unused_1270_);
v___x_1255_ = v_snd_1252_;
v_isShared_1256_ = v_isSharedCheck_1269_;
goto v_resetjp_1254_;
}
else
{
lean_inc(v_fst_1253_);
lean_dec(v_snd_1252_);
v___x_1255_ = lean_box(0);
v_isShared_1256_ = v_isSharedCheck_1269_;
goto v_resetjp_1254_;
}
v_resetjp_1254_:
{
lean_object* v___y_1257_; uint8_t v___y_1258_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_fst_1253_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
v___y_1257_ = _res.v0;
v___y_1258_ = _res.v1;
}
if (v___y_1258_ == 0)
{
lean_object* v___y_1259_; uint8_t v___y_1260_; 
lean_inc(v_a_1208_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_1208_, v___y_1257_, v___y_1170_, v___y_1171_, v___y_1172_, v___y_1173_);
v___y_1259_ = _res.v0;
v___y_1260_ = _res.v1;
}
if (v___y_1260_ == 0)
{
uint8_t v___x_1261_; 
v___x_1261_ = lean_unbox(v___y_1259_);
lean_dec(v___y_1259_);
if (v___x_1261_ == 0)
{
lean_object* v___x_1262_; lean_object* v___x_1264_; 
lean_del_object(v___x_1185_);
v___x_1262_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0));
if (v_isShared_1256_ == 0)
{
lean_ctor_set(v___x_1255_, 1, v___x_1203_);
lean_ctor_set(v___x_1255_, 0, v___x_1262_);
v___x_1264_ = v___x_1255_;
goto v_reusejp_1263_;
}
else
{
lean_object* v_reuseFailAlloc_1266_; 
v_reuseFailAlloc_1266_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1266_, 0, v___x_1262_);
lean_ctor_set(v_reuseFailAlloc_1266_, 1, v___x_1203_);
v___x_1264_ = v_reuseFailAlloc_1266_;
goto v_reusejp_1263_;
}
v_reusejp_1263_:
{
uint8_t v_tag_1265_; 
v_tag_1265_ = 0;
struct lean_results_1 _res = {v___x_1264_, v_tag_1265_};
return _res;
}
}
else
{
lean_del_object(v___x_1255_);
v___y_1210_ = v___y_1170_;
v___y_1211_ = v___y_1171_;
v___y_1212_ = v___y_1172_;
v___y_1213_ = v___y_1173_;
goto v___jp_1209_;
}
}
else
{
uint8_t v_tag_1267_; 
lean_del_object(v___x_1255_);
lean_dec_ref(v___x_1203_);
lean_del_object(v___x_1185_);
v_tag_1267_ = 1;
struct lean_results_1 _res = {v___y_1259_, v_tag_1267_};
return _res;
}
}
else
{
uint8_t v_tag_1268_; 
lean_del_object(v___x_1255_);
lean_dec_ref(v___x_1203_);
lean_del_object(v___x_1185_);
v_tag_1268_ = 1;
struct lean_results_1 _res = {v___y_1257_, v_tag_1268_};
return _res;
}
}
}
else
{
lean_dec(v___y_1249_);
v___y_1210_ = v___y_1170_;
v___y_1211_ = v___y_1171_;
v___y_1212_ = v___y_1172_;
v___y_1213_ = v___y_1173_;
goto v___jp_1209_;
}
}
else
{
uint8_t v_tag_1271_; 
lean_dec_ref(v___x_1203_);
lean_del_object(v___x_1185_);
v_tag_1271_ = 1;
struct lean_results_1 _res = {v___y_1249_, v_tag_1271_};
return _res;
}
}
else
{
lean_object* v_a_1272_; uint8_t v_tag_1273_; 
lean_dec_ref(v___x_1203_);
lean_del_object(v___x_1185_);
v_a_1272_ = lean_ctor_get(v___x_1247_, 0);
lean_inc(v_a_1272_);
lean_dec_ref_known(v___x_1247_, 1);
v_tag_1273_ = 1;
struct lean_results_1 _res = {v_a_1272_, v_tag_1273_};
return _res;
}
v___jp_1209_:
{
lean_object* v___x_1214_; 
lean_inc(v_a_1208_);
v___x_1214_ = lean_infer_type(v_a_1208_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
if (lean_ptr_tag(v___x_1214_) == 0)
{
lean_object* v_a_1215_; lean_object* v___y_1216_; uint8_t v___y_1217_; 
v_a_1215_ = lean_ctor_get(v___x_1214_, 0);
lean_inc(v_a_1215_);
lean_dec_ref_known(v___x_1214_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v_a_1215_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1216_ = _res.v0;
v___y_1217_ = _res.v1;
}
if (v___y_1217_ == 0)
{
if (lean_obj_tag(v___y_1216_) == 1)
{
lean_object* v_val_1218_; lean_object* v_snd_1219_; lean_object* v_fst_1220_; lean_object* v___x_1222_; uint8_t v_isShared_1223_; uint8_t v_isSharedCheck_1239_; 
lean_del_object(v___x_1185_);
v_val_1218_ = lean_ctor_get(v___y_1216_, 0);
lean_inc(v_val_1218_);
lean_dec_ref_known(v___y_1216_, 1);
v_snd_1219_ = lean_ctor_get(v_val_1218_, 1);
lean_inc(v_snd_1219_);
lean_dec(v_val_1218_);
v_fst_1220_ = lean_ctor_get(v_snd_1219_, 0);
v_isSharedCheck_1239_ = !lean_is_exclusive(v_snd_1219_);
if (v_isSharedCheck_1239_ == 0)
{
lean_object* v_unused_1240_; 
v_unused_1240_ = lean_ctor_get(v_snd_1219_, 1);
lean_dec(v_unused_1240_);
v___x_1222_ = v_snd_1219_;
v_isShared_1223_ = v_isSharedCheck_1239_;
goto v_resetjp_1221_;
}
else
{
lean_inc(v_fst_1220_);
lean_dec(v_snd_1219_);
v___x_1222_ = lean_box(0);
v_isShared_1223_ = v_isSharedCheck_1239_;
goto v_resetjp_1221_;
}
v_resetjp_1221_:
{
lean_object* v___y_1224_; uint8_t v___y_1225_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqRefl(v_fst_1220_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1224_ = _res.v0;
v___y_1225_ = _res.v1;
}
if (v___y_1225_ == 0)
{
lean_object* v___y_1226_; uint8_t v___y_1227_; 
lean_inc(v_a_1208_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_1208_, v___y_1224_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_);
v___y_1226_ = _res.v0;
v___y_1227_ = _res.v1;
}
if (v___y_1227_ == 0)
{
uint8_t v___x_1228_; 
v___x_1228_ = lean_unbox(v___y_1226_);
lean_dec(v___y_1226_);
if (v___x_1228_ == 0)
{
lean_object* v___x_1229_; lean_object* v___x_1231_; 
v___x_1229_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0));
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 1, v___x_1203_);
lean_ctor_set(v___x_1222_, 0, v___x_1229_);
v___x_1231_ = v___x_1222_;
goto v_reusejp_1230_;
}
else
{
lean_object* v_reuseFailAlloc_1233_; 
v_reuseFailAlloc_1233_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1233_, 0, v___x_1229_);
lean_ctor_set(v_reuseFailAlloc_1233_, 1, v___x_1203_);
v___x_1231_ = v_reuseFailAlloc_1233_;
goto v_reusejp_1230_;
}
v_reusejp_1230_:
{
uint8_t v_tag_1232_; 
v_tag_1232_ = 0;
struct lean_results_1 _res = {v___x_1231_, v_tag_1232_};
return _res;
}
}
else
{
lean_object* v___x_1235_; 
if (v_isShared_1223_ == 0)
{
lean_ctor_set(v___x_1222_, 1, v___x_1203_);
lean_ctor_set(v___x_1222_, 0, v___x_1190_);
v___x_1235_ = v___x_1222_;
goto v_reusejp_1234_;
}
else
{
lean_object* v_reuseFailAlloc_1236_; 
v_reuseFailAlloc_1236_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1236_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1236_, 1, v___x_1203_);
v___x_1235_ = v_reuseFailAlloc_1236_;
goto v_reusejp_1234_;
}
v_reusejp_1234_:
{
v_a_1176_ = v___x_1235_;
goto v___jp_1175_;
}
}
}
else
{
uint8_t v_tag_1237_; 
lean_del_object(v___x_1222_);
lean_dec_ref(v___x_1203_);
v_tag_1237_ = 1;
struct lean_results_1 _res = {v___y_1226_, v_tag_1237_};
return _res;
}
}
else
{
uint8_t v_tag_1238_; 
lean_del_object(v___x_1222_);
lean_dec_ref(v___x_1203_);
v_tag_1238_ = 1;
struct lean_results_1 _res = {v___y_1224_, v_tag_1238_};
return _res;
}
}
}
else
{
lean_object* v___x_1242_; 
lean_dec(v___y_1216_);
if (v_isShared_1186_ == 0)
{
lean_ctor_set(v___x_1185_, 1, v___x_1203_);
lean_ctor_set(v___x_1185_, 0, v___x_1190_);
v___x_1242_ = v___x_1185_;
goto v_reusejp_1241_;
}
else
{
lean_object* v_reuseFailAlloc_1243_; 
v_reuseFailAlloc_1243_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1243_, 0, v___x_1190_);
lean_ctor_set(v_reuseFailAlloc_1243_, 1, v___x_1203_);
v___x_1242_ = v_reuseFailAlloc_1243_;
goto v_reusejp_1241_;
}
v_reusejp_1241_:
{
v_a_1176_ = v___x_1242_;
goto v___jp_1175_;
}
}
}
else
{
uint8_t v_tag_1244_; 
lean_dec_ref(v___x_1203_);
lean_del_object(v___x_1185_);
v_tag_1244_ = 1;
struct lean_results_1 _res = {v___y_1216_, v_tag_1244_};
return _res;
}
}
else
{
lean_object* v_a_1245_; uint8_t v_tag_1246_; 
lean_dec_ref(v___x_1203_);
lean_del_object(v___x_1185_);
v_a_1245_ = lean_ctor_get(v___x_1214_, 0);
lean_inc(v_a_1245_);
lean_dec_ref_known(v___x_1214_, 1);
v_tag_1246_ = 1;
struct lean_results_1 _res = {v_a_1245_, v_tag_1246_};
return _res;
}
}
}
}
}
}
}
}
v___jp_1175_:
{
size_t v___x_1177_; size_t v___x_1178_; 
v___x_1177_ = ((size_t)1ULL);
v___x_1178_ = lean_usize_add(v_i_1168_, v___x_1177_);
v_i_1168_ = v___x_1178_;
v_b_1169_ = v_a_1176_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___boxed(lean_object* v_as_1281_, lean_object* v_sz_1282_, lean_object* v_i_1283_, lean_object* v_b_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_, lean_object* v___y_1287_, lean_object* v___y_1288_, lean_object* v___y_1289_){
_start:
{
size_t v_sz_boxed_1290_; size_t v_i_boxed_1291_; lean_object* v_res_1292_; 
v_sz_boxed_1290_ = lean_unbox_usize(v_sz_1282_);
lean_dec(v_sz_1282_);
v_i_boxed_1291_ = lean_unbox_usize(v_i_1283_);
lean_dec(v_i_1283_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1(v_as_1281_, v_sz_boxed_1290_, v_i_boxed_1291_, v_b_1284_, v___y_1285_, v___y_1286_, v___y_1287_, v___y_1288_);
v_res_1292_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1292_, 0, _res.v0);
}
lean_dec(v___y_1288_);
lean_dec_ref(v___y_1287_);
lean_dec(v___y_1286_);
lean_dec_ref(v___y_1285_);
lean_dec_ref(v_as_1281_);
return v_res_1292_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0(lean_object* v_type_1293_, uint8_t v___x_1294_, lean_object* v_h_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_){
_start:
{
lean_object* v___y_1301_; uint8_t v___y_1302_; 
lean_inc_ref(v_type_1293_);
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_type_1293_, v___x_1294_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_);
v___y_1301_ = _res.v0;
v___y_1302_ = _res.v1;
}
if (v___y_1302_ == 0)
{
lean_object* v_fst_1303_; lean_object* v___x_1305_; uint8_t v_isShared_1306_; uint8_t v_isSharedCheck_1333_; 
v_fst_1303_ = lean_ctor_get(v___y_1301_, 0);
v_isSharedCheck_1333_ = !lean_is_exclusive(v___y_1301_);
if (v_isSharedCheck_1333_ == 0)
{
lean_object* v_unused_1334_; 
v_unused_1334_ = lean_ctor_get(v___y_1301_, 1);
lean_dec(v_unused_1334_);
v___x_1305_ = v___y_1301_;
v_isShared_1306_ = v_isSharedCheck_1333_;
goto v_resetjp_1304_;
}
else
{
lean_inc(v_fst_1303_);
lean_dec(v___y_1301_);
v___x_1305_ = lean_box(0);
v_isShared_1306_ = v_isSharedCheck_1333_;
goto v_resetjp_1304_;
}
v_resetjp_1304_:
{
lean_object* v___x_1307_; lean_object* v___x_1308_; lean_object* v___x_1309_; lean_object* v___x_1310_; lean_object* v___x_1311_; lean_object* v___x_1313_; 
v___x_1307_ = l_Lean_Meta_mkGenDiseqMask(v_type_1293_);
lean_dec_ref(v_type_1293_);
v___x_1308_ = lean_unsigned_to_nat(0u);
v___x_1309_ = lean_array_get_size(v___x_1307_);
v___x_1310_ = l_Array_toSubarray___redArg(v___x_1307_, v___x_1308_, v___x_1309_);
v___x_1311_ = lean_box(0);
if (v_isShared_1306_ == 0)
{
lean_ctor_set(v___x_1305_, 1, v___x_1310_);
lean_ctor_set(v___x_1305_, 0, v___x_1311_);
v___x_1313_ = v___x_1305_;
goto v_reusejp_1312_;
}
else
{
lean_object* v_reuseFailAlloc_1332_; 
v_reuseFailAlloc_1332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1332_, 0, v___x_1311_);
lean_ctor_set(v_reuseFailAlloc_1332_, 1, v___x_1310_);
v___x_1313_ = v_reuseFailAlloc_1332_;
goto v_reusejp_1312_;
}
v_reusejp_1312_:
{
size_t v_sz_1314_; size_t v___x_1315_; lean_object* v___y_1316_; uint8_t v___y_1317_; 
v_sz_1314_ = lean_array_size(v_fst_1303_);
v___x_1315_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1(v_fst_1303_, v_sz_1314_, v___x_1315_, v___x_1313_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_);
v___y_1316_ = _res.v0;
v___y_1317_ = _res.v1;
}
if (v___y_1317_ == 0)
{
lean_object* v_fst_1318_; 
v_fst_1318_ = lean_ctor_get(v___y_1316_, 0);
lean_inc(v_fst_1318_);
lean_dec(v___y_1316_);
if (!lean_is_scalar(v_fst_1318_))
{
lean_object* v_val_1329_; uint8_t v_tag_1330_; 
lean_dec(v_fst_1303_);
lean_dec_ref(v_h_1295_);
v_val_1329_ = lean_ctor_get(v_fst_1318_, 0);
lean_inc(v_val_1329_);
lean_dec_ref_known(v_fst_1318_, 1);
v_tag_1330_ = 0;
struct lean_results_1 _res = {v_val_1329_, v_tag_1330_};
return _res;
}
else
{
lean_object* v___x_1319_; lean_object* v___y_1320_; uint8_t v___y_1321_; lean_object* v___y_1322_; uint8_t v___y_1323_; 
v___x_1319_ = l_Lean_mkAppN(v_h_1295_, v_fst_1303_);
lean_dec(v_fst_1303_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_1319_, v___y_1297_);
v___y_1320_ = _res.v0;
v___y_1321_ = _res.v1;
}
lean_inc(v___y_1320_);
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableMVar(v___y_1320_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_);
v___y_1322_ = _res.v0;
v___y_1323_ = _res.v1;
}
if (v___y_1323_ == 0)
{
uint8_t v___x_1324_; 
v___x_1324_ = lean_unbox(v___y_1322_);
lean_dec(v___y_1322_);
if (v___x_1324_ == 0)
{
lean_object* v___x_1325_; uint8_t v_tag_1326_; 
v___x_1325_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1325_, 0, v___y_1320_);
v_tag_1326_ = 0;
struct lean_results_1 _res = {v___x_1325_, v_tag_1326_};
return _res;
}
else
{
uint8_t v_tag_1327_; 
lean_dec(v___y_1320_);
v_tag_1327_ = 0;
struct lean_results_1 _res = {v___x_1311_, v_tag_1327_};
return _res;
}
}
else
{
uint8_t v_tag_1328_; 
lean_dec(v___y_1320_);
v_tag_1328_ = 1;
struct lean_results_1 _res = {v___y_1322_, v_tag_1328_};
return _res;
}
}
}
else
{
uint8_t v_tag_1331_; 
lean_dec(v_fst_1303_);
lean_dec_ref(v_h_1295_);
v_tag_1331_ = 1;
struct lean_results_1 _res = {v___y_1316_, v_tag_1331_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1335_; 
lean_dec_ref(v_h_1295_);
lean_dec_ref(v_type_1293_);
v_tag_1335_ = 1;
struct lean_results_1 _res = {v___y_1301_, v_tag_1335_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0___boxed(lean_object* v_type_1336_, lean_object* v___x_1337_, lean_object* v_h_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_){
_start:
{
uint8_t v___x_4422__boxed_1344_; lean_object* v_res_1345_; 
v___x_4422__boxed_1344_ = lean_unbox(v___x_1337_);
{
struct lean_results_1 _res = l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0(v_type_1336_, v___x_4422__boxed_1344_, v_h_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_);
v_res_1345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1345_, 0, _res.v0);
}
lean_dec(v___y_1342_);
lean_dec_ref(v___y_1341_);
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
return v_res_1345_;
}
}
static lean_object* _init_l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; lean_object* v___x_1351_; lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; 
v___x_1349_ = ((lean_object*)(l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__2));
v___x_1350_ = lean_unsigned_to_nat(2u);
v___x_1351_ = lean_unsigned_to_nat(122u);
v___x_1352_ = ((lean_object*)(l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__1));
v___x_1353_ = ((lean_object*)(l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__0));
v___x_1354_ = l_mkPanicMessageWithDecl(v___x_1353_, v___x_1352_, v___x_1351_, v___x_1350_, v___x_1349_);
return v___x_1354_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_mkGenDiseqFalseProof_x3f(lean_object* v_h_1355_, lean_object* v_type_1356_, lean_object* v_a_1357_, lean_object* v_a_1358_, lean_object* v_a_1359_, lean_object* v_a_1360_){
_start:
{
uint8_t v___x_1362_; 
v___x_1362_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_type_1356_);
if (v___x_1362_ == 0)
{
lean_object* v___x_1363_; 
lean_dec_ref(v_type_1356_);
lean_dec_ref(v_h_1355_);
v___x_1363_ = lean_obj_once(&l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3, &l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3_once, _init_l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3);
return l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0(v___x_1363_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_);
}
else
{
uint8_t v___x_1366_; lean_object* v___x_1367_; lean_object* v___f_1368_; uint8_t v___x_1369_; 
v___x_1366_ = 0;
v___x_1367_ = lean_box(v___x_1366_);
v___f_1368_ = lean_alloc_closure((void*)(l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1368_, 0, v_type_1356_);
lean_closure_set(v___f_1368_, 1, v___x_1367_);
lean_closure_set(v___f_1368_, 2, v_h_1355_);
v___x_1369_ = 0;
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(v___f_1368_, v___x_1369_, v_a_1357_, v_a_1358_, v_a_1359_, v_a_1360_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___boxed(lean_object* v_h_1372_, lean_object* v_type_1373_, lean_object* v_a_1374_, lean_object* v_a_1375_, lean_object* v_a_1376_, lean_object* v_a_1377_, lean_object* v_a_1378_){
_start:
{
lean_object* v_res_1379_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkGenDiseqFalseProof_x3f(v_h_1372_, v_type_1373_, v_a_1374_, v_a_1375_, v_a_1376_, v_a_1377_);
v_res_1379_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1379_, 0, _res.v0);
}
lean_dec(v_a_1377_);
lean_dec_ref(v_a_1376_);
lean_dec(v_a_1375_);
lean_dec_ref(v_a_1374_);
return v_res_1379_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_processGenDiseq(lean_object* v_mvarId_1380_, lean_object* v_localDecl_1381_, lean_object* v_a_1382_, lean_object* v_a_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_){
_start:
{
lean_object* v___x_1387_; lean_object* v___x_1388_; lean_object* v___y_1389_; uint8_t v___y_1390_; 
lean_inc_ref(v_localDecl_1381_);
v___x_1387_ = l_Lean_LocalDecl_toExpr(v_localDecl_1381_);
v___x_1388_ = l_Lean_LocalDecl_type(v_localDecl_1381_);
lean_dec_ref(v_localDecl_1381_);
{
struct lean_results_1 _res = l_Lean_Meta_mkGenDiseqFalseProof_x3f(v___x_1387_, v___x_1388_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_);
v___y_1389_ = _res.v0;
v___y_1390_ = _res.v1;
}
if (v___y_1390_ == 0)
{
if (lean_obj_tag(v___y_1389_) == 1)
{
lean_object* v_val_1391_; lean_object* v___y_1392_; uint8_t v___y_1393_; 
v_val_1391_ = lean_ctor_get(v___y_1389_, 0);
lean_inc(v_val_1391_);
lean_dec_ref_known(v___y_1389_, 1);
lean_inc(v_mvarId_1380_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1380_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_);
v___y_1392_ = _res.v0;
v___y_1393_ = _res.v1;
}
if (v___y_1393_ == 0)
{
lean_object* v___y_1394_; uint8_t v___y_1395_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v___y_1392_, v_val_1391_, v_a_1382_, v_a_1383_, v_a_1384_, v_a_1385_);
v___y_1394_ = _res.v0;
v___y_1395_ = _res.v1;
}
if (v___y_1395_ == 0)
{
lean_object* v___y_1396_; uint8_t v___y_1397_; uint8_t v___x_1398_; uint8_t v_tag_1399_; lean_object* v___x_1400_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1380_, v___y_1394_, v_a_1383_);
v___y_1396_ = _res.v0;
v___y_1397_ = _res.v1;
}
lean_dec(v___y_1396_);
v___x_1398_ = 1;
v_tag_1399_ = 0;
v___x_1400_ = lean_box(v___x_1398_);
struct lean_results_1 _res = {v___x_1400_, v_tag_1399_};
return _res;
}
else
{
uint8_t v_tag_1401_; 
lean_dec(v_mvarId_1380_);
v_tag_1401_ = 1;
struct lean_results_1 _res = {v___y_1394_, v_tag_1401_};
return _res;
}
}
else
{
uint8_t v_tag_1402_; 
lean_dec(v_val_1391_);
lean_dec(v_mvarId_1380_);
v_tag_1402_ = 1;
struct lean_results_1 _res = {v___y_1392_, v_tag_1402_};
return _res;
}
}
else
{
uint8_t v___x_1403_; uint8_t v_tag_1404_; lean_object* v___x_1405_; 
lean_dec(v___y_1389_);
lean_dec(v_mvarId_1380_);
v___x_1403_ = 0;
v_tag_1404_ = 0;
v___x_1405_ = lean_box(v___x_1403_);
struct lean_results_1 _res = {v___x_1405_, v_tag_1404_};
return _res;
}
}
else
{
uint8_t v_tag_1406_; 
lean_dec(v_mvarId_1380_);
v_tag_1406_ = 1;
struct lean_results_1 _res = {v___y_1389_, v_tag_1406_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_processGenDiseq___boxed(lean_object* v_mvarId_1407_, lean_object* v_localDecl_1408_, lean_object* v_a_1409_, lean_object* v_a_1410_, lean_object* v_a_1411_, lean_object* v_a_1412_, lean_object* v_a_1413_){
_start:
{
lean_object* v_res_1414_; 
{
struct lean_results_1 _res = l_Lean_Meta_processGenDiseq(v_mvarId_1407_, v_localDecl_1408_, v_a_1409_, v_a_1410_, v_a_1411_, v_a_1412_);
v_res_1414_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1414_, 0, _res.v0);
}
lean_dec(v_a_1412_);
lean_dec_ref(v_a_1411_);
lean_dec(v_a_1410_);
lean_dec_ref(v_a_1409_);
return v_res_1414_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0(lean_object* v_x_1415_, lean_object* v_x_1416_){
_start:
{
if (!lean_is_scalar(v_x_1415_))
{
if (!lean_is_scalar(v_x_1416_))
{
lean_object* v_val_1420_; uint8_t v___x_1421_; 
v_val_1420_ = lean_ctor_get(v_x_1416_, 0);
v___x_1421_ = lean_unbox(v_val_1420_);
if (v___x_1421_ == 0)
{
lean_object* v_val_1422_; uint8_t v___x_1423_; 
v_val_1422_ = lean_ctor_get(v_x_1415_, 0);
v___x_1423_ = lean_unbox(v_val_1422_);
if (v___x_1423_ == 0)
{
uint8_t v___x_1424_; 
v___x_1424_ = 1;
return v___x_1424_;
}
else
{
uint8_t v___x_1425_; 
v___x_1425_ = lean_unbox(v_val_1420_);
return v___x_1425_;
}
}
else
{
lean_object* v_val_1426_; uint8_t v___x_1427_; 
v_val_1426_ = lean_ctor_get(v_x_1415_, 0);
v___x_1427_ = lean_unbox(v_val_1426_);
return v___x_1427_;
}
}
else
{
uint8_t v___x_1419_; 
v___x_1419_ = 0;
return v___x_1419_;
}
}
else
{
if (!lean_is_scalar(v_x_1416_))
{
uint8_t v___x_1418_; 
v___x_1418_ = 0;
return v___x_1418_;
}
else
{
uint8_t v___x_1417_; 
v___x_1417_ = 1;
return v___x_1417_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0___boxed(lean_object* v_x_1428_, lean_object* v_x_1429_){
_start:
{
uint8_t v_res_1430_; lean_object* v_r_1431_; 
v_res_1430_ = l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0(v_x_1428_, v_x_1429_);
lean_dec(v_x_1429_);
lean_dec(v_x_1428_);
v_r_1431_ = lean_box(v_res_1430_);
return v_r_1431_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_closeIfDistinctFloatLits___lam__0(lean_object* v_lhs_1435_, lean_object* v_rhs_1436_, lean_object* v_mvarId_1437_, lean_object* v_h_1438_, lean_object* v___y_1439_, lean_object* v___y_1440_, lean_object* v___y_1441_, lean_object* v___y_1442_){
_start:
{
lean_object* v___y_1444_; uint8_t v___y_1445_; 
lean_inc_ref(v_rhs_1436_);
lean_inc_ref(v_lhs_1435_);
{
struct lean_results_1 _res = l_Lean_Meta_floatLitValuesEq_x3f(v_lhs_1435_, v_rhs_1436_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_);
v___y_1444_ = _res.v0;
v___y_1445_ = _res.v1;
}
if (v___y_1445_ == 0)
{
uint8_t v___x_1446_; lean_object* v___x_1447_; uint8_t v___x_1448_; 
v___x_1446_ = 0;
v___x_1447_ = ((lean_object*)(l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___closed__0));
v___x_1448_ = l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0(v___y_1444_, v___x_1447_);
lean_dec(v___y_1444_);
if (v___x_1448_ == 0)
{
uint8_t v_tag_1449_; lean_object* v___x_1450_; 
lean_dec_ref(v_h_1438_);
lean_dec(v_mvarId_1437_);
lean_dec_ref(v_rhs_1436_);
lean_dec_ref(v_lhs_1435_);
v_tag_1449_ = 0;
v___x_1450_ = lean_box(v___x_1446_);
struct lean_results_1 _res = {v___x_1450_, v_tag_1449_};
return _res;
}
else
{
lean_object* v___y_1451_; uint8_t v___y_1452_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v_lhs_1435_, v_rhs_1436_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_);
v___y_1451_ = _res.v0;
v___y_1452_ = _res.v1;
}
if (v___y_1452_ == 0)
{
lean_object* v___x_1453_; lean_object* v___y_1454_; uint8_t v___y_1455_; 
v___x_1453_ = l_Lean_mkNot(v___y_1451_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v___x_1453_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
lean_object* v___y_1456_; uint8_t v___y_1457_; 
lean_inc(v_mvarId_1437_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1437_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_);
v___y_1456_ = _res.v0;
v___y_1457_ = _res.v1;
}
if (v___y_1457_ == 0)
{
lean_object* v___y_1458_; uint8_t v___y_1459_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_1456_, v_h_1438_, v___y_1454_, v___y_1439_, v___y_1440_, v___y_1441_, v___y_1442_);
v___y_1458_ = _res.v0;
v___y_1459_ = _res.v1;
}
if (v___y_1459_ == 0)
{
lean_object* v___y_1460_; uint8_t v___y_1461_; uint8_t v_tag_1462_; lean_object* v___x_1463_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1437_, v___y_1458_, v___y_1440_);
v___y_1460_ = _res.v0;
v___y_1461_ = _res.v1;
}
lean_dec(v___y_1460_);
v_tag_1462_ = 0;
v___x_1463_ = lean_box(v___x_1448_);
struct lean_results_1 _res = {v___x_1463_, v_tag_1462_};
return _res;
}
else
{
uint8_t v_tag_1464_; 
lean_dec(v_mvarId_1437_);
v_tag_1464_ = 1;
struct lean_results_1 _res = {v___y_1458_, v_tag_1464_};
return _res;
}
}
else
{
uint8_t v_tag_1465_; 
lean_dec(v___y_1454_);
lean_dec_ref(v_h_1438_);
lean_dec(v_mvarId_1437_);
v_tag_1465_ = 1;
struct lean_results_1 _res = {v___y_1456_, v_tag_1465_};
return _res;
}
}
else
{
uint8_t v_tag_1466_; 
lean_dec_ref(v_h_1438_);
lean_dec(v_mvarId_1437_);
v_tag_1466_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1466_};
return _res;
}
}
else
{
uint8_t v_tag_1467_; 
lean_dec_ref(v_h_1438_);
lean_dec(v_mvarId_1437_);
v_tag_1467_ = 1;
struct lean_results_1 _res = {v___y_1451_, v_tag_1467_};
return _res;
}
}
}
else
{
uint8_t v_tag_1468_; 
lean_dec_ref(v_h_1438_);
lean_dec(v_mvarId_1437_);
lean_dec_ref(v_rhs_1436_);
lean_dec_ref(v_lhs_1435_);
v_tag_1468_ = 1;
struct lean_results_1 _res = {v___y_1444_, v_tag_1468_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___boxed(lean_object* v_lhs_1469_, lean_object* v_rhs_1470_, lean_object* v_mvarId_1471_, lean_object* v_h_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_, lean_object* v___y_1475_, lean_object* v___y_1476_, lean_object* v___y_1477_){
_start:
{
lean_object* v_res_1478_; 
{
struct lean_results_1 _res = l_Lean_MVarId_closeIfDistinctFloatLits___lam__0(v_lhs_1469_, v_rhs_1470_, v_mvarId_1471_, v_h_1472_, v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_);
v_res_1478_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1478_, 0, _res.v0);
}
lean_dec(v___y_1476_);
lean_dec_ref(v___y_1475_);
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1473_);
return v_res_1478_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_closeIfDistinctFloatLits(lean_object* v_mvarId_1479_, lean_object* v_h_1480_, lean_object* v_lhs_1481_, lean_object* v_rhs_1482_, lean_object* v_a_1483_, lean_object* v_a_1484_, lean_object* v_a_1485_, lean_object* v_a_1486_){
_start:
{
lean_object* v___f_1488_; 
lean_inc(v_mvarId_1479_);
v___f_1488_ = lean_alloc_closure((void*)(l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1488_, 0, v_lhs_1481_);
lean_closure_set(v___f_1488_, 1, v_rhs_1482_);
lean_closure_set(v___f_1488_, 2, v_mvarId_1479_);
lean_closure_set(v___f_1488_, 3, v_h_1480_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_1479_, v___f_1488_, v_a_1483_, v_a_1484_, v_a_1485_, v_a_1486_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___boxed(lean_object* v_mvarId_1491_, lean_object* v_h_1492_, lean_object* v_lhs_1493_, lean_object* v_rhs_1494_, lean_object* v_a_1495_, lean_object* v_a_1496_, lean_object* v_a_1497_, lean_object* v_a_1498_, lean_object* v_a_1499_){
_start:
{
lean_object* v_res_1500_; 
{
struct lean_results_1 _res = l_Lean_MVarId_closeIfDistinctFloatLits(v_mvarId_1491_, v_h_1492_, v_lhs_1493_, v_rhs_1494_, v_a_1495_, v_a_1496_, v_a_1497_, v_a_1498_);
v_res_1500_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1500_, 0, _res.v0);
}
lean_dec(v_a_1498_);
lean_dec_ref(v_a_1497_);
lean_dec(v_a_1496_);
lean_dec_ref(v_a_1495_);
return v_res_1500_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(lean_object* v_msg_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_){
_start:
{
lean_object* v_ref_1507_; lean_object* v___y_1508_; uint8_t v___y_1509_; lean_object* v___x_1510_; uint8_t v_tag_1511_; 
v_ref_1507_ = lean_ctor_get(v___y_1504_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(v_msg_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_);
v___y_1508_ = _res.v0;
v___y_1509_ = _res.v1;
}
lean_inc(v_ref_1507_);
v___x_1510_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1510_, 0, v_ref_1507_);
lean_ctor_set(v___x_1510_, 1, v___y_1508_);
v_tag_1511_ = 1;
struct lean_results_1 _res = {v___x_1510_, v_tag_1511_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg___boxed(lean_object* v_msg_1512_, lean_object* v___y_1513_, lean_object* v___y_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_){
_start:
{
lean_object* v_res_1518_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(v_msg_1512_, v___y_1513_, v___y_1514_, v___y_1515_, v___y_1516_);
v_res_1518_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1518_, 0, _res.v0);
}
lean_dec(v___y_1516_);
lean_dec_ref(v___y_1515_);
lean_dec(v___y_1514_);
lean_dec_ref(v___y_1513_);
return v_res_1518_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(lean_object* v_ref_1519_, lean_object* v_msg_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_, lean_object* v___y_1524_){
_start:
{
lean_object* v_toCold_1526_; lean_object* v_currRecDepth_1527_; lean_object* v_ref_1528_; uint16_t v_optionFlags_1529_; uint8_t v_suppressElabErrors_1530_; uint8_t v_checkDeprecated_1531_; uint8_t v_isRecordingDeps_1532_; lean_object* v_ref_1533_; lean_object* v___x_1534_; lean_object* v___y_1535_; uint8_t v___y_1536_; 
v_toCold_1526_ = lean_ctor_get(v___y_1523_, 0);
v_currRecDepth_1527_ = lean_ctor_get(v___y_1523_, 1);
v_ref_1528_ = lean_ctor_get(v___y_1523_, 2);
v_optionFlags_1529_ = lean_ctor_get_uint16(v___y_1523_, sizeof(void*)*3);
v_suppressElabErrors_1530_ = lean_ctor_get_uint8(v___y_1523_, sizeof(void*)*3 + 2);
v_checkDeprecated_1531_ = lean_ctor_get_uint8(v___y_1523_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1532_ = lean_ctor_get_uint8(v___y_1523_, sizeof(void*)*3 + 4);
v_ref_1533_ = l_Lean_replaceRef(v_ref_1519_, v_ref_1528_);
lean_inc(v_currRecDepth_1527_);
lean_inc_ref(v_toCold_1526_);
v___x_1534_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1534_, 0, v_toCold_1526_);
lean_ctor_set(v___x_1534_, 1, v_currRecDepth_1527_);
lean_ctor_set(v___x_1534_, 2, v_ref_1533_);
lean_ctor_set_uint16(v___x_1534_, sizeof(void*)*3, v_optionFlags_1529_);
lean_ctor_set_uint8(v___x_1534_, sizeof(void*)*3 + 2, v_suppressElabErrors_1530_);
lean_ctor_set_uint8(v___x_1534_, sizeof(void*)*3 + 3, v_checkDeprecated_1531_);
lean_ctor_set_uint8(v___x_1534_, sizeof(void*)*3 + 4, v_isRecordingDeps_1532_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(v_msg_1520_, v___y_1521_, v___y_1522_, v___x_1534_, v___y_1524_);
v___y_1535_ = _res.v0;
v___y_1536_ = _res.v1;
}
lean_dec_ref_known(v___x_1534_, 3);
struct lean_results_1 _res = {v___y_1535_, v___y_1536_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg___boxed(lean_object* v_ref_1537_, lean_object* v_msg_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_, lean_object* v___y_1541_, lean_object* v___y_1542_, lean_object* v___y_1543_){
_start:
{
lean_object* v_res_1544_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(v_ref_1537_, v_msg_1538_, v___y_1539_, v___y_1540_, v___y_1541_, v___y_1542_);
v_res_1544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1544_, 0, _res.v0);
}
lean_dec(v___y_1542_);
lean_dec_ref(v___y_1541_);
lean_dec(v___y_1540_);
lean_dec_ref(v___y_1539_);
lean_dec(v_ref_1537_);
return v_res_1544_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0(void){
_start:
{
lean_object* v___x_1545_; 
v___x_1545_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1545_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_1546_; lean_object* v___x_1547_; 
v___x_1546_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0);
v___x_1547_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1547_, 0, v___x_1546_);
return v___x_1547_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_1548_; lean_object* v___x_1549_; lean_object* v___x_1550_; 
v___x_1548_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1);
v___x_1549_ = lean_unsigned_to_nat(0u);
v___x_1550_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1550_, 0, v___x_1549_);
lean_ctor_set(v___x_1550_, 1, v___x_1549_);
lean_ctor_set(v___x_1550_, 2, v___x_1549_);
lean_ctor_set(v___x_1550_, 3, v___x_1549_);
lean_ctor_set(v___x_1550_, 4, v___x_1548_);
lean_ctor_set(v___x_1550_, 5, v___x_1548_);
lean_ctor_set(v___x_1550_, 6, v___x_1548_);
lean_ctor_set(v___x_1550_, 7, v___x_1548_);
lean_ctor_set(v___x_1550_, 8, v___x_1548_);
lean_ctor_set(v___x_1550_, 9, v___x_1548_);
lean_ctor_set(v___x_1550_, 10, v___x_1548_);
return v___x_1550_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3(void){
_start:
{
lean_object* v___x_1551_; lean_object* v___x_1552_; lean_object* v___x_1553_; 
v___x_1551_ = lean_unsigned_to_nat(32u);
v___x_1552_ = lean_mk_empty_array_with_capacity(v___x_1551_);
v___x_1553_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1553_, 0, v___x_1552_);
return v___x_1553_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4(void){
_start:
{
size_t v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v___x_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; 
v___x_1554_ = ((size_t)5ULL);
v___x_1555_ = lean_unsigned_to_nat(0u);
v___x_1556_ = lean_unsigned_to_nat(32u);
v___x_1557_ = lean_mk_empty_array_with_capacity(v___x_1556_);
v___x_1558_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3);
v___x_1559_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1559_, 0, v___x_1558_);
lean_ctor_set(v___x_1559_, 1, v___x_1557_);
lean_ctor_set(v___x_1559_, 2, v___x_1555_);
lean_ctor_set(v___x_1559_, 3, v___x_1555_);
lean_ctor_set_usize(v___x_1559_, 4, v___x_1554_);
return v___x_1559_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_1560_; lean_object* v___x_1561_; lean_object* v___x_1562_; lean_object* v___x_1563_; 
v___x_1560_ = lean_box(1);
v___x_1561_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4);
v___x_1562_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1);
v___x_1563_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1563_, 0, v___x_1562_);
lean_ctor_set(v___x_1563_, 1, v___x_1561_);
lean_ctor_set(v___x_1563_, 2, v___x_1560_);
return v___x_1563_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7(void){
_start:
{
lean_object* v___x_1565_; lean_object* v___x_1566_; 
v___x_1565_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__6));
v___x_1566_ = l_Lean_stringToMessageData(v___x_1565_);
return v___x_1566_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9(void){
_start:
{
lean_object* v___x_1568_; lean_object* v___x_1569_; 
v___x_1568_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__8));
v___x_1569_ = l_Lean_stringToMessageData(v___x_1568_);
return v___x_1569_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11(void){
_start:
{
lean_object* v___x_1571_; lean_object* v___x_1572_; 
v___x_1571_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__10));
v___x_1572_ = l_Lean_stringToMessageData(v___x_1571_);
return v___x_1572_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13(void){
_start:
{
lean_object* v___x_1574_; lean_object* v___x_1575_; 
v___x_1574_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__12));
v___x_1575_ = l_Lean_stringToMessageData(v___x_1574_);
return v___x_1575_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15(void){
_start:
{
lean_object* v___x_1577_; lean_object* v___x_1578_; 
v___x_1577_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__14));
v___x_1578_ = l_Lean_stringToMessageData(v___x_1577_);
return v___x_1578_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17(void){
_start:
{
lean_object* v___x_1580_; lean_object* v___x_1581_; 
v___x_1580_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__16));
v___x_1581_ = l_Lean_stringToMessageData(v___x_1580_);
return v___x_1581_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19(void){
_start:
{
lean_object* v___x_1583_; lean_object* v___x_1584_; 
v___x_1583_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__18));
v___x_1584_ = l_Lean_stringToMessageData(v___x_1583_);
return v___x_1584_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21(void){
_start:
{
lean_object* v___x_1586_; lean_object* v___x_1587_; 
v___x_1586_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__20));
v___x_1587_ = l_Lean_stringToMessageData(v___x_1586_);
return v___x_1587_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23(void){
_start:
{
lean_object* v___x_1589_; lean_object* v___x_1590_; 
v___x_1589_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__22));
v___x_1590_ = l_Lean_stringToMessageData(v___x_1589_);
return v___x_1590_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25(void){
_start:
{
lean_object* v___x_1592_; lean_object* v___x_1593_; 
v___x_1592_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__24));
v___x_1593_ = l_Lean_stringToMessageData(v___x_1592_);
return v___x_1593_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27(void){
_start:
{
lean_object* v___x_1595_; lean_object* v___x_1596_; 
v___x_1595_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__26));
v___x_1596_ = l_Lean_stringToMessageData(v___x_1595_);
return v___x_1596_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(lean_object* v_msg_1597_, lean_object* v_declHint_1598_, lean_object* v___y_1599_){
_start:
{
lean_object* v___x_1601_; lean_object* v___x_1602_; lean_object* v_env_1603_; uint8_t v___x_1604_; 
v___x_1601_ = lean_box(0);
v___x_1602_ = lean_st_ref_get(v___y_1599_);
v_env_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc_ref(v_env_1603_);
lean_dec(v___x_1602_);
v___x_1604_ = l_Lean_Name_isAnonymous(v_declHint_1598_);
if (v___x_1604_ == 0)
{
uint8_t v_isExporting_1605_; 
v_isExporting_1605_ = lean_ctor_get_uint8(v_env_1603_, sizeof(void*)*13);
if (v_isExporting_1605_ == 0)
{
uint8_t v_tag_1606_; 
lean_dec_ref(v_env_1603_);
lean_dec(v_declHint_1598_);
v_tag_1606_ = 0;
struct lean_results_1 _res = {v_msg_1597_, v_tag_1606_};
return _res;
}
else
{
lean_object* v___x_1607_; uint8_t v___x_1608_; 
lean_inc_ref(v_env_1603_);
v___x_1607_ = l_Lean_Environment_setExporting(v_env_1603_, v___x_1604_);
v___x_1608_ = l_Lean_Environment_contains(v___x_1607_, v_declHint_1598_, v_isExporting_1605_);
if (v___x_1608_ == 0)
{
uint8_t v_tag_1609_; 
lean_dec_ref(v___x_1607_);
lean_dec_ref(v_env_1603_);
lean_dec(v_declHint_1598_);
v_tag_1609_ = 0;
struct lean_results_1 _res = {v_msg_1597_, v_tag_1609_};
return _res;
}
else
{
lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v_c_1615_; lean_object* v___x_1616_; 
v___x_1610_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2);
v___x_1611_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5);
v___x_1612_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1607_);
v___x_1613_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1613_, 0, v___x_1607_);
lean_ctor_set(v___x_1613_, 1, v___x_1610_);
lean_ctor_set(v___x_1613_, 2, v___x_1611_);
lean_ctor_set(v___x_1613_, 3, v___x_1612_);
lean_inc(v_declHint_1598_);
v___x_1614_ = l_Lean_MessageData_ofConstName(v_declHint_1598_, v___x_1604_);
v_c_1615_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1615_, 0, v___x_1613_);
lean_ctor_set(v_c_1615_, 1, v___x_1614_);
v___x_1616_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1607_, v_declHint_1598_);
lean_dec_ref(v___x_1607_);
if (!lean_is_scalar(v___x_1616_))
{
lean_object* v_val_1624_; lean_object* v___x_1625_; lean_object* v_modules_1626_; lean_object* v_moduleNames_1627_; lean_object* v_mod_1628_; uint8_t v___x_1641_; 
v_val_1624_ = lean_ctor_get(v___x_1616_, 0);
lean_inc(v_val_1624_);
lean_dec_ref_known(v___x_1616_, 1);
v___x_1625_ = l_Lean_Environment_header(v_env_1603_);
lean_dec_ref(v_env_1603_);
v_modules_1626_ = lean_ctor_get(v___x_1625_, 3);
lean_inc_ref(v_modules_1626_);
v_moduleNames_1627_ = lean_ctor_get(v___x_1625_, 4);
lean_inc_ref(v_moduleNames_1627_);
lean_dec_ref(v___x_1625_);
v_mod_1628_ = lean_array_get(v___x_1601_, v_moduleNames_1627_, v_val_1624_);
lean_dec_ref(v_moduleNames_1627_);
v___x_1641_ = l_Lean_isPrivateName(v_declHint_1598_);
lean_dec(v_declHint_1598_);
if (v___x_1641_ == 0)
{
lean_object* v___x_1642_; uint8_t v___x_1643_; 
v___x_1642_ = lean_array_get_size(v_modules_1626_);
v___x_1643_ = lean_nat_dec_lt(v_val_1624_, v___x_1642_);
if (v___x_1643_ == 0)
{
lean_dec_ref(v_modules_1626_);
lean_dec(v_val_1624_);
goto v___jp_1629_;
}
else
{
lean_object* v___x_1644_; lean_object* v_toImport_1645_; uint8_t v_isExported_1646_; 
v___x_1644_ = lean_array_fget(v_modules_1626_, v_val_1624_);
lean_dec(v_val_1624_);
lean_dec_ref(v_modules_1626_);
v_toImport_1645_ = lean_ctor_get(v___x_1644_, 0);
lean_inc_ref(v_toImport_1645_);
lean_dec(v___x_1644_);
v_isExported_1646_ = lean_ctor_get_uint8(v_toImport_1645_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1645_);
if (v_isExported_1646_ == 0)
{
goto v___jp_1629_;
}
else
{
lean_object* v___x_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; lean_object* v___x_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; uint8_t v_tag_1660_; 
v___x_1647_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17);
v___x_1648_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1648_, 0, v___x_1647_);
lean_ctor_set(v___x_1648_, 1, v_c_1615_);
v___x_1649_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19);
v___x_1650_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1650_, 0, v___x_1648_);
lean_ctor_set(v___x_1650_, 1, v___x_1649_);
v___x_1651_ = l_Lean_MessageData_ofName(v_mod_1628_);
lean_inc_ref(v___x_1651_);
v___x_1652_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1652_, 0, v___x_1650_);
lean_ctor_set(v___x_1652_, 1, v___x_1651_);
v___x_1653_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21);
v___x_1654_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1654_, 0, v___x_1652_);
lean_ctor_set(v___x_1654_, 1, v___x_1653_);
v___x_1655_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1654_);
lean_ctor_set(v___x_1655_, 1, v___x_1651_);
v___x_1656_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23);
v___x_1657_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1657_, 0, v___x_1655_);
lean_ctor_set(v___x_1657_, 1, v___x_1656_);
v___x_1658_ = l_Lean_MessageData_note(v___x_1657_);
v___x_1659_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1659_, 0, v_msg_1597_);
lean_ctor_set(v___x_1659_, 1, v___x_1658_);
v_tag_1660_ = 0;
struct lean_results_1 _res = {v___x_1659_, v_tag_1660_};
return _res;
}
}
}
else
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1663_; lean_object* v___x_1664_; lean_object* v___x_1665_; lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; uint8_t v_tag_1671_; 
lean_dec_ref(v_modules_1626_);
lean_dec(v_val_1624_);
v___x_1661_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7);
v___x_1662_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1662_, 0, v___x_1661_);
lean_ctor_set(v___x_1662_, 1, v_c_1615_);
v___x_1663_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25);
v___x_1664_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1664_, 0, v___x_1662_);
lean_ctor_set(v___x_1664_, 1, v___x_1663_);
v___x_1665_ = l_Lean_MessageData_ofName(v_mod_1628_);
v___x_1666_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1666_, 0, v___x_1664_);
lean_ctor_set(v___x_1666_, 1, v___x_1665_);
v___x_1667_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27);
v___x_1668_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1668_, 0, v___x_1666_);
lean_ctor_set(v___x_1668_, 1, v___x_1667_);
v___x_1669_ = l_Lean_MessageData_note(v___x_1668_);
v___x_1670_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1670_, 0, v_msg_1597_);
lean_ctor_set(v___x_1670_, 1, v___x_1669_);
v_tag_1671_ = 0;
struct lean_results_1 _res = {v___x_1670_, v_tag_1671_};
return _res;
}
v___jp_1629_:
{
lean_object* v___x_1630_; lean_object* v___x_1631_; lean_object* v___x_1632_; lean_object* v___x_1633_; lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; lean_object* v___x_1639_; uint8_t v_tag_1640_; 
v___x_1630_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11);
v___x_1631_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1631_, 0, v___x_1630_);
lean_ctor_set(v___x_1631_, 1, v_c_1615_);
v___x_1632_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13);
v___x_1633_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1633_, 0, v___x_1631_);
lean_ctor_set(v___x_1633_, 1, v___x_1632_);
v___x_1634_ = l_Lean_MessageData_ofName(v_mod_1628_);
v___x_1635_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1635_, 0, v___x_1633_);
lean_ctor_set(v___x_1635_, 1, v___x_1634_);
v___x_1636_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15);
v___x_1637_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1637_, 0, v___x_1635_);
lean_ctor_set(v___x_1637_, 1, v___x_1636_);
v___x_1638_ = l_Lean_MessageData_note(v___x_1637_);
v___x_1639_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1639_, 0, v_msg_1597_);
lean_ctor_set(v___x_1639_, 1, v___x_1638_);
v_tag_1640_ = 0;
struct lean_results_1 _res = {v___x_1639_, v_tag_1640_};
return _res;
}
}
else
{
lean_object* v___x_1617_; lean_object* v___x_1618_; lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; uint8_t v_tag_1623_; 
lean_dec_ref(v_env_1603_);
lean_dec(v_declHint_1598_);
v___x_1617_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7);
v___x_1618_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1618_, 0, v___x_1617_);
lean_ctor_set(v___x_1618_, 1, v_c_1615_);
v___x_1619_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9);
v___x_1620_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1620_, 0, v___x_1618_);
lean_ctor_set(v___x_1620_, 1, v___x_1619_);
v___x_1621_ = l_Lean_MessageData_note(v___x_1620_);
v___x_1622_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1622_, 0, v_msg_1597_);
lean_ctor_set(v___x_1622_, 1, v___x_1621_);
v_tag_1623_ = 0;
struct lean_results_1 _res = {v___x_1622_, v_tag_1623_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1672_; 
lean_dec_ref(v_env_1603_);
lean_dec(v_declHint_1598_);
v_tag_1672_ = 0;
struct lean_results_1 _res = {v_msg_1597_, v_tag_1672_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___boxed(lean_object* v_msg_1673_, lean_object* v_declHint_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_){
_start:
{
lean_object* v_res_1677_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(v_msg_1673_, v_declHint_1674_, v___y_1675_);
v_res_1677_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1677_, 0, _res.v0);
}
lean_dec(v___y_1675_);
return v_res_1677_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10(lean_object* v_msg_1678_, lean_object* v_declHint_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_){
_start:
{
lean_object* v___y_1685_; uint8_t v___y_1686_; lean_object* v___x_1687_; lean_object* v___x_1688_; uint8_t v_tag_1689_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(v_msg_1678_, v_declHint_1679_, v___y_1683_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
v___x_1687_ = l_Lean_unknownIdentifierMessageTag;
v___x_1688_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1688_, 0, v___x_1687_);
lean_ctor_set(v___x_1688_, 1, v___y_1685_);
v_tag_1689_ = 0;
struct lean_results_1 _res = {v___x_1688_, v_tag_1689_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10___boxed(lean_object* v_msg_1690_, lean_object* v_declHint_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
lean_object* v_res_1697_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10(v_msg_1690_, v_declHint_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_);
v_res_1697_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1697_, 0, _res.v0);
}
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
return v_res_1697_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(lean_object* v_ref_1698_, lean_object* v_msg_1699_, lean_object* v_declHint_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_, lean_object* v___y_1704_){
_start:
{
lean_object* v___y_1706_; uint8_t v___y_1707_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10(v_msg_1699_, v_declHint_1700_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
v___y_1706_ = _res.v0;
v___y_1707_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(v_ref_1698_, v___y_1706_, v___y_1701_, v___y_1702_, v___y_1703_, v___y_1704_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_ref_1710_, lean_object* v_msg_1711_, lean_object* v_declHint_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_, lean_object* v___y_1717_){
_start:
{
lean_object* v_res_1718_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_1710_, v_msg_1711_, v_declHint_1712_, v___y_1713_, v___y_1714_, v___y_1715_, v___y_1716_);
v_res_1718_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1718_, 0, _res.v0);
}
lean_dec(v___y_1716_);
lean_dec_ref(v___y_1715_);
lean_dec(v___y_1714_);
lean_dec_ref(v___y_1713_);
lean_dec(v_ref_1710_);
return v_res_1718_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_1720_; lean_object* v___x_1721_; 
v___x_1720_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__0));
v___x_1721_ = l_Lean_stringToMessageData(v___x_1720_);
return v___x_1721_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_1723_; lean_object* v___x_1724_; 
v___x_1723_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__2));
v___x_1724_ = l_Lean_stringToMessageData(v___x_1723_);
return v___x_1724_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_ref_1725_, lean_object* v_constName_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_){
_start:
{
lean_object* v___x_1732_; uint8_t v___x_1733_; lean_object* v___x_1734_; lean_object* v___x_1735_; lean_object* v___x_1736_; lean_object* v___x_1737_; 
v___x_1732_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1);
v___x_1733_ = 0;
lean_inc(v_constName_1726_);
v___x_1734_ = l_Lean_MessageData_ofConstName(v_constName_1726_, v___x_1733_);
v___x_1735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1735_, 0, v___x_1732_);
lean_ctor_set(v___x_1735_, 1, v___x_1734_);
v___x_1736_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3);
v___x_1737_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1737_, 0, v___x_1735_);
lean_ctor_set(v___x_1737_, 1, v___x_1736_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_1725_, v___x_1737_, v_constName_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_ref_1740_, lean_object* v_constName_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_){
_start:
{
lean_object* v_res_1747_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1740_, v_constName_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_);
v_res_1747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1747_, 0, _res.v0);
}
lean_dec(v___y_1745_);
lean_dec_ref(v___y_1744_);
lean_dec(v___y_1743_);
lean_dec_ref(v___y_1742_);
lean_dec(v_ref_1740_);
return v_res_1747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_1748_, lean_object* v___y_1749_, lean_object* v___y_1750_, lean_object* v___y_1751_, lean_object* v___y_1752_){
_start:
{
lean_object* v_ref_1754_; 
v_ref_1754_ = lean_ctor_get(v___y_1751_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_1754_, v_constName_1748_, v___y_1749_, v___y_1750_, v___y_1751_, v___y_1752_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_){
_start:
{
lean_object* v_res_1763_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(v_constName_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_);
v_res_1763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1763_, 0, _res.v0);
}
lean_dec(v___y_1761_);
lean_dec_ref(v___y_1760_);
lean_dec(v___y_1759_);
lean_dec_ref(v___y_1758_);
return v_res_1763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0(lean_object* v_constName_1764_, lean_object* v___y_1765_, lean_object* v___y_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_){
_start:
{
lean_object* v___x_1770_; lean_object* v_env_1771_; uint8_t v___x_1772_; lean_object* v___x_1773_; 
v___x_1770_ = lean_st_ref_get(v___y_1768_);
v_env_1771_ = lean_ctor_get(v___x_1770_, 0);
lean_inc_ref(v_env_1771_);
lean_dec(v___x_1770_);
v___x_1772_ = 0;
v___x_1773_ = l_Lean_Environment_find_x3f(v_env_1771_, v_constName_1764_, v___x_1772_);
lean_dec_ref(v_env_1771_);
if (!lean_is_scalar(v___x_1773_))
{
lean_object* v_val_1776_; uint8_t v_tag_1777_; 
lean_dec(v_constName_1764_);
v_val_1776_ = lean_ctor_get(v___x_1773_, 0);
lean_inc(v_val_1776_);
lean_dec_ref_known(v___x_1773_, 1);
v_tag_1777_ = 0;
struct lean_results_1 _res = {v_val_1776_, v_tag_1777_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(v_constName_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0___boxed(lean_object* v_constName_1778_, lean_object* v___y_1779_, lean_object* v___y_1780_, lean_object* v___y_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_){
_start:
{
lean_object* v_res_1784_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0(v_constName_1778_, v___y_1779_, v___y_1780_, v___y_1781_, v___y_1782_);
v_res_1784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1784_, 0, _res.v0);
}
lean_dec(v___y_1782_);
lean_dec_ref(v___y_1781_);
lean_dec(v___y_1780_);
lean_dec_ref(v___y_1779_);
return v_res_1784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(lean_object* v_declName_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_){
_start:
{
lean_object* v___y_1791_; uint8_t v___y_1792_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0(v_declName_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_);
v___y_1791_ = _res.v0;
v___y_1792_ = _res.v1;
}
if (v___y_1792_ == 0)
{
if (lean_obj_tag(v___y_1791_) == 5)
{
lean_object* v_val_1793_; uint8_t v_hasLargeElim_1794_; uint8_t v_tag_1795_; lean_object* v___x_1796_; 
v_val_1793_ = lean_ctor_get(v___y_1791_, 0);
lean_inc_ref(v_val_1793_);
lean_dec_ref_known(v___y_1791_, 1);
v_hasLargeElim_1794_ = lean_ctor_get_uint8(v_val_1793_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1793_);
v_tag_1795_ = 0;
v___x_1796_ = lean_box(v_hasLargeElim_1794_);
struct lean_results_1 _res = {v___x_1796_, v_tag_1795_};
return _res;
}
else
{
uint8_t v___x_1797_; uint8_t v_tag_1798_; lean_object* v___x_1799_; 
lean_dec(v___y_1791_);
v___x_1797_ = 0;
v_tag_1798_ = 0;
v___x_1799_ = lean_box(v___x_1797_);
struct lean_results_1 _res = {v___x_1799_, v_tag_1798_};
return _res;
}
}
else
{
uint8_t v_tag_1800_; 
v_tag_1800_ = 1;
struct lean_results_1 _res = {v___y_1791_, v_tag_1800_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0___boxed(lean_object* v_declName_1801_, lean_object* v___y_1802_, lean_object* v___y_1803_, lean_object* v___y_1804_, lean_object* v___y_1805_, lean_object* v___y_1806_){
_start:
{
lean_object* v_res_1807_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_declName_1801_, v___y_1802_, v___y_1803_, v___y_1804_, v___y_1805_);
v_res_1807_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1807_, 0, _res.v0);
}
lean_dec(v___y_1805_);
lean_dec_ref(v___y_1804_);
lean_dec(v___y_1803_);
lean_dec_ref(v___y_1802_);
return v_res_1807_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6(void){
_start:
{
lean_object* v___x_1819_; lean_object* v___x_1820_; lean_object* v___x_1821_; 
v___x_1819_ = lean_box(0);
v___x_1820_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__5));
v___x_1821_ = l_Lean_mkConst(v___x_1820_, v___x_1819_);
return v___x_1821_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7(lean_object* v_config_1824_, lean_object* v_mvarId_1825_, lean_object* v_as_1826_, size_t v_sz_1827_, size_t v_i_1828_, lean_object* v_b_1829_, lean_object* v___y_1830_, lean_object* v___y_1831_, lean_object* v___y_1832_, lean_object* v___y_1833_){
_start:
{
uint8_t v___x_1835_; 
v___x_1835_ = lean_usize_dec_lt(v_i_1828_, v_sz_1827_);
if (v___x_1835_ == 0)
{
uint8_t v_tag_1836_; 
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_1836_ = 0;
struct lean_results_1 _res = {v_b_1829_, v_tag_1836_};
return _res;
}
else
{
lean_object* v_snd_1837_; lean_object* v___x_1839_; uint8_t v_isShared_1840_; uint8_t v_isSharedCheck_2207_; 
v_snd_1837_ = lean_ctor_get(v_b_1829_, 1);
v_isSharedCheck_2207_ = !lean_is_exclusive(v_b_1829_);
if (v_isSharedCheck_2207_ == 0)
{
lean_object* v_unused_2208_; 
v_unused_2208_ = lean_ctor_get(v_b_1829_, 0);
lean_dec(v_unused_2208_);
v___x_1839_ = v_b_1829_;
v_isShared_1840_ = v_isSharedCheck_2207_;
goto v_resetjp_1838_;
}
else
{
lean_inc(v_snd_1837_);
lean_dec(v_b_1829_);
v___x_1839_ = lean_box(0);
v_isShared_1840_ = v_isSharedCheck_2207_;
goto v_resetjp_1838_;
}
v_resetjp_1838_:
{
lean_object* v_a_1842_; lean_object* v___x_1848_; lean_object* v_a_1850_; lean_object* v_a_1856_; 
v___x_1848_ = lean_box(0);
v_a_1856_ = lean_array_uget(v_as_1826_, v_i_1828_);
if (!lean_is_scalar(v_a_1856_))
{
lean_object* v_val_1857_; lean_object* v___x_1859_; uint8_t v_isShared_1860_; uint8_t v_isSharedCheck_2206_; 
v_val_1857_ = lean_ctor_get(v_a_1856_, 0);
v_isSharedCheck_2206_ = !lean_is_exclusive(v_a_1856_);
if (v_isSharedCheck_2206_ == 0)
{
v___x_1859_ = v_a_1856_;
v_isShared_1860_ = v_isSharedCheck_2206_;
goto v_resetjp_1858_;
}
else
{
lean_inc(v_val_1857_);
lean_dec(v_a_1856_);
v___x_1859_ = lean_box(0);
v_isShared_1860_ = v_isSharedCheck_2206_;
goto v_resetjp_1858_;
}
v_resetjp_1858_:
{
lean_object* v___x_1861_; lean_object* v___x_1862_; uint8_t v___y_1864_; uint8_t v___y_1865_; lean_object* v___y_1866_; lean_object* v___y_1867_; lean_object* v___y_1868_; lean_object* v___y_1869_; uint8_t v___x_1882_; 
v___x_1861_ = lean_box(0);
v___x_1862_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__0));
v___x_1882_ = l_Lean_LocalDecl_isImplementationDetail(v_val_1857_);
if (v___x_1882_ == 0)
{
lean_object* v___x_1883_; uint8_t v___y_1885_; uint8_t v___y_1886_; lean_object* v___y_1887_; lean_object* v___y_1888_; lean_object* v___y_1889_; lean_object* v___y_1890_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v___y_1903_; uint8_t v___y_1904_; lean_object* v___y_1905_; uint8_t v___y_1906_; lean_object* v_a_1907_; lean_object* v___y_1913_; lean_object* v___y_1914_; lean_object* v___y_1915_; lean_object* v___y_1916_; uint8_t v___y_1917_; lean_object* v___y_1918_; lean_object* v___y_1919_; uint8_t v___y_1920_; lean_object* v___y_1921_; lean_object* v___y_1935_; lean_object* v___y_1936_; lean_object* v___y_1937_; uint8_t v___y_1938_; lean_object* v___y_1939_; lean_object* v___y_1940_; uint8_t v___y_1941_; lean_object* v___y_1942_; uint8_t v___y_1955_; uint8_t v_isHEq_1956_; lean_object* v___y_1957_; lean_object* v___y_1958_; lean_object* v___y_1959_; lean_object* v___y_1960_; uint8_t v_isEq_1990_; lean_object* v___y_1991_; lean_object* v___y_1992_; lean_object* v___y_1993_; lean_object* v___y_1994_; lean_object* v___y_2056_; lean_object* v___y_2057_; lean_object* v___y_2058_; lean_object* v___y_2059_; lean_object* v___y_2111_; lean_object* v___y_2112_; lean_object* v___y_2113_; lean_object* v___y_2114_; lean_object* v___y_2177_; uint8_t v___y_2178_; 
v___x_1883_ = l_Lean_LocalDecl_type(v_val_1857_);
lean_inc_ref(v___x_1883_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNot_x3f(v___x_1883_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v___y_2177_ = _res.v0;
v___y_2178_ = _res.v1;
}
if (v___y_2178_ == 0)
{
if (lean_obj_tag(v___y_2177_) == 1)
{
lean_object* v_val_2179_; lean_object* v___y_2180_; uint8_t v___y_2181_; 
v_val_2179_ = lean_ctor_get(v___y_2177_, 0);
lean_inc(v_val_2179_);
lean_dec_ref_known(v___y_2177_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_findLocalDeclWithType_x3f(v_val_2179_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v___y_2180_ = _res.v0;
v___y_2181_ = _res.v1;
}
if (v___y_2181_ == 0)
{
if (lean_obj_tag(v___y_2180_) == 1)
{
lean_object* v_val_2182_; lean_object* v___x_2184_; uint8_t v_isShared_2185_; uint8_t v_isSharedCheck_2203_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec_ref(v_config_1824_);
v_val_2182_ = lean_ctor_get(v___y_2180_, 0);
v_isSharedCheck_2203_ = !lean_is_exclusive(v___y_2180_);
if (v_isSharedCheck_2203_ == 0)
{
v___x_2184_ = v___y_2180_;
v_isShared_2185_ = v_isSharedCheck_2203_;
goto v_resetjp_2183_;
}
else
{
lean_inc(v_val_2182_);
lean_dec(v___y_2180_);
v___x_2184_ = lean_box(0);
v_isShared_2185_ = v_isSharedCheck_2203_;
goto v_resetjp_2183_;
}
v_resetjp_2183_:
{
lean_object* v___y_2186_; uint8_t v___y_2187_; 
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1825_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v___y_2186_ = _res.v0;
v___y_2187_ = _res.v1;
}
if (v___y_2187_ == 0)
{
lean_object* v___x_2188_; lean_object* v___x_2189_; lean_object* v___x_2190_; lean_object* v___y_2191_; uint8_t v___y_2192_; 
v___x_2188_ = l_Lean_LocalDecl_toExpr(v_val_1857_);
v___x_2189_ = l_Lean_mkFVar(v_val_2182_);
v___x_2190_ = l_Lean_Expr_app___override(v___x_2188_, v___x_2189_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v___y_2186_, v___x_2190_, v___y_1830_, v___y_1831_, v___y_1832_, v___y_1833_);
v___y_2191_ = _res.v0;
v___y_2192_ = _res.v1;
}
if (v___y_2192_ == 0)
{
lean_object* v___y_2193_; uint8_t v___y_2194_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1825_, v___y_2191_, v___y_1831_);
v___y_2193_ = _res.v0;
v___y_2194_ = _res.v1;
}
if (v___y_2194_ == 0)
{
lean_object* v___x_2195_; lean_object* v___x_2197_; 
lean_dec(v___y_2193_);
v___x_2195_ = lean_box(v___x_1835_);
if (v_isShared_2185_ == 0)
{
lean_ctor_set(v___x_2184_, 0, v___x_2195_);
v___x_2197_ = v___x_2184_;
goto v_reusejp_2196_;
}
else
{
lean_object* v_reuseFailAlloc_2199_; 
v_reuseFailAlloc_2199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2199_, 0, v___x_2195_);
v___x_2197_ = v_reuseFailAlloc_2199_;
goto v_reusejp_2196_;
}
v_reusejp_2196_:
{
lean_object* v___x_2198_; 
v___x_2198_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2198_, 0, v___x_2197_);
lean_ctor_set(v___x_2198_, 1, v___x_1861_);
v_a_1842_ = v___x_2198_;
goto v___jp_1841_;
}
}
else
{
uint8_t v_tag_2200_; 
lean_del_object(v___x_2184_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_tag_2200_ = 1;
struct lean_results_1 _res = {v___y_2193_, v_tag_2200_};
return _res;
}
}
else
{
uint8_t v_tag_2201_; 
lean_del_object(v___x_2184_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2201_ = 1;
struct lean_results_1 _res = {v___y_2191_, v_tag_2201_};
return _res;
}
}
else
{
uint8_t v_tag_2202_; 
lean_del_object(v___x_2184_);
lean_dec(v_val_2182_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2202_ = 1;
struct lean_results_1 _res = {v___y_2186_, v_tag_2202_};
return _res;
}
}
}
else
{
lean_dec(v___y_2180_);
v___y_2111_ = v___y_1830_;
v___y_2112_ = v___y_1831_;
v___y_2113_ = v___y_1832_;
v___y_2114_ = v___y_1833_;
goto v___jp_2110_;
}
}
else
{
uint8_t v_tag_2204_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2204_ = 1;
struct lean_results_1 _res = {v___y_2180_, v_tag_2204_};
return _res;
}
}
else
{
lean_dec(v___y_2177_);
v___y_2111_ = v___y_1830_;
v___y_2112_ = v___y_1831_;
v___y_2113_ = v___y_1832_;
v___y_2114_ = v___y_1833_;
goto v___jp_2110_;
}
}
else
{
uint8_t v_tag_2205_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2205_ = 1;
struct lean_results_1 _res = {v___y_2177_, v_tag_2205_};
return _res;
}
v___jp_1884_:
{
uint8_t v_genDiseq_1891_; 
v_genDiseq_1891_ = lean_ctor_get_uint8(v_config_1824_, sizeof(void*)*1 + 2);
if (v_genDiseq_1891_ == 0)
{
lean_dec_ref(v___x_1883_);
v___y_1864_ = v___y_1885_;
v___y_1865_ = v___y_1886_;
v___y_1866_ = v___y_1887_;
v___y_1867_ = v___y_1888_;
v___y_1868_ = v___y_1889_;
v___y_1869_ = v___y_1890_;
goto v___jp_1863_;
}
else
{
uint8_t v___x_1892_; 
v___x_1892_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___x_1883_);
lean_dec_ref(v___x_1883_);
if (v___x_1892_ == 0)
{
v___y_1864_ = v___y_1885_;
v___y_1865_ = v___y_1886_;
v___y_1866_ = v___y_1887_;
v___y_1867_ = v___y_1888_;
v___y_1868_ = v___y_1889_;
v___y_1869_ = v___y_1890_;
goto v___jp_1863_;
}
else
{
lean_object* v___y_1893_; uint8_t v___y_1894_; 
lean_inc(v_val_1857_);
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_Meta_processGenDiseq(v_mvarId_1825_, v_val_1857_, v___y_1887_, v___y_1888_, v___y_1889_, v___y_1890_);
v___y_1893_ = _res.v0;
v___y_1894_ = _res.v1;
}
if (v___y_1894_ == 0)
{
uint8_t v___x_1895_; 
v___x_1895_ = lean_unbox(v___y_1893_);
lean_dec(v___y_1893_);
if (v___x_1895_ == 0)
{
v___y_1864_ = v___y_1885_;
v___y_1865_ = v___y_1886_;
v___y_1866_ = v___y_1887_;
v___y_1867_ = v___y_1888_;
v___y_1868_ = v___y_1889_;
v___y_1869_ = v___y_1890_;
goto v___jp_1863_;
}
else
{
lean_object* v___x_1896_; lean_object* v___x_1897_; lean_object* v___x_1898_; 
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v___x_1896_ = lean_box(v___x_1835_);
v___x_1897_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1897_, 0, v___x_1896_);
v___x_1898_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1898_, 0, v___x_1897_);
lean_ctor_set(v___x_1898_, 1, v___x_1861_);
v_a_1842_ = v___x_1898_;
goto v___jp_1841_;
}
}
else
{
uint8_t v_tag_1899_; 
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_1899_ = 1;
struct lean_results_1 _res = {v___y_1893_, v_tag_1899_};
return _res;
}
}
}
}
v___jp_1900_:
{
uint8_t v___x_1908_; 
v___x_1908_ = l_Lean_Exception_isInterrupt(v_a_1907_);
if (v___x_1908_ == 0)
{
uint8_t v___x_1909_; 
lean_inc_ref(v_a_1907_);
v___x_1909_ = l_Lean_Exception_isRuntime(v_a_1907_);
if (v___x_1909_ == 0)
{
lean_dec_ref(v_a_1907_);
v___y_1885_ = v___y_1904_;
v___y_1886_ = v___y_1906_;
v___y_1887_ = v___y_1902_;
v___y_1888_ = v___y_1903_;
v___y_1889_ = v___y_1901_;
v___y_1890_ = v___y_1905_;
goto v___jp_1884_;
}
else
{
uint8_t v_tag_1910_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_1910_ = 1;
struct lean_results_1 _res = {v_a_1907_, v_tag_1910_};
return _res;
}
}
else
{
uint8_t v_tag_1911_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_1911_ = 1;
struct lean_results_1 _res = {v_a_1907_, v_tag_1911_};
return _res;
}
}
v___jp_1912_:
{
lean_object* v___x_1922_; lean_object* v___x_1923_; lean_object* v___y_1924_; uint8_t v___y_1925_; 
v___x_1922_ = lean_array_push(v___y_1921_, v___y_1916_);
lean_inc_ref(v___y_1919_);
v___x_1923_ = l_Lean_mkAppN(v___y_1919_, v___x_1922_);
lean_dec_ref(v___x_1922_);
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1825_, v___y_1914_, v___y_1915_, v___y_1913_, v___y_1918_);
v___y_1924_ = _res.v0;
v___y_1925_ = _res.v1;
}
if (v___y_1925_ == 0)
{
lean_object* v___x_1926_; lean_object* v___y_1927_; uint8_t v___y_1928_; 
lean_inc(v_val_1857_);
v___x_1926_ = l_Lean_LocalDecl_toExpr(v_val_1857_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_1924_, v___x_1926_, v___x_1923_, v___y_1914_, v___y_1915_, v___y_1913_, v___y_1918_);
v___y_1927_ = _res.v0;
v___y_1928_ = _res.v1;
}
if (v___y_1928_ == 0)
{
lean_object* v___y_1929_; uint8_t v___y_1930_; 
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1825_, v___y_1927_, v___y_1915_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
if (v___y_1930_ == 0)
{
lean_object* v___x_1931_; lean_object* v___x_1932_; lean_object* v___x_1933_; 
lean_dec(v___y_1929_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v___x_1931_ = lean_box(v___x_1835_);
v___x_1932_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1932_, 0, v___x_1931_);
v___x_1933_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1933_, 0, v___x_1932_);
lean_ctor_set(v___x_1933_, 1, v___x_1861_);
v_a_1842_ = v___x_1933_;
goto v___jp_1841_;
}
else
{
v___y_1901_ = v___y_1913_;
v___y_1902_ = v___y_1914_;
v___y_1903_ = v___y_1915_;
v___y_1904_ = v___y_1917_;
v___y_1905_ = v___y_1918_;
v___y_1906_ = v___y_1920_;
v_a_1907_ = v___y_1929_;
goto v___jp_1900_;
}
}
else
{
v___y_1901_ = v___y_1913_;
v___y_1902_ = v___y_1914_;
v___y_1903_ = v___y_1915_;
v___y_1904_ = v___y_1917_;
v___y_1905_ = v___y_1918_;
v___y_1906_ = v___y_1920_;
v_a_1907_ = v___y_1927_;
goto v___jp_1900_;
}
}
else
{
lean_dec_ref(v___x_1923_);
v___y_1901_ = v___y_1913_;
v___y_1902_ = v___y_1914_;
v___y_1903_ = v___y_1915_;
v___y_1904_ = v___y_1917_;
v___y_1905_ = v___y_1918_;
v___y_1906_ = v___y_1920_;
v_a_1907_ = v___y_1924_;
goto v___jp_1900_;
}
}
v___jp_1934_:
{
if (lean_ptr_tag(v___y_1942_) == 0)
{
lean_object* v_a_1943_; lean_object* v___x_1944_; uint8_t v___x_1945_; 
v_a_1943_ = lean_ctor_get(v___y_1942_, 0);
lean_inc(v_a_1943_);
lean_dec_ref_known(v___y_1942_, 1);
v___x_1944_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3));
v___x_1945_ = l_Lean_Expr_isConstOf(v_a_1943_, v___x_1944_);
lean_dec(v_a_1943_);
if (v___x_1945_ == 0)
{
lean_dec_ref(v___y_1940_);
v___y_1885_ = v___y_1938_;
v___y_1886_ = v___y_1941_;
v___y_1887_ = v___y_1936_;
v___y_1888_ = v___y_1937_;
v___y_1889_ = v___y_1935_;
v___y_1890_ = v___y_1939_;
goto v___jp_1884_;
}
else
{
lean_object* v___y_1946_; uint8_t v___y_1947_; 
lean_inc_ref(v___y_1940_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___y_1940_, v___y_1936_, v___y_1937_, v___y_1935_, v___y_1939_);
v___y_1946_ = _res.v0;
v___y_1947_ = _res.v1;
}
if (v___y_1947_ == 0)
{
lean_object* v___x_1948_; uint8_t v___x_1949_; 
v___x_1948_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6);
v___x_1949_ = l_Lean_Expr_isApp(v___y_1940_);
if (v___x_1949_ == 0)
{
lean_object* v___x_1950_; 
lean_dec_ref(v___y_1940_);
v___x_1950_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7));
v___y_1913_ = v___y_1935_;
v___y_1914_ = v___y_1936_;
v___y_1915_ = v___y_1937_;
v___y_1916_ = v___y_1946_;
v___y_1917_ = v___y_1938_;
v___y_1918_ = v___y_1939_;
v___y_1919_ = v___x_1948_;
v___y_1920_ = v___y_1941_;
v___y_1921_ = v___x_1950_;
goto v___jp_1912_;
}
else
{
lean_object* v___x_1951_; lean_object* v___x_1952_; 
v___x_1951_ = l_Lean_Expr_getAppNumArgs(v___y_1940_);
v___x_1952_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_1951_, v___y_1940_);
lean_dec_ref(v___y_1940_);
lean_dec(v___x_1951_);
v___y_1913_ = v___y_1935_;
v___y_1914_ = v___y_1936_;
v___y_1915_ = v___y_1937_;
v___y_1916_ = v___y_1946_;
v___y_1917_ = v___y_1938_;
v___y_1918_ = v___y_1939_;
v___y_1919_ = v___x_1948_;
v___y_1920_ = v___y_1941_;
v___y_1921_ = v___x_1952_;
goto v___jp_1912_;
}
}
else
{
lean_dec_ref(v___y_1940_);
v___y_1901_ = v___y_1935_;
v___y_1902_ = v___y_1936_;
v___y_1903_ = v___y_1937_;
v___y_1904_ = v___y_1938_;
v___y_1905_ = v___y_1939_;
v___y_1906_ = v___y_1941_;
v_a_1907_ = v___y_1946_;
goto v___jp_1900_;
}
}
}
else
{
lean_object* v_a_1953_; 
lean_dec_ref(v___y_1940_);
v_a_1953_ = lean_ctor_get(v___y_1942_, 0);
lean_inc(v_a_1953_);
lean_dec_ref_known(v___y_1942_, 1);
v___y_1901_ = v___y_1935_;
v___y_1902_ = v___y_1936_;
v___y_1903_ = v___y_1937_;
v___y_1904_ = v___y_1938_;
v___y_1905_ = v___y_1939_;
v___y_1906_ = v___y_1941_;
v_a_1907_ = v_a_1953_;
goto v___jp_1900_;
}
}
v___jp_1954_:
{
uint8_t v_useDecide_1961_; 
v_useDecide_1961_ = lean_ctor_get_uint8(v_config_1824_, sizeof(void*)*1);
if (v_useDecide_1961_ == 0)
{
v___y_1885_ = v_isHEq_1956_;
v___y_1886_ = v___y_1955_;
v___y_1887_ = v___y_1957_;
v___y_1888_ = v___y_1958_;
v___y_1889_ = v___y_1959_;
v___y_1890_ = v___y_1960_;
goto v___jp_1884_;
}
else
{
uint8_t v___x_1962_; 
v___x_1962_ = l_Lean_Expr_hasFVar(v___x_1883_);
if (v___x_1962_ == 0)
{
lean_object* v___y_1963_; uint8_t v___y_1964_; 
lean_inc_ref(v___x_1883_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_1883_, v___y_1958_);
v___y_1963_ = _res.v0;
v___y_1964_ = _res.v1;
}
if (v___y_1964_ == 0)
{
uint8_t v___x_1965_; 
v___x_1965_ = l_Lean_Expr_hasMVar(v___y_1963_);
if (v___x_1965_ == 0)
{
uint8_t v___x_1966_; 
v___x_1966_ = l_Lean_Expr_hasFVar(v___y_1963_);
lean_dec(v___y_1963_);
if (v___x_1966_ == 0)
{
lean_object* v___y_1967_; uint8_t v___y_1968_; 
lean_inc_ref(v___x_1883_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecide(v___x_1883_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_);
v___y_1967_ = _res.v0;
v___y_1968_ = _res.v1;
}
if (v___y_1968_ == 0)
{
lean_object* v___x_1969_; uint8_t v_transparency_1970_; uint8_t v___x_1971_; uint8_t v___x_1972_; 
v___x_1969_ = l_Lean_Meta_Context_config(v___y_1957_);
v_transparency_1970_ = lean_ctor_get_uint8(v___x_1969_, 9);
lean_dec_ref(v___x_1969_);
v___x_1971_ = 1;
v___x_1972_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_1970_, v___x_1971_);
if (v___x_1972_ == 0)
{
lean_object* v_keyedConfig_1973_; uint8_t v_trackZetaDelta_1974_; lean_object* v_zetaDeltaSet_1975_; lean_object* v_lctx_1976_; lean_object* v_localInstances_1977_; lean_object* v_defEqCtx_x3f_1978_; lean_object* v_synthPendingDepth_1979_; lean_object* v_customCanUnfoldPredicate_x3f_1980_; uint8_t v_univApprox_1981_; uint8_t v_inTypeClassResolution_1982_; uint8_t v_cacheInferType_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; lean_object* v___x_1986_; 
v_keyedConfig_1973_ = lean_ctor_get(v___y_1957_, 0);
v_trackZetaDelta_1974_ = lean_ctor_get_uint8(v___y_1957_, sizeof(void*)*7);
v_zetaDeltaSet_1975_ = lean_ctor_get(v___y_1957_, 1);
v_lctx_1976_ = lean_ctor_get(v___y_1957_, 2);
v_localInstances_1977_ = lean_ctor_get(v___y_1957_, 3);
v_defEqCtx_x3f_1978_ = lean_ctor_get(v___y_1957_, 4);
v_synthPendingDepth_1979_ = lean_ctor_get(v___y_1957_, 5);
v_customCanUnfoldPredicate_x3f_1980_ = lean_ctor_get(v___y_1957_, 6);
v_univApprox_1981_ = lean_ctor_get_uint8(v___y_1957_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_1982_ = lean_ctor_get_uint8(v___y_1957_, sizeof(void*)*7 + 2);
v_cacheInferType_1983_ = lean_ctor_get_uint8(v___y_1957_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_1973_);
v___x_1984_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_1971_, v_keyedConfig_1973_);
lean_inc(v_customCanUnfoldPredicate_x3f_1980_);
lean_inc(v_synthPendingDepth_1979_);
lean_inc(v_defEqCtx_x3f_1978_);
lean_inc_ref(v_localInstances_1977_);
lean_inc_ref(v_lctx_1976_);
lean_inc(v_zetaDeltaSet_1975_);
v___x_1985_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_1985_, 0, v___x_1984_);
lean_ctor_set(v___x_1985_, 1, v_zetaDeltaSet_1975_);
lean_ctor_set(v___x_1985_, 2, v_lctx_1976_);
lean_ctor_set(v___x_1985_, 3, v_localInstances_1977_);
lean_ctor_set(v___x_1985_, 4, v_defEqCtx_x3f_1978_);
lean_ctor_set(v___x_1985_, 5, v_synthPendingDepth_1979_);
lean_ctor_set(v___x_1985_, 6, v_customCanUnfoldPredicate_x3f_1980_);
lean_ctor_set_uint8(v___x_1985_, sizeof(void*)*7, v_trackZetaDelta_1974_);
lean_ctor_set_uint8(v___x_1985_, sizeof(void*)*7 + 1, v_univApprox_1981_);
lean_ctor_set_uint8(v___x_1985_, sizeof(void*)*7 + 2, v_inTypeClassResolution_1982_);
lean_ctor_set_uint8(v___x_1985_, sizeof(void*)*7 + 3, v_cacheInferType_1983_);
lean_inc(v___y_1967_);
v___x_1986_ = lean_whnf(v___y_1967_, v___x_1985_, v___y_1958_, v___y_1959_, v___y_1960_);
lean_dec_ref_known(v___x_1985_, 7);
v___y_1935_ = v___y_1959_;
v___y_1936_ = v___y_1957_;
v___y_1937_ = v___y_1958_;
v___y_1938_ = v_isHEq_1956_;
v___y_1939_ = v___y_1960_;
v___y_1940_ = v___y_1967_;
v___y_1941_ = v___y_1955_;
v___y_1942_ = v___x_1986_;
goto v___jp_1934_;
}
else
{
lean_object* v___x_1987_; 
lean_inc(v___y_1967_);
v___x_1987_ = lean_whnf(v___y_1967_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_);
v___y_1935_ = v___y_1959_;
v___y_1936_ = v___y_1957_;
v___y_1937_ = v___y_1958_;
v___y_1938_ = v_isHEq_1956_;
v___y_1939_ = v___y_1960_;
v___y_1940_ = v___y_1967_;
v___y_1941_ = v___y_1955_;
v___y_1942_ = v___x_1987_;
goto v___jp_1934_;
}
}
else
{
v___y_1901_ = v___y_1959_;
v___y_1902_ = v___y_1957_;
v___y_1903_ = v___y_1958_;
v___y_1904_ = v_isHEq_1956_;
v___y_1905_ = v___y_1960_;
v___y_1906_ = v___y_1955_;
v_a_1907_ = v___y_1967_;
goto v___jp_1900_;
}
}
else
{
v___y_1885_ = v_isHEq_1956_;
v___y_1886_ = v___y_1955_;
v___y_1887_ = v___y_1957_;
v___y_1888_ = v___y_1958_;
v___y_1889_ = v___y_1959_;
v___y_1890_ = v___y_1960_;
goto v___jp_1884_;
}
}
else
{
lean_dec(v___y_1963_);
v___y_1885_ = v_isHEq_1956_;
v___y_1886_ = v___y_1955_;
v___y_1887_ = v___y_1957_;
v___y_1888_ = v___y_1958_;
v___y_1889_ = v___y_1959_;
v___y_1890_ = v___y_1960_;
goto v___jp_1884_;
}
}
else
{
uint8_t v_tag_1988_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_1988_ = 1;
struct lean_results_1 _res = {v___y_1963_, v_tag_1988_};
return _res;
}
}
else
{
v___y_1885_ = v_isHEq_1956_;
v___y_1886_ = v___y_1955_;
v___y_1887_ = v___y_1957_;
v___y_1888_ = v___y_1958_;
v___y_1889_ = v___y_1959_;
v___y_1890_ = v___y_1960_;
goto v___jp_1884_;
}
}
}
v___jp_1989_:
{
lean_object* v___y_1995_; uint8_t v___y_1996_; 
lean_inc_ref(v___x_1883_);
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v___x_1883_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_);
v___y_1995_ = _res.v0;
v___y_1996_ = _res.v1;
}
if (v___y_1996_ == 0)
{
if (lean_obj_tag(v___y_1995_) == 1)
{
lean_object* v_val_1997_; lean_object* v_snd_1998_; lean_object* v_snd_1999_; lean_object* v_fst_2000_; lean_object* v_fst_2001_; lean_object* v_fst_2002_; lean_object* v_snd_2003_; lean_object* v___x_2005_; uint8_t v_isShared_2006_; uint8_t v_isSharedCheck_2053_; 
v_val_1997_ = lean_ctor_get(v___y_1995_, 0);
lean_inc(v_val_1997_);
lean_dec_ref_known(v___y_1995_, 1);
v_snd_1998_ = lean_ctor_get(v_val_1997_, 1);
lean_inc(v_snd_1998_);
v_snd_1999_ = lean_ctor_get(v_snd_1998_, 1);
lean_inc(v_snd_1999_);
v_fst_2000_ = lean_ctor_get(v_val_1997_, 0);
lean_inc(v_fst_2000_);
lean_dec(v_val_1997_);
v_fst_2001_ = lean_ctor_get(v_snd_1998_, 0);
lean_inc(v_fst_2001_);
lean_dec(v_snd_1998_);
v_fst_2002_ = lean_ctor_get(v_snd_1999_, 0);
v_snd_2003_ = lean_ctor_get(v_snd_1999_, 1);
v_isSharedCheck_2053_ = !lean_is_exclusive(v_snd_1999_);
if (v_isSharedCheck_2053_ == 0)
{
v___x_2005_ = v_snd_1999_;
v_isShared_2006_ = v_isSharedCheck_2053_;
goto v_resetjp_2004_;
}
else
{
lean_inc(v_snd_2003_);
lean_inc(v_fst_2002_);
lean_dec(v_snd_1999_);
v___x_2005_ = lean_box(0);
v_isShared_2006_ = v_isSharedCheck_2053_;
goto v_resetjp_2004_;
}
v_resetjp_2004_:
{
lean_object* v___y_2007_; uint8_t v___y_2008_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_fst_2001_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_);
v___y_2007_ = _res.v0;
v___y_2008_ = _res.v1;
}
if (v___y_2008_ == 0)
{
if (lean_obj_tag(v___y_2007_) == 1)
{
lean_object* v_val_2009_; lean_object* v___y_2010_; uint8_t v___y_2011_; 
v_val_2009_ = lean_ctor_get(v___y_2007_, 0);
lean_inc(v_val_2009_);
lean_dec_ref_known(v___y_2007_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_snd_2003_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_);
v___y_2010_ = _res.v0;
v___y_2011_ = _res.v1;
}
if (v___y_2011_ == 0)
{
if (lean_obj_tag(v___y_2010_) == 1)
{
lean_object* v_val_2012_; lean_object* v___x_2014_; uint8_t v_isShared_2015_; uint8_t v_isSharedCheck_2050_; 
v_val_2012_ = lean_ctor_get(v___y_2010_, 0);
v_isSharedCheck_2050_ = !lean_is_exclusive(v___y_2010_);
if (v_isSharedCheck_2050_ == 0)
{
v___x_2014_ = v___y_2010_;
v_isShared_2015_ = v_isSharedCheck_2050_;
goto v_resetjp_2013_;
}
else
{
lean_inc(v_val_2012_);
lean_dec(v___y_2010_);
v___x_2014_ = lean_box(0);
v_isShared_2015_ = v_isSharedCheck_2050_;
goto v_resetjp_2013_;
}
v_resetjp_2013_:
{
lean_object* v_toConstantVal_2016_; lean_object* v_induct_2017_; lean_object* v___y_2018_; uint8_t v___y_2019_; 
v_toConstantVal_2016_ = lean_ctor_get(v_val_2009_, 0);
lean_inc_ref(v_toConstantVal_2016_);
v_induct_2017_ = lean_ctor_get(v_val_2009_, 1);
lean_inc(v_induct_2017_);
lean_dec(v_val_2009_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_2017_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_);
v___y_2018_ = _res.v0;
v___y_2019_ = _res.v1;
}
if (v___y_2019_ == 0)
{
lean_object* v_toConstantVal_2020_; lean_object* v_name_2021_; lean_object* v_name_2022_; uint8_t v___x_2023_; 
v_toConstantVal_2020_ = lean_ctor_get(v_val_2012_, 0);
lean_inc_ref(v_toConstantVal_2020_);
lean_dec(v_val_2012_);
v_name_2021_ = lean_ctor_get(v_toConstantVal_2016_, 0);
lean_inc(v_name_2021_);
lean_dec_ref(v_toConstantVal_2016_);
v_name_2022_ = lean_ctor_get(v_toConstantVal_2020_, 0);
lean_inc(v_name_2022_);
lean_dec_ref(v_toConstantVal_2020_);
v___x_2023_ = lean_name_eq(v_name_2021_, v_name_2022_);
lean_dec(v_name_2022_);
lean_dec(v_name_2021_);
if (v___x_2023_ == 0)
{
uint8_t v___x_2024_; 
v___x_2024_ = lean_unbox(v___y_2018_);
lean_dec(v___y_2018_);
if (v___x_2024_ == 0)
{
lean_del_object(v___x_2014_);
lean_del_object(v___x_2005_);
lean_dec(v_fst_2002_);
lean_dec(v_fst_2000_);
v___y_1955_ = v_isEq_1990_;
v_isHEq_1956_ = v___x_1835_;
v___y_1957_ = v___y_1991_;
v___y_1958_ = v___y_1992_;
v___y_1959_ = v___y_1993_;
v___y_1960_ = v___y_1994_;
goto v___jp_1954_;
}
else
{
lean_object* v___y_2025_; uint8_t v___y_2026_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_2000_, v_fst_2002_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
if (v___y_2026_ == 0)
{
uint8_t v___x_2027_; 
v___x_2027_ = lean_unbox(v___y_2025_);
lean_dec(v___y_2025_);
if (v___x_2027_ == 0)
{
lean_del_object(v___x_2014_);
lean_del_object(v___x_2005_);
v___y_1955_ = v_isEq_1990_;
v_isHEq_1956_ = v___x_1835_;
v___y_1957_ = v___y_1991_;
v___y_1958_ = v___y_1992_;
v___y_1959_ = v___y_1993_;
v___y_1960_ = v___y_1994_;
goto v___jp_1954_;
}
else
{
lean_object* v___y_2028_; uint8_t v___y_2029_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec_ref(v_config_1824_);
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1825_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_);
v___y_2028_ = _res.v0;
v___y_2029_ = _res.v1;
}
if (v___y_2029_ == 0)
{
lean_object* v___x_2030_; lean_object* v___y_2031_; uint8_t v___y_2032_; 
v___x_2030_ = l_Lean_LocalDecl_toExpr(v_val_1857_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_2030_, v___x_1835_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_);
v___y_2031_ = _res.v0;
v___y_2032_ = _res.v1;
}
if (v___y_2032_ == 0)
{
lean_object* v___y_2033_; uint8_t v___y_2034_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_2028_, v___y_2031_, v___y_1991_, v___y_1992_, v___y_1993_, v___y_1994_);
v___y_2033_ = _res.v0;
v___y_2034_ = _res.v1;
}
if (v___y_2034_ == 0)
{
lean_object* v___y_2035_; uint8_t v___y_2036_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1825_, v___y_2033_, v___y_1992_);
v___y_2035_ = _res.v0;
v___y_2036_ = _res.v1;
}
if (v___y_2036_ == 0)
{
lean_object* v___x_2037_; lean_object* v___x_2039_; 
lean_dec(v___y_2035_);
v___x_2037_ = lean_box(v___x_1835_);
if (v_isShared_2015_ == 0)
{
lean_ctor_set(v___x_2014_, 0, v___x_2037_);
v___x_2039_ = v___x_2014_;
goto v_reusejp_2038_;
}
else
{
lean_object* v_reuseFailAlloc_2043_; 
v_reuseFailAlloc_2043_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2043_, 0, v___x_2037_);
v___x_2039_ = v_reuseFailAlloc_2043_;
goto v_reusejp_2038_;
}
v_reusejp_2038_:
{
lean_object* v___x_2041_; 
if (v_isShared_2006_ == 0)
{
lean_ctor_set(v___x_2005_, 1, v___x_1861_);
lean_ctor_set(v___x_2005_, 0, v___x_2039_);
v___x_2041_ = v___x_2005_;
goto v_reusejp_2040_;
}
else
{
lean_object* v_reuseFailAlloc_2042_; 
v_reuseFailAlloc_2042_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2042_, 0, v___x_2039_);
lean_ctor_set(v_reuseFailAlloc_2042_, 1, v___x_1861_);
v___x_2041_ = v_reuseFailAlloc_2042_;
goto v_reusejp_2040_;
}
v_reusejp_2040_:
{
v_a_1842_ = v___x_2041_;
goto v___jp_1841_;
}
}
}
else
{
uint8_t v_tag_2044_; 
lean_del_object(v___x_2014_);
lean_del_object(v___x_2005_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_tag_2044_ = 1;
struct lean_results_1 _res = {v___y_2035_, v_tag_2044_};
return _res;
}
}
else
{
uint8_t v_tag_2045_; 
lean_del_object(v___x_2014_);
lean_del_object(v___x_2005_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2045_ = 1;
struct lean_results_1 _res = {v___y_2033_, v_tag_2045_};
return _res;
}
}
else
{
uint8_t v_tag_2046_; 
lean_dec(v___y_2028_);
lean_del_object(v___x_2014_);
lean_del_object(v___x_2005_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2046_ = 1;
struct lean_results_1 _res = {v___y_2031_, v_tag_2046_};
return _res;
}
}
else
{
uint8_t v_tag_2047_; 
lean_del_object(v___x_2014_);
lean_del_object(v___x_2005_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2047_ = 1;
struct lean_results_1 _res = {v___y_2028_, v_tag_2047_};
return _res;
}
}
}
else
{
uint8_t v_tag_2048_; 
lean_del_object(v___x_2014_);
lean_del_object(v___x_2005_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2048_ = 1;
struct lean_results_1 _res = {v___y_2025_, v_tag_2048_};
return _res;
}
}
}
else
{
lean_dec(v___y_2018_);
lean_del_object(v___x_2014_);
lean_del_object(v___x_2005_);
lean_dec(v_fst_2002_);
lean_dec(v_fst_2000_);
v___y_1955_ = v_isEq_1990_;
v_isHEq_1956_ = v___x_1835_;
v___y_1957_ = v___y_1991_;
v___y_1958_ = v___y_1992_;
v___y_1959_ = v___y_1993_;
v___y_1960_ = v___y_1994_;
goto v___jp_1954_;
}
}
else
{
uint8_t v_tag_2049_; 
lean_dec_ref(v_toConstantVal_2016_);
lean_del_object(v___x_2014_);
lean_dec(v_val_2012_);
lean_del_object(v___x_2005_);
lean_dec(v_fst_2002_);
lean_dec(v_fst_2000_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2049_ = 1;
struct lean_results_1 _res = {v___y_2018_, v_tag_2049_};
return _res;
}
}
}
else
{
lean_dec(v___y_2010_);
lean_dec(v_val_2009_);
lean_del_object(v___x_2005_);
lean_dec(v_fst_2002_);
lean_dec(v_fst_2000_);
v___y_1955_ = v_isEq_1990_;
v_isHEq_1956_ = v___x_1835_;
v___y_1957_ = v___y_1991_;
v___y_1958_ = v___y_1992_;
v___y_1959_ = v___y_1993_;
v___y_1960_ = v___y_1994_;
goto v___jp_1954_;
}
}
else
{
uint8_t v_tag_2051_; 
lean_dec(v_val_2009_);
lean_del_object(v___x_2005_);
lean_dec(v_fst_2002_);
lean_dec(v_fst_2000_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2051_ = 1;
struct lean_results_1 _res = {v___y_2010_, v_tag_2051_};
return _res;
}
}
else
{
lean_dec(v___y_2007_);
lean_del_object(v___x_2005_);
lean_dec(v_snd_2003_);
lean_dec(v_fst_2002_);
lean_dec(v_fst_2000_);
v___y_1955_ = v_isEq_1990_;
v_isHEq_1956_ = v___x_1835_;
v___y_1957_ = v___y_1991_;
v___y_1958_ = v___y_1992_;
v___y_1959_ = v___y_1993_;
v___y_1960_ = v___y_1994_;
goto v___jp_1954_;
}
}
else
{
uint8_t v_tag_2052_; 
lean_del_object(v___x_2005_);
lean_dec(v_snd_2003_);
lean_dec(v_fst_2002_);
lean_dec(v_fst_2000_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2052_ = 1;
struct lean_results_1 _res = {v___y_2007_, v_tag_2052_};
return _res;
}
}
}
else
{
lean_dec(v___y_1995_);
v___y_1955_ = v_isEq_1990_;
v_isHEq_1956_ = v___x_1882_;
v___y_1957_ = v___y_1991_;
v___y_1958_ = v___y_1992_;
v___y_1959_ = v___y_1993_;
v___y_1960_ = v___y_1994_;
goto v___jp_1954_;
}
}
else
{
uint8_t v_tag_2054_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2054_ = 1;
struct lean_results_1 _res = {v___y_1995_, v_tag_2054_};
return _res;
}
}
v___jp_2055_:
{
lean_object* v___y_2060_; uint8_t v___y_2061_; 
lean_inc_ref(v___x_1883_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_1883_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v___y_2060_ = _res.v0;
v___y_2061_ = _res.v1;
}
if (v___y_2061_ == 0)
{
if (lean_obj_tag(v___y_2060_) == 1)
{
lean_object* v_val_2062_; lean_object* v_snd_2063_; lean_object* v_fst_2064_; lean_object* v_snd_2065_; lean_object* v___x_2067_; uint8_t v_isShared_2068_; uint8_t v_isSharedCheck_2108_; 
v_val_2062_ = lean_ctor_get(v___y_2060_, 0);
lean_inc(v_val_2062_);
lean_dec_ref_known(v___y_2060_, 1);
v_snd_2063_ = lean_ctor_get(v_val_2062_, 1);
lean_inc(v_snd_2063_);
lean_dec(v_val_2062_);
v_fst_2064_ = lean_ctor_get(v_snd_2063_, 0);
v_snd_2065_ = lean_ctor_get(v_snd_2063_, 1);
v_isSharedCheck_2108_ = !lean_is_exclusive(v_snd_2063_);
if (v_isSharedCheck_2108_ == 0)
{
v___x_2067_ = v_snd_2063_;
v_isShared_2068_ = v_isSharedCheck_2108_;
goto v_resetjp_2066_;
}
else
{
lean_inc(v_snd_2065_);
lean_inc(v_fst_2064_);
lean_dec(v_snd_2063_);
v___x_2067_ = lean_box(0);
v_isShared_2068_ = v_isSharedCheck_2108_;
goto v_resetjp_2066_;
}
v_resetjp_2066_:
{
lean_object* v___y_2069_; uint8_t v___y_2070_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_fst_2064_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v___y_2069_ = _res.v0;
v___y_2070_ = _res.v1;
}
if (v___y_2070_ == 0)
{
if (lean_obj_tag(v___y_2069_) == 1)
{
lean_object* v_val_2071_; lean_object* v___y_2072_; uint8_t v___y_2073_; 
v_val_2071_ = lean_ctor_get(v___y_2069_, 0);
lean_inc(v_val_2071_);
lean_dec_ref_known(v___y_2069_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_snd_2065_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v___y_2072_ = _res.v0;
v___y_2073_ = _res.v1;
}
if (v___y_2073_ == 0)
{
if (lean_obj_tag(v___y_2072_) == 1)
{
lean_object* v_val_2074_; lean_object* v___x_2076_; uint8_t v_isShared_2077_; uint8_t v_isSharedCheck_2105_; 
v_val_2074_ = lean_ctor_get(v___y_2072_, 0);
v_isSharedCheck_2105_ = !lean_is_exclusive(v___y_2072_);
if (v_isSharedCheck_2105_ == 0)
{
v___x_2076_ = v___y_2072_;
v_isShared_2077_ = v_isSharedCheck_2105_;
goto v_resetjp_2075_;
}
else
{
lean_inc(v_val_2074_);
lean_dec(v___y_2072_);
v___x_2076_ = lean_box(0);
v_isShared_2077_ = v_isSharedCheck_2105_;
goto v_resetjp_2075_;
}
v_resetjp_2075_:
{
lean_object* v_toConstantVal_2078_; lean_object* v_induct_2079_; lean_object* v___y_2080_; uint8_t v___y_2081_; 
v_toConstantVal_2078_ = lean_ctor_get(v_val_2071_, 0);
lean_inc_ref(v_toConstantVal_2078_);
v_induct_2079_ = lean_ctor_get(v_val_2071_, 1);
lean_inc(v_induct_2079_);
lean_dec(v_val_2071_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_2079_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v___y_2080_ = _res.v0;
v___y_2081_ = _res.v1;
}
if (v___y_2081_ == 0)
{
lean_object* v_toConstantVal_2082_; lean_object* v_name_2083_; lean_object* v_name_2084_; uint8_t v___x_2085_; 
v_toConstantVal_2082_ = lean_ctor_get(v_val_2074_, 0);
lean_inc_ref(v_toConstantVal_2082_);
lean_dec(v_val_2074_);
v_name_2083_ = lean_ctor_get(v_toConstantVal_2078_, 0);
lean_inc(v_name_2083_);
lean_dec_ref(v_toConstantVal_2078_);
v_name_2084_ = lean_ctor_get(v_toConstantVal_2082_, 0);
lean_inc(v_name_2084_);
lean_dec_ref(v_toConstantVal_2082_);
v___x_2085_ = lean_name_eq(v_name_2083_, v_name_2084_);
lean_dec(v_name_2084_);
lean_dec(v_name_2083_);
if (v___x_2085_ == 0)
{
uint8_t v___x_2086_; 
v___x_2086_ = lean_unbox(v___y_2080_);
lean_dec(v___y_2080_);
if (v___x_2086_ == 0)
{
lean_del_object(v___x_2076_);
lean_del_object(v___x_2067_);
v_isEq_1990_ = v___x_1835_;
v___y_1991_ = v___y_2056_;
v___y_1992_ = v___y_2057_;
v___y_1993_ = v___y_2058_;
v___y_1994_ = v___y_2059_;
goto v___jp_1989_;
}
else
{
lean_object* v___y_2087_; uint8_t v___y_2088_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec_ref(v_config_1824_);
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1825_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v___y_2087_ = _res.v0;
v___y_2088_ = _res.v1;
}
if (v___y_2088_ == 0)
{
lean_object* v___x_2089_; lean_object* v___y_2090_; uint8_t v___y_2091_; 
v___x_2089_ = l_Lean_LocalDecl_toExpr(v_val_1857_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_2087_, v___x_2089_, v___y_2056_, v___y_2057_, v___y_2058_, v___y_2059_);
v___y_2090_ = _res.v0;
v___y_2091_ = _res.v1;
}
if (v___y_2091_ == 0)
{
lean_object* v___y_2092_; uint8_t v___y_2093_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1825_, v___y_2090_, v___y_2057_);
v___y_2092_ = _res.v0;
v___y_2093_ = _res.v1;
}
if (v___y_2093_ == 0)
{
lean_object* v___x_2094_; lean_object* v___x_2096_; 
lean_dec(v___y_2092_);
v___x_2094_ = lean_box(v___x_1835_);
if (v_isShared_2077_ == 0)
{
lean_ctor_set(v___x_2076_, 0, v___x_2094_);
v___x_2096_ = v___x_2076_;
goto v_reusejp_2095_;
}
else
{
lean_object* v_reuseFailAlloc_2100_; 
v_reuseFailAlloc_2100_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2100_, 0, v___x_2094_);
v___x_2096_ = v_reuseFailAlloc_2100_;
goto v_reusejp_2095_;
}
v_reusejp_2095_:
{
lean_object* v___x_2098_; 
if (v_isShared_2068_ == 0)
{
lean_ctor_set(v___x_2067_, 1, v___x_1861_);
lean_ctor_set(v___x_2067_, 0, v___x_2096_);
v___x_2098_ = v___x_2067_;
goto v_reusejp_2097_;
}
else
{
lean_object* v_reuseFailAlloc_2099_; 
v_reuseFailAlloc_2099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2099_, 0, v___x_2096_);
lean_ctor_set(v_reuseFailAlloc_2099_, 1, v___x_1861_);
v___x_2098_ = v_reuseFailAlloc_2099_;
goto v_reusejp_2097_;
}
v_reusejp_2097_:
{
v_a_1842_ = v___x_2098_;
goto v___jp_1841_;
}
}
}
else
{
uint8_t v_tag_2101_; 
lean_del_object(v___x_2076_);
lean_del_object(v___x_2067_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_tag_2101_ = 1;
struct lean_results_1 _res = {v___y_2092_, v_tag_2101_};
return _res;
}
}
else
{
uint8_t v_tag_2102_; 
lean_del_object(v___x_2076_);
lean_del_object(v___x_2067_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2102_ = 1;
struct lean_results_1 _res = {v___y_2090_, v_tag_2102_};
return _res;
}
}
else
{
uint8_t v_tag_2103_; 
lean_del_object(v___x_2076_);
lean_del_object(v___x_2067_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2103_ = 1;
struct lean_results_1 _res = {v___y_2087_, v_tag_2103_};
return _res;
}
}
}
else
{
lean_dec(v___y_2080_);
lean_del_object(v___x_2076_);
lean_del_object(v___x_2067_);
v_isEq_1990_ = v___x_1835_;
v___y_1991_ = v___y_2056_;
v___y_1992_ = v___y_2057_;
v___y_1993_ = v___y_2058_;
v___y_1994_ = v___y_2059_;
goto v___jp_1989_;
}
}
else
{
uint8_t v_tag_2104_; 
lean_dec_ref(v_toConstantVal_2078_);
lean_del_object(v___x_2076_);
lean_dec(v_val_2074_);
lean_del_object(v___x_2067_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2104_ = 1;
struct lean_results_1 _res = {v___y_2080_, v_tag_2104_};
return _res;
}
}
}
else
{
lean_dec(v___y_2072_);
lean_dec(v_val_2071_);
lean_del_object(v___x_2067_);
v_isEq_1990_ = v___x_1835_;
v___y_1991_ = v___y_2056_;
v___y_1992_ = v___y_2057_;
v___y_1993_ = v___y_2058_;
v___y_1994_ = v___y_2059_;
goto v___jp_1989_;
}
}
else
{
uint8_t v_tag_2106_; 
lean_dec(v_val_2071_);
lean_del_object(v___x_2067_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2106_ = 1;
struct lean_results_1 _res = {v___y_2072_, v_tag_2106_};
return _res;
}
}
else
{
lean_dec(v___y_2069_);
lean_del_object(v___x_2067_);
lean_dec(v_snd_2065_);
v_isEq_1990_ = v___x_1835_;
v___y_1991_ = v___y_2056_;
v___y_1992_ = v___y_2057_;
v___y_1993_ = v___y_2058_;
v___y_1994_ = v___y_2059_;
goto v___jp_1989_;
}
}
else
{
uint8_t v_tag_2107_; 
lean_del_object(v___x_2067_);
lean_dec(v_snd_2065_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2107_ = 1;
struct lean_results_1 _res = {v___y_2069_, v_tag_2107_};
return _res;
}
}
}
else
{
lean_dec(v___y_2060_);
v_isEq_1990_ = v___x_1882_;
v___y_1991_ = v___y_2056_;
v___y_1992_ = v___y_2057_;
v___y_1993_ = v___y_2058_;
v___y_1994_ = v___y_2059_;
goto v___jp_1989_;
}
}
else
{
uint8_t v_tag_2109_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2109_ = 1;
struct lean_results_1 _res = {v___y_2060_, v_tag_2109_};
return _res;
}
}
v___jp_2110_:
{
lean_object* v___y_2115_; uint8_t v___y_2116_; 
lean_inc_ref(v___x_1883_);
{
struct lean_results_1 _res = l_Lean_refutableHasNotBit_x3f(v___x_1883_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v___y_2115_ = _res.v0;
v___y_2116_ = _res.v1;
}
if (v___y_2116_ == 0)
{
if (lean_obj_tag(v___y_2115_) == 1)
{
lean_object* v_val_2117_; lean_object* v___x_2119_; uint8_t v_isShared_2120_; uint8_t v_isSharedCheck_2136_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec_ref(v_config_1824_);
v_val_2117_ = lean_ctor_get(v___y_2115_, 0);
v_isSharedCheck_2136_ = !lean_is_exclusive(v___y_2115_);
if (v_isSharedCheck_2136_ == 0)
{
v___x_2119_ = v___y_2115_;
v_isShared_2120_ = v_isSharedCheck_2136_;
goto v_resetjp_2118_;
}
else
{
lean_inc(v_val_2117_);
lean_dec(v___y_2115_);
v___x_2119_ = lean_box(0);
v_isShared_2120_ = v_isSharedCheck_2136_;
goto v_resetjp_2118_;
}
v_resetjp_2118_:
{
lean_object* v___y_2121_; uint8_t v___y_2122_; 
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1825_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v___y_2121_ = _res.v0;
v___y_2122_ = _res.v1;
}
if (v___y_2122_ == 0)
{
lean_object* v___x_2123_; lean_object* v___y_2124_; uint8_t v___y_2125_; 
v___x_2123_ = l_Lean_LocalDecl_toExpr(v_val_1857_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2121_, v_val_2117_, v___x_2123_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v___y_2124_ = _res.v0;
v___y_2125_ = _res.v1;
}
if (v___y_2125_ == 0)
{
lean_object* v___y_2126_; uint8_t v___y_2127_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1825_, v___y_2124_, v___y_2112_);
v___y_2126_ = _res.v0;
v___y_2127_ = _res.v1;
}
if (v___y_2127_ == 0)
{
lean_object* v___x_2128_; lean_object* v___x_2130_; 
lean_dec(v___y_2126_);
v___x_2128_ = lean_box(v___x_1835_);
if (v_isShared_2120_ == 0)
{
lean_ctor_set(v___x_2119_, 0, v___x_2128_);
v___x_2130_ = v___x_2119_;
goto v_reusejp_2129_;
}
else
{
lean_object* v_reuseFailAlloc_2132_; 
v_reuseFailAlloc_2132_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2132_, 0, v___x_2128_);
v___x_2130_ = v_reuseFailAlloc_2132_;
goto v_reusejp_2129_;
}
v_reusejp_2129_:
{
lean_object* v___x_2131_; 
v___x_2131_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2131_, 0, v___x_2130_);
lean_ctor_set(v___x_2131_, 1, v___x_1861_);
v_a_1842_ = v___x_2131_;
goto v___jp_1841_;
}
}
else
{
uint8_t v_tag_2133_; 
lean_del_object(v___x_2119_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_tag_2133_ = 1;
struct lean_results_1 _res = {v___y_2126_, v_tag_2133_};
return _res;
}
}
else
{
uint8_t v_tag_2134_; 
lean_del_object(v___x_2119_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2134_ = 1;
struct lean_results_1 _res = {v___y_2124_, v_tag_2134_};
return _res;
}
}
else
{
uint8_t v_tag_2135_; 
lean_del_object(v___x_2119_);
lean_dec(v_val_2117_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2135_ = 1;
struct lean_results_1 _res = {v___y_2121_, v_tag_2135_};
return _res;
}
}
}
else
{
lean_object* v___y_2137_; uint8_t v___y_2138_; 
lean_dec(v___y_2115_);
lean_inc_ref(v___x_1883_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNe_x3f(v___x_1883_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v___y_2137_ = _res.v0;
v___y_2138_ = _res.v1;
}
if (v___y_2138_ == 0)
{
if (lean_obj_tag(v___y_2137_) == 1)
{
lean_object* v_val_2139_; lean_object* v___x_2141_; uint8_t v_isShared_2142_; uint8_t v_isSharedCheck_2174_; 
v_val_2139_ = lean_ctor_get(v___y_2137_, 0);
v_isSharedCheck_2174_ = !lean_is_exclusive(v___y_2137_);
if (v_isSharedCheck_2174_ == 0)
{
v___x_2141_ = v___y_2137_;
v_isShared_2142_ = v_isSharedCheck_2174_;
goto v_resetjp_2140_;
}
else
{
lean_inc(v_val_2139_);
lean_dec(v___y_2137_);
v___x_2141_ = lean_box(0);
v_isShared_2142_ = v_isSharedCheck_2174_;
goto v_resetjp_2140_;
}
v_resetjp_2140_:
{
lean_object* v_snd_2143_; lean_object* v_fst_2144_; lean_object* v_snd_2145_; lean_object* v___x_2147_; uint8_t v_isShared_2148_; uint8_t v_isSharedCheck_2173_; 
v_snd_2143_ = lean_ctor_get(v_val_2139_, 1);
lean_inc(v_snd_2143_);
lean_dec(v_val_2139_);
v_fst_2144_ = lean_ctor_get(v_snd_2143_, 0);
v_snd_2145_ = lean_ctor_get(v_snd_2143_, 1);
v_isSharedCheck_2173_ = !lean_is_exclusive(v_snd_2143_);
if (v_isSharedCheck_2173_ == 0)
{
v___x_2147_ = v_snd_2143_;
v_isShared_2148_ = v_isSharedCheck_2173_;
goto v_resetjp_2146_;
}
else
{
lean_inc(v_snd_2145_);
lean_inc(v_fst_2144_);
lean_dec(v_snd_2143_);
v___x_2147_ = lean_box(0);
v_isShared_2148_ = v_isSharedCheck_2173_;
goto v_resetjp_2146_;
}
v_resetjp_2146_:
{
lean_object* v___y_2149_; uint8_t v___y_2150_; 
lean_inc(v_fst_2144_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_2144_, v_snd_2145_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v___y_2149_ = _res.v0;
v___y_2150_ = _res.v1;
}
if (v___y_2150_ == 0)
{
uint8_t v___x_2151_; 
v___x_2151_ = lean_unbox(v___y_2149_);
lean_dec(v___y_2149_);
if (v___x_2151_ == 0)
{
lean_del_object(v___x_2147_);
lean_dec(v_fst_2144_);
lean_del_object(v___x_2141_);
v___y_2056_ = v___y_2111_;
v___y_2057_ = v___y_2112_;
v___y_2058_ = v___y_2113_;
v___y_2059_ = v___y_2114_;
goto v___jp_2055_;
}
else
{
lean_object* v___y_2152_; uint8_t v___y_2153_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec_ref(v_config_1824_);
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1825_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v___y_2152_ = _res.v0;
v___y_2153_ = _res.v1;
}
if (v___y_2153_ == 0)
{
lean_object* v___y_2154_; uint8_t v___y_2155_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_fst_2144_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v___y_2154_ = _res.v0;
v___y_2155_ = _res.v1;
}
if (v___y_2155_ == 0)
{
lean_object* v___x_2156_; lean_object* v___y_2157_; uint8_t v___y_2158_; 
v___x_2156_ = l_Lean_LocalDecl_toExpr(v_val_1857_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2152_, v___y_2154_, v___x_2156_, v___y_2111_, v___y_2112_, v___y_2113_, v___y_2114_);
v___y_2157_ = _res.v0;
v___y_2158_ = _res.v1;
}
if (v___y_2158_ == 0)
{
lean_object* v___y_2159_; uint8_t v___y_2160_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1825_, v___y_2157_, v___y_2112_);
v___y_2159_ = _res.v0;
v___y_2160_ = _res.v1;
}
if (v___y_2160_ == 0)
{
lean_object* v___x_2161_; lean_object* v___x_2163_; 
lean_dec(v___y_2159_);
v___x_2161_ = lean_box(v___x_1835_);
if (v_isShared_2142_ == 0)
{
lean_ctor_set(v___x_2141_, 0, v___x_2161_);
v___x_2163_ = v___x_2141_;
goto v_reusejp_2162_;
}
else
{
lean_object* v_reuseFailAlloc_2167_; 
v_reuseFailAlloc_2167_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2167_, 0, v___x_2161_);
v___x_2163_ = v_reuseFailAlloc_2167_;
goto v_reusejp_2162_;
}
v_reusejp_2162_:
{
lean_object* v___x_2165_; 
if (v_isShared_2148_ == 0)
{
lean_ctor_set(v___x_2147_, 1, v___x_1861_);
lean_ctor_set(v___x_2147_, 0, v___x_2163_);
v___x_2165_ = v___x_2147_;
goto v_reusejp_2164_;
}
else
{
lean_object* v_reuseFailAlloc_2166_; 
v_reuseFailAlloc_2166_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2166_, 0, v___x_2163_);
lean_ctor_set(v_reuseFailAlloc_2166_, 1, v___x_1861_);
v___x_2165_ = v_reuseFailAlloc_2166_;
goto v_reusejp_2164_;
}
v_reusejp_2164_:
{
v_a_1842_ = v___x_2165_;
goto v___jp_1841_;
}
}
}
else
{
uint8_t v_tag_2168_; 
lean_del_object(v___x_2147_);
lean_del_object(v___x_2141_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_tag_2168_ = 1;
struct lean_results_1 _res = {v___y_2159_, v_tag_2168_};
return _res;
}
}
else
{
uint8_t v_tag_2169_; 
lean_del_object(v___x_2147_);
lean_del_object(v___x_2141_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2169_ = 1;
struct lean_results_1 _res = {v___y_2157_, v_tag_2169_};
return _res;
}
}
else
{
uint8_t v_tag_2170_; 
lean_dec(v___y_2152_);
lean_del_object(v___x_2147_);
lean_del_object(v___x_2141_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2170_ = 1;
struct lean_results_1 _res = {v___y_2154_, v_tag_2170_};
return _res;
}
}
else
{
uint8_t v_tag_2171_; 
lean_del_object(v___x_2147_);
lean_dec(v_fst_2144_);
lean_del_object(v___x_2141_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
v_tag_2171_ = 1;
struct lean_results_1 _res = {v___y_2152_, v_tag_2171_};
return _res;
}
}
}
else
{
uint8_t v_tag_2172_; 
lean_del_object(v___x_2147_);
lean_dec(v_fst_2144_);
lean_del_object(v___x_2141_);
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2172_ = 1;
struct lean_results_1 _res = {v___y_2149_, v_tag_2172_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_2137_);
v___y_2056_ = v___y_2111_;
v___y_2057_ = v___y_2112_;
v___y_2058_ = v___y_2113_;
v___y_2059_ = v___y_2114_;
goto v___jp_2055_;
}
}
else
{
uint8_t v_tag_2175_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2175_ = 1;
struct lean_results_1 _res = {v___y_2137_, v_tag_2175_};
return _res;
}
}
}
else
{
uint8_t v_tag_2176_; 
lean_dec_ref(v___x_1883_);
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_2176_ = 1;
struct lean_results_1 _res = {v___y_2115_, v_tag_2176_};
return _res;
}
}
}
else
{
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_a_1850_ = v___x_1862_;
goto v___jp_1849_;
}
v___jp_1863_:
{
uint8_t v_emptyType_1870_; 
v_emptyType_1870_ = lean_ctor_get_uint8(v_config_1824_, sizeof(void*)*1 + 1);
if (v_emptyType_1870_ == 0)
{
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_a_1850_ = v___x_1862_;
goto v___jp_1849_;
}
else
{
if (v___y_1865_ == 0)
{
if (v___y_1864_ == 0)
{
lean_object* v_searchFuel_1871_; lean_object* v___x_1872_; lean_object* v___y_1873_; uint8_t v___y_1874_; 
v_searchFuel_1871_ = lean_ctor_get(v_config_1824_, 0);
v___x_1872_ = l_Lean_LocalDecl_fvarId(v_val_1857_);
lean_dec(v_val_1857_);
lean_inc(v_searchFuel_1871_);
lean_inc(v_mvarId_1825_);
{
struct lean_results_1 _res = l_Lean_Meta_elimEmptyInductive(v_mvarId_1825_, v___x_1872_, v_searchFuel_1871_, v___y_1866_, v___y_1867_, v___y_1868_, v___y_1869_);
v___y_1873_ = _res.v0;
v___y_1874_ = _res.v1;
}
if (v___y_1874_ == 0)
{
uint8_t v___x_1875_; 
v___x_1875_ = lean_unbox(v___y_1873_);
lean_dec(v___y_1873_);
if (v___x_1875_ == 0)
{
lean_del_object(v___x_1859_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_a_1850_ = v___x_1862_;
goto v___jp_1849_;
}
else
{
lean_object* v___x_1876_; lean_object* v___x_1878_; 
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v___x_1876_ = lean_box(v___x_1835_);
if (v_isShared_1860_ == 0)
{
lean_ctor_set(v___x_1859_, 0, v___x_1876_);
v___x_1878_ = v___x_1859_;
goto v_reusejp_1877_;
}
else
{
lean_object* v_reuseFailAlloc_1880_; 
v_reuseFailAlloc_1880_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1880_, 0, v___x_1876_);
v___x_1878_ = v_reuseFailAlloc_1880_;
goto v_reusejp_1877_;
}
v_reusejp_1877_:
{
lean_object* v___x_1879_; 
v___x_1879_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1879_, 0, v___x_1878_);
lean_ctor_set(v___x_1879_, 1, v___x_1861_);
v_a_1842_ = v___x_1879_;
goto v___jp_1841_;
}
}
}
else
{
uint8_t v_tag_1881_; 
lean_del_object(v___x_1859_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
lean_dec(v_mvarId_1825_);
lean_dec_ref(v_config_1824_);
v_tag_1881_ = 1;
struct lean_results_1 _res = {v___y_1873_, v_tag_1881_};
return _res;
}
}
else
{
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_a_1850_ = v___x_1862_;
goto v___jp_1849_;
}
}
else
{
lean_del_object(v___x_1859_);
lean_dec(v_val_1857_);
lean_del_object(v___x_1839_);
lean_dec(v_snd_1837_);
v_a_1850_ = v___x_1862_;
goto v___jp_1849_;
}
}
}
}
}
else
{
lean_del_object(v___x_1839_);
v_a_1850_ = v_snd_1837_;
goto v___jp_1849_;
}
v___jp_1841_:
{
lean_object* v___x_1843_; lean_object* v___x_1845_; 
v___x_1843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1843_, 0, v_a_1842_);
if (v_isShared_1840_ == 0)
{
lean_ctor_set(v___x_1839_, 0, v___x_1843_);
v___x_1845_ = v___x_1839_;
goto v_reusejp_1844_;
}
else
{
lean_object* v_reuseFailAlloc_1847_; 
v_reuseFailAlloc_1847_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1847_, 0, v___x_1843_);
lean_ctor_set(v_reuseFailAlloc_1847_, 1, v_snd_1837_);
v___x_1845_ = v_reuseFailAlloc_1847_;
goto v_reusejp_1844_;
}
v_reusejp_1844_:
{
uint8_t v_tag_1846_; 
v_tag_1846_ = 0;
struct lean_results_1 _res = {v___x_1845_, v_tag_1846_};
return _res;
}
}
v___jp_1849_:
{
lean_object* v___x_1851_; size_t v___x_1852_; size_t v___x_1853_; 
v___x_1851_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1851_, 0, v___x_1848_);
lean_ctor_set(v___x_1851_, 1, v_a_1850_);
v___x_1852_ = ((size_t)1ULL);
v___x_1853_ = lean_usize_add(v_i_1828_, v___x_1852_);
v_i_1828_ = v___x_1853_;
v_b_1829_ = v___x_1851_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___boxed(lean_object* v_config_2209_, lean_object* v_mvarId_2210_, lean_object* v_as_2211_, lean_object* v_sz_2212_, lean_object* v_i_2213_, lean_object* v_b_2214_, lean_object* v___y_2215_, lean_object* v___y_2216_, lean_object* v___y_2217_, lean_object* v___y_2218_, lean_object* v___y_2219_){
_start:
{
size_t v_sz_boxed_2220_; size_t v_i_boxed_2221_; lean_object* v_res_2222_; 
v_sz_boxed_2220_ = lean_unbox_usize(v_sz_2212_);
lean_dec(v_sz_2212_);
v_i_boxed_2221_ = lean_unbox_usize(v_i_2213_);
lean_dec(v_i_2213_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7(v_config_2209_, v_mvarId_2210_, v_as_2211_, v_sz_boxed_2220_, v_i_boxed_2221_, v_b_2214_, v___y_2215_, v___y_2216_, v___y_2217_, v___y_2218_);
v_res_2222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2222_, 0, _res.v0);
}
lean_dec(v___y_2218_);
lean_dec_ref(v___y_2217_);
lean_dec(v___y_2216_);
lean_dec_ref(v___y_2215_);
lean_dec_ref(v_as_2211_);
return v_res_2222_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3(lean_object* v_config_2223_, lean_object* v_mvarId_2224_, lean_object* v_as_2225_, size_t v_sz_2226_, size_t v_i_2227_, lean_object* v_b_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_){
_start:
{
uint8_t v___x_2234_; 
v___x_2234_ = lean_usize_dec_lt(v_i_2227_, v_sz_2226_);
if (v___x_2234_ == 0)
{
uint8_t v_tag_2235_; 
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2235_ = 0;
struct lean_results_1 _res = {v_b_2228_, v_tag_2235_};
return _res;
}
else
{
lean_object* v_snd_2236_; lean_object* v___x_2238_; uint8_t v_isShared_2239_; uint8_t v_isSharedCheck_2606_; 
v_snd_2236_ = lean_ctor_get(v_b_2228_, 1);
v_isSharedCheck_2606_ = !lean_is_exclusive(v_b_2228_);
if (v_isSharedCheck_2606_ == 0)
{
lean_object* v_unused_2607_; 
v_unused_2607_ = lean_ctor_get(v_b_2228_, 0);
lean_dec(v_unused_2607_);
v___x_2238_ = v_b_2228_;
v_isShared_2239_ = v_isSharedCheck_2606_;
goto v_resetjp_2237_;
}
else
{
lean_inc(v_snd_2236_);
lean_dec(v_b_2228_);
v___x_2238_ = lean_box(0);
v_isShared_2239_ = v_isSharedCheck_2606_;
goto v_resetjp_2237_;
}
v_resetjp_2237_:
{
lean_object* v_a_2241_; lean_object* v___x_2247_; lean_object* v_a_2249_; lean_object* v_a_2255_; 
v___x_2247_ = lean_box(0);
v_a_2255_ = lean_array_uget(v_as_2225_, v_i_2227_);
if (!lean_is_scalar(v_a_2255_))
{
lean_object* v_val_2256_; lean_object* v___x_2258_; uint8_t v_isShared_2259_; uint8_t v_isSharedCheck_2605_; 
v_val_2256_ = lean_ctor_get(v_a_2255_, 0);
v_isSharedCheck_2605_ = !lean_is_exclusive(v_a_2255_);
if (v_isSharedCheck_2605_ == 0)
{
v___x_2258_ = v_a_2255_;
v_isShared_2259_ = v_isSharedCheck_2605_;
goto v_resetjp_2257_;
}
else
{
lean_inc(v_val_2256_);
lean_dec(v_a_2255_);
v___x_2258_ = lean_box(0);
v_isShared_2259_ = v_isSharedCheck_2605_;
goto v_resetjp_2257_;
}
v_resetjp_2257_:
{
lean_object* v___x_2260_; lean_object* v___x_2261_; uint8_t v___y_2263_; uint8_t v___y_2264_; lean_object* v___y_2265_; lean_object* v___y_2266_; lean_object* v___y_2267_; lean_object* v___y_2268_; uint8_t v___x_2281_; 
v___x_2260_ = lean_box(0);
v___x_2261_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__0));
v___x_2281_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2256_);
if (v___x_2281_ == 0)
{
lean_object* v___x_2282_; uint8_t v___y_2284_; uint8_t v___y_2285_; lean_object* v___y_2286_; lean_object* v___y_2287_; lean_object* v___y_2288_; lean_object* v___y_2289_; lean_object* v___y_2300_; lean_object* v___y_2301_; uint8_t v___y_2302_; uint8_t v___y_2303_; lean_object* v___y_2304_; lean_object* v___y_2305_; lean_object* v_a_2306_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; lean_object* v___y_2315_; uint8_t v___y_2316_; uint8_t v___y_2317_; lean_object* v___y_2318_; lean_object* v___y_2319_; lean_object* v___y_2320_; lean_object* v___y_2334_; lean_object* v___y_2335_; uint8_t v___y_2336_; lean_object* v___y_2337_; uint8_t v___y_2338_; lean_object* v___y_2339_; lean_object* v___y_2340_; lean_object* v___y_2341_; uint8_t v___y_2354_; uint8_t v_isHEq_2355_; lean_object* v___y_2356_; lean_object* v___y_2357_; lean_object* v___y_2358_; lean_object* v___y_2359_; uint8_t v_isEq_2389_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; lean_object* v___y_2455_; lean_object* v___y_2456_; lean_object* v___y_2457_; lean_object* v___y_2458_; lean_object* v___y_2510_; lean_object* v___y_2511_; lean_object* v___y_2512_; lean_object* v___y_2513_; lean_object* v___y_2576_; uint8_t v___y_2577_; 
v___x_2282_ = l_Lean_LocalDecl_type(v_val_2256_);
lean_inc_ref(v___x_2282_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNot_x3f(v___x_2282_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
v___y_2576_ = _res.v0;
v___y_2577_ = _res.v1;
}
if (v___y_2577_ == 0)
{
if (lean_obj_tag(v___y_2576_) == 1)
{
lean_object* v_val_2578_; lean_object* v___y_2579_; uint8_t v___y_2580_; 
v_val_2578_ = lean_ctor_get(v___y_2576_, 0);
lean_inc(v_val_2578_);
lean_dec_ref_known(v___y_2576_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_findLocalDeclWithType_x3f(v_val_2578_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
v___y_2579_ = _res.v0;
v___y_2580_ = _res.v1;
}
if (v___y_2580_ == 0)
{
if (lean_obj_tag(v___y_2579_) == 1)
{
lean_object* v_val_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2602_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec_ref(v_config_2223_);
v_val_2581_ = lean_ctor_get(v___y_2579_, 0);
v_isSharedCheck_2602_ = !lean_is_exclusive(v___y_2579_);
if (v_isSharedCheck_2602_ == 0)
{
v___x_2583_ = v___y_2579_;
v_isShared_2584_ = v_isSharedCheck_2602_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_val_2581_);
lean_dec(v___y_2579_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2602_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v___y_2585_; uint8_t v___y_2586_; 
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2224_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
v___y_2585_ = _res.v0;
v___y_2586_ = _res.v1;
}
if (v___y_2586_ == 0)
{
lean_object* v___x_2587_; lean_object* v___x_2588_; lean_object* v___x_2589_; lean_object* v___y_2590_; uint8_t v___y_2591_; 
v___x_2587_ = l_Lean_LocalDecl_toExpr(v_val_2256_);
v___x_2588_ = l_Lean_mkFVar(v_val_2581_);
v___x_2589_ = l_Lean_Expr_app___override(v___x_2587_, v___x_2588_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v___y_2585_, v___x_2589_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
v___y_2590_ = _res.v0;
v___y_2591_ = _res.v1;
}
if (v___y_2591_ == 0)
{
lean_object* v___y_2592_; uint8_t v___y_2593_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2224_, v___y_2590_, v___y_2230_);
v___y_2592_ = _res.v0;
v___y_2593_ = _res.v1;
}
if (v___y_2593_ == 0)
{
lean_object* v___x_2594_; lean_object* v___x_2596_; 
lean_dec(v___y_2592_);
v___x_2594_ = lean_box(v___x_2234_);
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 0, v___x_2594_);
v___x_2596_ = v___x_2583_;
goto v_reusejp_2595_;
}
else
{
lean_object* v_reuseFailAlloc_2598_; 
v_reuseFailAlloc_2598_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2598_, 0, v___x_2594_);
v___x_2596_ = v_reuseFailAlloc_2598_;
goto v_reusejp_2595_;
}
v_reusejp_2595_:
{
lean_object* v___x_2597_; 
v___x_2597_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2597_, 0, v___x_2596_);
lean_ctor_set(v___x_2597_, 1, v___x_2260_);
v_a_2241_ = v___x_2597_;
goto v___jp_2240_;
}
}
else
{
uint8_t v_tag_2599_; 
lean_del_object(v___x_2583_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_tag_2599_ = 1;
struct lean_results_1 _res = {v___y_2592_, v_tag_2599_};
return _res;
}
}
else
{
uint8_t v_tag_2600_; 
lean_del_object(v___x_2583_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2600_ = 1;
struct lean_results_1 _res = {v___y_2590_, v_tag_2600_};
return _res;
}
}
else
{
uint8_t v_tag_2601_; 
lean_del_object(v___x_2583_);
lean_dec(v_val_2581_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2601_ = 1;
struct lean_results_1 _res = {v___y_2585_, v_tag_2601_};
return _res;
}
}
}
else
{
lean_dec(v___y_2579_);
v___y_2510_ = v___y_2229_;
v___y_2511_ = v___y_2230_;
v___y_2512_ = v___y_2231_;
v___y_2513_ = v___y_2232_;
goto v___jp_2509_;
}
}
else
{
uint8_t v_tag_2603_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2603_ = 1;
struct lean_results_1 _res = {v___y_2579_, v_tag_2603_};
return _res;
}
}
else
{
lean_dec(v___y_2576_);
v___y_2510_ = v___y_2229_;
v___y_2511_ = v___y_2230_;
v___y_2512_ = v___y_2231_;
v___y_2513_ = v___y_2232_;
goto v___jp_2509_;
}
}
else
{
uint8_t v_tag_2604_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2604_ = 1;
struct lean_results_1 _res = {v___y_2576_, v_tag_2604_};
return _res;
}
v___jp_2283_:
{
uint8_t v_genDiseq_2290_; 
v_genDiseq_2290_ = lean_ctor_get_uint8(v_config_2223_, sizeof(void*)*1 + 2);
if (v_genDiseq_2290_ == 0)
{
lean_dec_ref(v___x_2282_);
v___y_2263_ = v___y_2284_;
v___y_2264_ = v___y_2285_;
v___y_2265_ = v___y_2286_;
v___y_2266_ = v___y_2287_;
v___y_2267_ = v___y_2288_;
v___y_2268_ = v___y_2289_;
goto v___jp_2262_;
}
else
{
uint8_t v___x_2291_; 
v___x_2291_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___x_2282_);
lean_dec_ref(v___x_2282_);
if (v___x_2291_ == 0)
{
v___y_2263_ = v___y_2284_;
v___y_2264_ = v___y_2285_;
v___y_2265_ = v___y_2286_;
v___y_2266_ = v___y_2287_;
v___y_2267_ = v___y_2288_;
v___y_2268_ = v___y_2289_;
goto v___jp_2262_;
}
else
{
lean_object* v___y_2292_; uint8_t v___y_2293_; 
lean_inc(v_val_2256_);
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_Meta_processGenDiseq(v_mvarId_2224_, v_val_2256_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_);
v___y_2292_ = _res.v0;
v___y_2293_ = _res.v1;
}
if (v___y_2293_ == 0)
{
uint8_t v___x_2294_; 
v___x_2294_ = lean_unbox(v___y_2292_);
lean_dec(v___y_2292_);
if (v___x_2294_ == 0)
{
v___y_2263_ = v___y_2284_;
v___y_2264_ = v___y_2285_;
v___y_2265_ = v___y_2286_;
v___y_2266_ = v___y_2287_;
v___y_2267_ = v___y_2288_;
v___y_2268_ = v___y_2289_;
goto v___jp_2262_;
}
else
{
lean_object* v___x_2295_; lean_object* v___x_2296_; lean_object* v___x_2297_; 
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v___x_2295_ = lean_box(v___x_2234_);
v___x_2296_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2296_, 0, v___x_2295_);
v___x_2297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2297_, 0, v___x_2296_);
lean_ctor_set(v___x_2297_, 1, v___x_2260_);
v_a_2241_ = v___x_2297_;
goto v___jp_2240_;
}
}
else
{
uint8_t v_tag_2298_; 
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2298_ = 1;
struct lean_results_1 _res = {v___y_2292_, v_tag_2298_};
return _res;
}
}
}
}
v___jp_2299_:
{
uint8_t v___x_2307_; 
v___x_2307_ = l_Lean_Exception_isInterrupt(v_a_2306_);
if (v___x_2307_ == 0)
{
uint8_t v___x_2308_; 
lean_inc_ref(v_a_2306_);
v___x_2308_ = l_Lean_Exception_isRuntime(v_a_2306_);
if (v___x_2308_ == 0)
{
lean_dec_ref(v_a_2306_);
v___y_2284_ = v___y_2302_;
v___y_2285_ = v___y_2303_;
v___y_2286_ = v___y_2305_;
v___y_2287_ = v___y_2304_;
v___y_2288_ = v___y_2301_;
v___y_2289_ = v___y_2300_;
goto v___jp_2283_;
}
else
{
uint8_t v_tag_2309_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2309_ = 1;
struct lean_results_1 _res = {v_a_2306_, v_tag_2309_};
return _res;
}
}
else
{
uint8_t v_tag_2310_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2310_ = 1;
struct lean_results_1 _res = {v_a_2306_, v_tag_2310_};
return _res;
}
}
v___jp_2311_:
{
lean_object* v___x_2321_; lean_object* v___x_2322_; lean_object* v___y_2323_; uint8_t v___y_2324_; 
v___x_2321_ = lean_array_push(v___y_2320_, v___y_2314_);
lean_inc_ref(v___y_2313_);
v___x_2322_ = l_Lean_mkAppN(v___y_2313_, v___x_2321_);
lean_dec_ref(v___x_2321_);
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2224_, v___y_2319_, v___y_2318_, v___y_2315_, v___y_2312_);
v___y_2323_ = _res.v0;
v___y_2324_ = _res.v1;
}
if (v___y_2324_ == 0)
{
lean_object* v___x_2325_; lean_object* v___y_2326_; uint8_t v___y_2327_; 
lean_inc(v_val_2256_);
v___x_2325_ = l_Lean_LocalDecl_toExpr(v_val_2256_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2323_, v___x_2325_, v___x_2322_, v___y_2319_, v___y_2318_, v___y_2315_, v___y_2312_);
v___y_2326_ = _res.v0;
v___y_2327_ = _res.v1;
}
if (v___y_2327_ == 0)
{
lean_object* v___y_2328_; uint8_t v___y_2329_; 
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2224_, v___y_2326_, v___y_2318_);
v___y_2328_ = _res.v0;
v___y_2329_ = _res.v1;
}
if (v___y_2329_ == 0)
{
lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___x_2332_; 
lean_dec(v___y_2328_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v___x_2330_ = lean_box(v___x_2234_);
v___x_2331_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2331_, 0, v___x_2330_);
v___x_2332_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2332_, 0, v___x_2331_);
lean_ctor_set(v___x_2332_, 1, v___x_2260_);
v_a_2241_ = v___x_2332_;
goto v___jp_2240_;
}
else
{
v___y_2300_ = v___y_2312_;
v___y_2301_ = v___y_2315_;
v___y_2302_ = v___y_2316_;
v___y_2303_ = v___y_2317_;
v___y_2304_ = v___y_2318_;
v___y_2305_ = v___y_2319_;
v_a_2306_ = v___y_2328_;
goto v___jp_2299_;
}
}
else
{
v___y_2300_ = v___y_2312_;
v___y_2301_ = v___y_2315_;
v___y_2302_ = v___y_2316_;
v___y_2303_ = v___y_2317_;
v___y_2304_ = v___y_2318_;
v___y_2305_ = v___y_2319_;
v_a_2306_ = v___y_2326_;
goto v___jp_2299_;
}
}
else
{
lean_dec_ref(v___x_2322_);
v___y_2300_ = v___y_2312_;
v___y_2301_ = v___y_2315_;
v___y_2302_ = v___y_2316_;
v___y_2303_ = v___y_2317_;
v___y_2304_ = v___y_2318_;
v___y_2305_ = v___y_2319_;
v_a_2306_ = v___y_2323_;
goto v___jp_2299_;
}
}
v___jp_2333_:
{
if (lean_ptr_tag(v___y_2341_) == 0)
{
lean_object* v_a_2342_; lean_object* v___x_2343_; uint8_t v___x_2344_; 
v_a_2342_ = lean_ctor_get(v___y_2341_, 0);
lean_inc(v_a_2342_);
lean_dec_ref_known(v___y_2341_, 1);
v___x_2343_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3));
v___x_2344_ = l_Lean_Expr_isConstOf(v_a_2342_, v___x_2343_);
lean_dec(v_a_2342_);
if (v___x_2344_ == 0)
{
lean_dec_ref(v___y_2337_);
v___y_2284_ = v___y_2336_;
v___y_2285_ = v___y_2338_;
v___y_2286_ = v___y_2340_;
v___y_2287_ = v___y_2339_;
v___y_2288_ = v___y_2335_;
v___y_2289_ = v___y_2334_;
goto v___jp_2283_;
}
else
{
lean_object* v___y_2345_; uint8_t v___y_2346_; 
lean_inc_ref(v___y_2337_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___y_2337_, v___y_2340_, v___y_2339_, v___y_2335_, v___y_2334_);
v___y_2345_ = _res.v0;
v___y_2346_ = _res.v1;
}
if (v___y_2346_ == 0)
{
lean_object* v___x_2347_; uint8_t v___x_2348_; 
v___x_2347_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6);
v___x_2348_ = l_Lean_Expr_isApp(v___y_2337_);
if (v___x_2348_ == 0)
{
lean_object* v___x_2349_; 
lean_dec_ref(v___y_2337_);
v___x_2349_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7));
v___y_2312_ = v___y_2334_;
v___y_2313_ = v___x_2347_;
v___y_2314_ = v___y_2345_;
v___y_2315_ = v___y_2335_;
v___y_2316_ = v___y_2336_;
v___y_2317_ = v___y_2338_;
v___y_2318_ = v___y_2339_;
v___y_2319_ = v___y_2340_;
v___y_2320_ = v___x_2349_;
goto v___jp_2311_;
}
else
{
lean_object* v___x_2350_; lean_object* v___x_2351_; 
v___x_2350_ = l_Lean_Expr_getAppNumArgs(v___y_2337_);
v___x_2351_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2350_, v___y_2337_);
lean_dec_ref(v___y_2337_);
lean_dec(v___x_2350_);
v___y_2312_ = v___y_2334_;
v___y_2313_ = v___x_2347_;
v___y_2314_ = v___y_2345_;
v___y_2315_ = v___y_2335_;
v___y_2316_ = v___y_2336_;
v___y_2317_ = v___y_2338_;
v___y_2318_ = v___y_2339_;
v___y_2319_ = v___y_2340_;
v___y_2320_ = v___x_2351_;
goto v___jp_2311_;
}
}
else
{
lean_dec_ref(v___y_2337_);
v___y_2300_ = v___y_2334_;
v___y_2301_ = v___y_2335_;
v___y_2302_ = v___y_2336_;
v___y_2303_ = v___y_2338_;
v___y_2304_ = v___y_2339_;
v___y_2305_ = v___y_2340_;
v_a_2306_ = v___y_2345_;
goto v___jp_2299_;
}
}
}
else
{
lean_object* v_a_2352_; 
lean_dec_ref(v___y_2337_);
v_a_2352_ = lean_ctor_get(v___y_2341_, 0);
lean_inc(v_a_2352_);
lean_dec_ref_known(v___y_2341_, 1);
v___y_2300_ = v___y_2334_;
v___y_2301_ = v___y_2335_;
v___y_2302_ = v___y_2336_;
v___y_2303_ = v___y_2338_;
v___y_2304_ = v___y_2339_;
v___y_2305_ = v___y_2340_;
v_a_2306_ = v_a_2352_;
goto v___jp_2299_;
}
}
v___jp_2353_:
{
uint8_t v_useDecide_2360_; 
v_useDecide_2360_ = lean_ctor_get_uint8(v_config_2223_, sizeof(void*)*1);
if (v_useDecide_2360_ == 0)
{
v___y_2284_ = v_isHEq_2355_;
v___y_2285_ = v___y_2354_;
v___y_2286_ = v___y_2356_;
v___y_2287_ = v___y_2357_;
v___y_2288_ = v___y_2358_;
v___y_2289_ = v___y_2359_;
goto v___jp_2283_;
}
else
{
uint8_t v___x_2361_; 
v___x_2361_ = l_Lean_Expr_hasFVar(v___x_2282_);
if (v___x_2361_ == 0)
{
lean_object* v___y_2362_; uint8_t v___y_2363_; 
lean_inc_ref(v___x_2282_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_2282_, v___y_2357_);
v___y_2362_ = _res.v0;
v___y_2363_ = _res.v1;
}
if (v___y_2363_ == 0)
{
uint8_t v___x_2364_; 
v___x_2364_ = l_Lean_Expr_hasMVar(v___y_2362_);
if (v___x_2364_ == 0)
{
uint8_t v___x_2365_; 
v___x_2365_ = l_Lean_Expr_hasFVar(v___y_2362_);
lean_dec(v___y_2362_);
if (v___x_2365_ == 0)
{
lean_object* v___y_2366_; uint8_t v___y_2367_; 
lean_inc_ref(v___x_2282_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecide(v___x_2282_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_);
v___y_2366_ = _res.v0;
v___y_2367_ = _res.v1;
}
if (v___y_2367_ == 0)
{
lean_object* v___x_2368_; uint8_t v_transparency_2369_; uint8_t v___x_2370_; uint8_t v___x_2371_; 
v___x_2368_ = l_Lean_Meta_Context_config(v___y_2356_);
v_transparency_2369_ = lean_ctor_get_uint8(v___x_2368_, 9);
lean_dec_ref(v___x_2368_);
v___x_2370_ = 1;
v___x_2371_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2369_, v___x_2370_);
if (v___x_2371_ == 0)
{
lean_object* v_keyedConfig_2372_; uint8_t v_trackZetaDelta_2373_; lean_object* v_zetaDeltaSet_2374_; lean_object* v_lctx_2375_; lean_object* v_localInstances_2376_; lean_object* v_defEqCtx_x3f_2377_; lean_object* v_synthPendingDepth_2378_; lean_object* v_customCanUnfoldPredicate_x3f_2379_; uint8_t v_univApprox_2380_; uint8_t v_inTypeClassResolution_2381_; uint8_t v_cacheInferType_2382_; lean_object* v___x_2383_; lean_object* v___x_2384_; lean_object* v___x_2385_; 
v_keyedConfig_2372_ = lean_ctor_get(v___y_2356_, 0);
v_trackZetaDelta_2373_ = lean_ctor_get_uint8(v___y_2356_, sizeof(void*)*7);
v_zetaDeltaSet_2374_ = lean_ctor_get(v___y_2356_, 1);
v_lctx_2375_ = lean_ctor_get(v___y_2356_, 2);
v_localInstances_2376_ = lean_ctor_get(v___y_2356_, 3);
v_defEqCtx_x3f_2377_ = lean_ctor_get(v___y_2356_, 4);
v_synthPendingDepth_2378_ = lean_ctor_get(v___y_2356_, 5);
v_customCanUnfoldPredicate_x3f_2379_ = lean_ctor_get(v___y_2356_, 6);
v_univApprox_2380_ = lean_ctor_get_uint8(v___y_2356_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2381_ = lean_ctor_get_uint8(v___y_2356_, sizeof(void*)*7 + 2);
v_cacheInferType_2382_ = lean_ctor_get_uint8(v___y_2356_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2372_);
v___x_2383_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2370_, v_keyedConfig_2372_);
lean_inc(v_customCanUnfoldPredicate_x3f_2379_);
lean_inc(v_synthPendingDepth_2378_);
lean_inc(v_defEqCtx_x3f_2377_);
lean_inc_ref(v_localInstances_2376_);
lean_inc_ref(v_lctx_2375_);
lean_inc(v_zetaDeltaSet_2374_);
v___x_2384_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2384_, 0, v___x_2383_);
lean_ctor_set(v___x_2384_, 1, v_zetaDeltaSet_2374_);
lean_ctor_set(v___x_2384_, 2, v_lctx_2375_);
lean_ctor_set(v___x_2384_, 3, v_localInstances_2376_);
lean_ctor_set(v___x_2384_, 4, v_defEqCtx_x3f_2377_);
lean_ctor_set(v___x_2384_, 5, v_synthPendingDepth_2378_);
lean_ctor_set(v___x_2384_, 6, v_customCanUnfoldPredicate_x3f_2379_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*7, v_trackZetaDelta_2373_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*7 + 1, v_univApprox_2380_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2381_);
lean_ctor_set_uint8(v___x_2384_, sizeof(void*)*7 + 3, v_cacheInferType_2382_);
lean_inc(v___y_2366_);
v___x_2385_ = lean_whnf(v___y_2366_, v___x_2384_, v___y_2357_, v___y_2358_, v___y_2359_);
lean_dec_ref_known(v___x_2384_, 7);
v___y_2334_ = v___y_2359_;
v___y_2335_ = v___y_2358_;
v___y_2336_ = v_isHEq_2355_;
v___y_2337_ = v___y_2366_;
v___y_2338_ = v___y_2354_;
v___y_2339_ = v___y_2357_;
v___y_2340_ = v___y_2356_;
v___y_2341_ = v___x_2385_;
goto v___jp_2333_;
}
else
{
lean_object* v___x_2386_; 
lean_inc(v___y_2366_);
v___x_2386_ = lean_whnf(v___y_2366_, v___y_2356_, v___y_2357_, v___y_2358_, v___y_2359_);
v___y_2334_ = v___y_2359_;
v___y_2335_ = v___y_2358_;
v___y_2336_ = v_isHEq_2355_;
v___y_2337_ = v___y_2366_;
v___y_2338_ = v___y_2354_;
v___y_2339_ = v___y_2357_;
v___y_2340_ = v___y_2356_;
v___y_2341_ = v___x_2386_;
goto v___jp_2333_;
}
}
else
{
v___y_2300_ = v___y_2359_;
v___y_2301_ = v___y_2358_;
v___y_2302_ = v_isHEq_2355_;
v___y_2303_ = v___y_2354_;
v___y_2304_ = v___y_2357_;
v___y_2305_ = v___y_2356_;
v_a_2306_ = v___y_2366_;
goto v___jp_2299_;
}
}
else
{
v___y_2284_ = v_isHEq_2355_;
v___y_2285_ = v___y_2354_;
v___y_2286_ = v___y_2356_;
v___y_2287_ = v___y_2357_;
v___y_2288_ = v___y_2358_;
v___y_2289_ = v___y_2359_;
goto v___jp_2283_;
}
}
else
{
lean_dec(v___y_2362_);
v___y_2284_ = v_isHEq_2355_;
v___y_2285_ = v___y_2354_;
v___y_2286_ = v___y_2356_;
v___y_2287_ = v___y_2357_;
v___y_2288_ = v___y_2358_;
v___y_2289_ = v___y_2359_;
goto v___jp_2283_;
}
}
else
{
uint8_t v_tag_2387_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2387_ = 1;
struct lean_results_1 _res = {v___y_2362_, v_tag_2387_};
return _res;
}
}
else
{
v___y_2284_ = v_isHEq_2355_;
v___y_2285_ = v___y_2354_;
v___y_2286_ = v___y_2356_;
v___y_2287_ = v___y_2357_;
v___y_2288_ = v___y_2358_;
v___y_2289_ = v___y_2359_;
goto v___jp_2283_;
}
}
}
v___jp_2388_:
{
lean_object* v___y_2394_; uint8_t v___y_2395_; 
lean_inc_ref(v___x_2282_);
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v___x_2282_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2394_ = _res.v0;
v___y_2395_ = _res.v1;
}
if (v___y_2395_ == 0)
{
if (lean_obj_tag(v___y_2394_) == 1)
{
lean_object* v_val_2396_; lean_object* v_snd_2397_; lean_object* v_snd_2398_; lean_object* v_fst_2399_; lean_object* v_fst_2400_; lean_object* v_fst_2401_; lean_object* v_snd_2402_; lean_object* v___x_2404_; uint8_t v_isShared_2405_; uint8_t v_isSharedCheck_2452_; 
v_val_2396_ = lean_ctor_get(v___y_2394_, 0);
lean_inc(v_val_2396_);
lean_dec_ref_known(v___y_2394_, 1);
v_snd_2397_ = lean_ctor_get(v_val_2396_, 1);
lean_inc(v_snd_2397_);
v_snd_2398_ = lean_ctor_get(v_snd_2397_, 1);
lean_inc(v_snd_2398_);
v_fst_2399_ = lean_ctor_get(v_val_2396_, 0);
lean_inc(v_fst_2399_);
lean_dec(v_val_2396_);
v_fst_2400_ = lean_ctor_get(v_snd_2397_, 0);
lean_inc(v_fst_2400_);
lean_dec(v_snd_2397_);
v_fst_2401_ = lean_ctor_get(v_snd_2398_, 0);
v_snd_2402_ = lean_ctor_get(v_snd_2398_, 1);
v_isSharedCheck_2452_ = !lean_is_exclusive(v_snd_2398_);
if (v_isSharedCheck_2452_ == 0)
{
v___x_2404_ = v_snd_2398_;
v_isShared_2405_ = v_isSharedCheck_2452_;
goto v_resetjp_2403_;
}
else
{
lean_inc(v_snd_2402_);
lean_inc(v_fst_2401_);
lean_dec(v_snd_2398_);
v___x_2404_ = lean_box(0);
v_isShared_2405_ = v_isSharedCheck_2452_;
goto v_resetjp_2403_;
}
v_resetjp_2403_:
{
lean_object* v___y_2406_; uint8_t v___y_2407_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_fst_2400_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2406_ = _res.v0;
v___y_2407_ = _res.v1;
}
if (v___y_2407_ == 0)
{
if (lean_obj_tag(v___y_2406_) == 1)
{
lean_object* v_val_2408_; lean_object* v___y_2409_; uint8_t v___y_2410_; 
v_val_2408_ = lean_ctor_get(v___y_2406_, 0);
lean_inc(v_val_2408_);
lean_dec_ref_known(v___y_2406_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_snd_2402_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2409_ = _res.v0;
v___y_2410_ = _res.v1;
}
if (v___y_2410_ == 0)
{
if (lean_obj_tag(v___y_2409_) == 1)
{
lean_object* v_val_2411_; lean_object* v___x_2413_; uint8_t v_isShared_2414_; uint8_t v_isSharedCheck_2449_; 
v_val_2411_ = lean_ctor_get(v___y_2409_, 0);
v_isSharedCheck_2449_ = !lean_is_exclusive(v___y_2409_);
if (v_isSharedCheck_2449_ == 0)
{
v___x_2413_ = v___y_2409_;
v_isShared_2414_ = v_isSharedCheck_2449_;
goto v_resetjp_2412_;
}
else
{
lean_inc(v_val_2411_);
lean_dec(v___y_2409_);
v___x_2413_ = lean_box(0);
v_isShared_2414_ = v_isSharedCheck_2449_;
goto v_resetjp_2412_;
}
v_resetjp_2412_:
{
lean_object* v_toConstantVal_2415_; lean_object* v_induct_2416_; lean_object* v___y_2417_; uint8_t v___y_2418_; 
v_toConstantVal_2415_ = lean_ctor_get(v_val_2408_, 0);
lean_inc_ref(v_toConstantVal_2415_);
v_induct_2416_ = lean_ctor_get(v_val_2408_, 1);
lean_inc(v_induct_2416_);
lean_dec(v_val_2408_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_2416_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2417_ = _res.v0;
v___y_2418_ = _res.v1;
}
if (v___y_2418_ == 0)
{
lean_object* v_toConstantVal_2419_; lean_object* v_name_2420_; lean_object* v_name_2421_; uint8_t v___x_2422_; 
v_toConstantVal_2419_ = lean_ctor_get(v_val_2411_, 0);
lean_inc_ref(v_toConstantVal_2419_);
lean_dec(v_val_2411_);
v_name_2420_ = lean_ctor_get(v_toConstantVal_2415_, 0);
lean_inc(v_name_2420_);
lean_dec_ref(v_toConstantVal_2415_);
v_name_2421_ = lean_ctor_get(v_toConstantVal_2419_, 0);
lean_inc(v_name_2421_);
lean_dec_ref(v_toConstantVal_2419_);
v___x_2422_ = lean_name_eq(v_name_2420_, v_name_2421_);
lean_dec(v_name_2421_);
lean_dec(v_name_2420_);
if (v___x_2422_ == 0)
{
uint8_t v___x_2423_; 
v___x_2423_ = lean_unbox(v___y_2417_);
lean_dec(v___y_2417_);
if (v___x_2423_ == 0)
{
lean_del_object(v___x_2413_);
lean_del_object(v___x_2404_);
lean_dec(v_fst_2401_);
lean_dec(v_fst_2399_);
v___y_2354_ = v_isEq_2389_;
v_isHEq_2355_ = v___x_2234_;
v___y_2356_ = v___y_2390_;
v___y_2357_ = v___y_2391_;
v___y_2358_ = v___y_2392_;
v___y_2359_ = v___y_2393_;
goto v___jp_2353_;
}
else
{
lean_object* v___y_2424_; uint8_t v___y_2425_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_2399_, v_fst_2401_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2424_ = _res.v0;
v___y_2425_ = _res.v1;
}
if (v___y_2425_ == 0)
{
uint8_t v___x_2426_; 
v___x_2426_ = lean_unbox(v___y_2424_);
lean_dec(v___y_2424_);
if (v___x_2426_ == 0)
{
lean_del_object(v___x_2413_);
lean_del_object(v___x_2404_);
v___y_2354_ = v_isEq_2389_;
v_isHEq_2355_ = v___x_2234_;
v___y_2356_ = v___y_2390_;
v___y_2357_ = v___y_2391_;
v___y_2358_ = v___y_2392_;
v___y_2359_ = v___y_2393_;
goto v___jp_2353_;
}
else
{
lean_object* v___y_2427_; uint8_t v___y_2428_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec_ref(v_config_2223_);
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2224_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2427_ = _res.v0;
v___y_2428_ = _res.v1;
}
if (v___y_2428_ == 0)
{
lean_object* v___x_2429_; lean_object* v___y_2430_; uint8_t v___y_2431_; 
v___x_2429_ = l_Lean_LocalDecl_toExpr(v_val_2256_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_2429_, v___x_2234_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2430_ = _res.v0;
v___y_2431_ = _res.v1;
}
if (v___y_2431_ == 0)
{
lean_object* v___y_2432_; uint8_t v___y_2433_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_2427_, v___y_2430_, v___y_2390_, v___y_2391_, v___y_2392_, v___y_2393_);
v___y_2432_ = _res.v0;
v___y_2433_ = _res.v1;
}
if (v___y_2433_ == 0)
{
lean_object* v___y_2434_; uint8_t v___y_2435_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2224_, v___y_2432_, v___y_2391_);
v___y_2434_ = _res.v0;
v___y_2435_ = _res.v1;
}
if (v___y_2435_ == 0)
{
lean_object* v___x_2436_; lean_object* v___x_2438_; 
lean_dec(v___y_2434_);
v___x_2436_ = lean_box(v___x_2234_);
if (v_isShared_2414_ == 0)
{
lean_ctor_set(v___x_2413_, 0, v___x_2436_);
v___x_2438_ = v___x_2413_;
goto v_reusejp_2437_;
}
else
{
lean_object* v_reuseFailAlloc_2442_; 
v_reuseFailAlloc_2442_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2442_, 0, v___x_2436_);
v___x_2438_ = v_reuseFailAlloc_2442_;
goto v_reusejp_2437_;
}
v_reusejp_2437_:
{
lean_object* v___x_2440_; 
if (v_isShared_2405_ == 0)
{
lean_ctor_set(v___x_2404_, 1, v___x_2260_);
lean_ctor_set(v___x_2404_, 0, v___x_2438_);
v___x_2440_ = v___x_2404_;
goto v_reusejp_2439_;
}
else
{
lean_object* v_reuseFailAlloc_2441_; 
v_reuseFailAlloc_2441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2441_, 0, v___x_2438_);
lean_ctor_set(v_reuseFailAlloc_2441_, 1, v___x_2260_);
v___x_2440_ = v_reuseFailAlloc_2441_;
goto v_reusejp_2439_;
}
v_reusejp_2439_:
{
v_a_2241_ = v___x_2440_;
goto v___jp_2240_;
}
}
}
else
{
uint8_t v_tag_2443_; 
lean_del_object(v___x_2413_);
lean_del_object(v___x_2404_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_tag_2443_ = 1;
struct lean_results_1 _res = {v___y_2434_, v_tag_2443_};
return _res;
}
}
else
{
uint8_t v_tag_2444_; 
lean_del_object(v___x_2413_);
lean_del_object(v___x_2404_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2444_ = 1;
struct lean_results_1 _res = {v___y_2432_, v_tag_2444_};
return _res;
}
}
else
{
uint8_t v_tag_2445_; 
lean_dec(v___y_2427_);
lean_del_object(v___x_2413_);
lean_del_object(v___x_2404_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2445_ = 1;
struct lean_results_1 _res = {v___y_2430_, v_tag_2445_};
return _res;
}
}
else
{
uint8_t v_tag_2446_; 
lean_del_object(v___x_2413_);
lean_del_object(v___x_2404_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2446_ = 1;
struct lean_results_1 _res = {v___y_2427_, v_tag_2446_};
return _res;
}
}
}
else
{
uint8_t v_tag_2447_; 
lean_del_object(v___x_2413_);
lean_del_object(v___x_2404_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2447_ = 1;
struct lean_results_1 _res = {v___y_2424_, v_tag_2447_};
return _res;
}
}
}
else
{
lean_dec(v___y_2417_);
lean_del_object(v___x_2413_);
lean_del_object(v___x_2404_);
lean_dec(v_fst_2401_);
lean_dec(v_fst_2399_);
v___y_2354_ = v_isEq_2389_;
v_isHEq_2355_ = v___x_2234_;
v___y_2356_ = v___y_2390_;
v___y_2357_ = v___y_2391_;
v___y_2358_ = v___y_2392_;
v___y_2359_ = v___y_2393_;
goto v___jp_2353_;
}
}
else
{
uint8_t v_tag_2448_; 
lean_dec_ref(v_toConstantVal_2415_);
lean_del_object(v___x_2413_);
lean_dec(v_val_2411_);
lean_del_object(v___x_2404_);
lean_dec(v_fst_2401_);
lean_dec(v_fst_2399_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2448_ = 1;
struct lean_results_1 _res = {v___y_2417_, v_tag_2448_};
return _res;
}
}
}
else
{
lean_dec(v___y_2409_);
lean_dec(v_val_2408_);
lean_del_object(v___x_2404_);
lean_dec(v_fst_2401_);
lean_dec(v_fst_2399_);
v___y_2354_ = v_isEq_2389_;
v_isHEq_2355_ = v___x_2234_;
v___y_2356_ = v___y_2390_;
v___y_2357_ = v___y_2391_;
v___y_2358_ = v___y_2392_;
v___y_2359_ = v___y_2393_;
goto v___jp_2353_;
}
}
else
{
uint8_t v_tag_2450_; 
lean_dec(v_val_2408_);
lean_del_object(v___x_2404_);
lean_dec(v_fst_2401_);
lean_dec(v_fst_2399_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2450_ = 1;
struct lean_results_1 _res = {v___y_2409_, v_tag_2450_};
return _res;
}
}
else
{
lean_dec(v___y_2406_);
lean_del_object(v___x_2404_);
lean_dec(v_snd_2402_);
lean_dec(v_fst_2401_);
lean_dec(v_fst_2399_);
v___y_2354_ = v_isEq_2389_;
v_isHEq_2355_ = v___x_2234_;
v___y_2356_ = v___y_2390_;
v___y_2357_ = v___y_2391_;
v___y_2358_ = v___y_2392_;
v___y_2359_ = v___y_2393_;
goto v___jp_2353_;
}
}
else
{
uint8_t v_tag_2451_; 
lean_del_object(v___x_2404_);
lean_dec(v_snd_2402_);
lean_dec(v_fst_2401_);
lean_dec(v_fst_2399_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2451_ = 1;
struct lean_results_1 _res = {v___y_2406_, v_tag_2451_};
return _res;
}
}
}
else
{
lean_dec(v___y_2394_);
v___y_2354_ = v_isEq_2389_;
v_isHEq_2355_ = v___x_2281_;
v___y_2356_ = v___y_2390_;
v___y_2357_ = v___y_2391_;
v___y_2358_ = v___y_2392_;
v___y_2359_ = v___y_2393_;
goto v___jp_2353_;
}
}
else
{
uint8_t v_tag_2453_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2453_ = 1;
struct lean_results_1 _res = {v___y_2394_, v_tag_2453_};
return _res;
}
}
v___jp_2454_:
{
lean_object* v___y_2459_; uint8_t v___y_2460_; 
lean_inc_ref(v___x_2282_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_2282_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_);
v___y_2459_ = _res.v0;
v___y_2460_ = _res.v1;
}
if (v___y_2460_ == 0)
{
if (lean_obj_tag(v___y_2459_) == 1)
{
lean_object* v_val_2461_; lean_object* v_snd_2462_; lean_object* v_fst_2463_; lean_object* v_snd_2464_; lean_object* v___x_2466_; uint8_t v_isShared_2467_; uint8_t v_isSharedCheck_2507_; 
v_val_2461_ = lean_ctor_get(v___y_2459_, 0);
lean_inc(v_val_2461_);
lean_dec_ref_known(v___y_2459_, 1);
v_snd_2462_ = lean_ctor_get(v_val_2461_, 1);
lean_inc(v_snd_2462_);
lean_dec(v_val_2461_);
v_fst_2463_ = lean_ctor_get(v_snd_2462_, 0);
v_snd_2464_ = lean_ctor_get(v_snd_2462_, 1);
v_isSharedCheck_2507_ = !lean_is_exclusive(v_snd_2462_);
if (v_isSharedCheck_2507_ == 0)
{
v___x_2466_ = v_snd_2462_;
v_isShared_2467_ = v_isSharedCheck_2507_;
goto v_resetjp_2465_;
}
else
{
lean_inc(v_snd_2464_);
lean_inc(v_fst_2463_);
lean_dec(v_snd_2462_);
v___x_2466_ = lean_box(0);
v_isShared_2467_ = v_isSharedCheck_2507_;
goto v_resetjp_2465_;
}
v_resetjp_2465_:
{
lean_object* v___y_2468_; uint8_t v___y_2469_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_fst_2463_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_);
v___y_2468_ = _res.v0;
v___y_2469_ = _res.v1;
}
if (v___y_2469_ == 0)
{
if (lean_obj_tag(v___y_2468_) == 1)
{
lean_object* v_val_2470_; lean_object* v___y_2471_; uint8_t v___y_2472_; 
v_val_2470_ = lean_ctor_get(v___y_2468_, 0);
lean_inc(v_val_2470_);
lean_dec_ref_known(v___y_2468_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_snd_2464_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_);
v___y_2471_ = _res.v0;
v___y_2472_ = _res.v1;
}
if (v___y_2472_ == 0)
{
if (lean_obj_tag(v___y_2471_) == 1)
{
lean_object* v_val_2473_; lean_object* v___x_2475_; uint8_t v_isShared_2476_; uint8_t v_isSharedCheck_2504_; 
v_val_2473_ = lean_ctor_get(v___y_2471_, 0);
v_isSharedCheck_2504_ = !lean_is_exclusive(v___y_2471_);
if (v_isSharedCheck_2504_ == 0)
{
v___x_2475_ = v___y_2471_;
v_isShared_2476_ = v_isSharedCheck_2504_;
goto v_resetjp_2474_;
}
else
{
lean_inc(v_val_2473_);
lean_dec(v___y_2471_);
v___x_2475_ = lean_box(0);
v_isShared_2476_ = v_isSharedCheck_2504_;
goto v_resetjp_2474_;
}
v_resetjp_2474_:
{
lean_object* v_toConstantVal_2477_; lean_object* v_induct_2478_; lean_object* v___y_2479_; uint8_t v___y_2480_; 
v_toConstantVal_2477_ = lean_ctor_get(v_val_2470_, 0);
lean_inc_ref(v_toConstantVal_2477_);
v_induct_2478_ = lean_ctor_get(v_val_2470_, 1);
lean_inc(v_induct_2478_);
lean_dec(v_val_2470_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_2478_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_);
v___y_2479_ = _res.v0;
v___y_2480_ = _res.v1;
}
if (v___y_2480_ == 0)
{
lean_object* v_toConstantVal_2481_; lean_object* v_name_2482_; lean_object* v_name_2483_; uint8_t v___x_2484_; 
v_toConstantVal_2481_ = lean_ctor_get(v_val_2473_, 0);
lean_inc_ref(v_toConstantVal_2481_);
lean_dec(v_val_2473_);
v_name_2482_ = lean_ctor_get(v_toConstantVal_2477_, 0);
lean_inc(v_name_2482_);
lean_dec_ref(v_toConstantVal_2477_);
v_name_2483_ = lean_ctor_get(v_toConstantVal_2481_, 0);
lean_inc(v_name_2483_);
lean_dec_ref(v_toConstantVal_2481_);
v___x_2484_ = lean_name_eq(v_name_2482_, v_name_2483_);
lean_dec(v_name_2483_);
lean_dec(v_name_2482_);
if (v___x_2484_ == 0)
{
uint8_t v___x_2485_; 
v___x_2485_ = lean_unbox(v___y_2479_);
lean_dec(v___y_2479_);
if (v___x_2485_ == 0)
{
lean_del_object(v___x_2475_);
lean_del_object(v___x_2466_);
v_isEq_2389_ = v___x_2234_;
v___y_2390_ = v___y_2455_;
v___y_2391_ = v___y_2456_;
v___y_2392_ = v___y_2457_;
v___y_2393_ = v___y_2458_;
goto v___jp_2388_;
}
else
{
lean_object* v___y_2486_; uint8_t v___y_2487_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec_ref(v_config_2223_);
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2224_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_);
v___y_2486_ = _res.v0;
v___y_2487_ = _res.v1;
}
if (v___y_2487_ == 0)
{
lean_object* v___x_2488_; lean_object* v___y_2489_; uint8_t v___y_2490_; 
v___x_2488_ = l_Lean_LocalDecl_toExpr(v_val_2256_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_2486_, v___x_2488_, v___y_2455_, v___y_2456_, v___y_2457_, v___y_2458_);
v___y_2489_ = _res.v0;
v___y_2490_ = _res.v1;
}
if (v___y_2490_ == 0)
{
lean_object* v___y_2491_; uint8_t v___y_2492_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2224_, v___y_2489_, v___y_2456_);
v___y_2491_ = _res.v0;
v___y_2492_ = _res.v1;
}
if (v___y_2492_ == 0)
{
lean_object* v___x_2493_; lean_object* v___x_2495_; 
lean_dec(v___y_2491_);
v___x_2493_ = lean_box(v___x_2234_);
if (v_isShared_2476_ == 0)
{
lean_ctor_set(v___x_2475_, 0, v___x_2493_);
v___x_2495_ = v___x_2475_;
goto v_reusejp_2494_;
}
else
{
lean_object* v_reuseFailAlloc_2499_; 
v_reuseFailAlloc_2499_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2499_, 0, v___x_2493_);
v___x_2495_ = v_reuseFailAlloc_2499_;
goto v_reusejp_2494_;
}
v_reusejp_2494_:
{
lean_object* v___x_2497_; 
if (v_isShared_2467_ == 0)
{
lean_ctor_set(v___x_2466_, 1, v___x_2260_);
lean_ctor_set(v___x_2466_, 0, v___x_2495_);
v___x_2497_ = v___x_2466_;
goto v_reusejp_2496_;
}
else
{
lean_object* v_reuseFailAlloc_2498_; 
v_reuseFailAlloc_2498_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2498_, 0, v___x_2495_);
lean_ctor_set(v_reuseFailAlloc_2498_, 1, v___x_2260_);
v___x_2497_ = v_reuseFailAlloc_2498_;
goto v_reusejp_2496_;
}
v_reusejp_2496_:
{
v_a_2241_ = v___x_2497_;
goto v___jp_2240_;
}
}
}
else
{
uint8_t v_tag_2500_; 
lean_del_object(v___x_2475_);
lean_del_object(v___x_2466_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_tag_2500_ = 1;
struct lean_results_1 _res = {v___y_2491_, v_tag_2500_};
return _res;
}
}
else
{
uint8_t v_tag_2501_; 
lean_del_object(v___x_2475_);
lean_del_object(v___x_2466_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2501_ = 1;
struct lean_results_1 _res = {v___y_2489_, v_tag_2501_};
return _res;
}
}
else
{
uint8_t v_tag_2502_; 
lean_del_object(v___x_2475_);
lean_del_object(v___x_2466_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2502_ = 1;
struct lean_results_1 _res = {v___y_2486_, v_tag_2502_};
return _res;
}
}
}
else
{
lean_dec(v___y_2479_);
lean_del_object(v___x_2475_);
lean_del_object(v___x_2466_);
v_isEq_2389_ = v___x_2234_;
v___y_2390_ = v___y_2455_;
v___y_2391_ = v___y_2456_;
v___y_2392_ = v___y_2457_;
v___y_2393_ = v___y_2458_;
goto v___jp_2388_;
}
}
else
{
uint8_t v_tag_2503_; 
lean_dec_ref(v_toConstantVal_2477_);
lean_del_object(v___x_2475_);
lean_dec(v_val_2473_);
lean_del_object(v___x_2466_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2503_ = 1;
struct lean_results_1 _res = {v___y_2479_, v_tag_2503_};
return _res;
}
}
}
else
{
lean_dec(v___y_2471_);
lean_dec(v_val_2470_);
lean_del_object(v___x_2466_);
v_isEq_2389_ = v___x_2234_;
v___y_2390_ = v___y_2455_;
v___y_2391_ = v___y_2456_;
v___y_2392_ = v___y_2457_;
v___y_2393_ = v___y_2458_;
goto v___jp_2388_;
}
}
else
{
uint8_t v_tag_2505_; 
lean_dec(v_val_2470_);
lean_del_object(v___x_2466_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2505_ = 1;
struct lean_results_1 _res = {v___y_2471_, v_tag_2505_};
return _res;
}
}
else
{
lean_dec(v___y_2468_);
lean_del_object(v___x_2466_);
lean_dec(v_snd_2464_);
v_isEq_2389_ = v___x_2234_;
v___y_2390_ = v___y_2455_;
v___y_2391_ = v___y_2456_;
v___y_2392_ = v___y_2457_;
v___y_2393_ = v___y_2458_;
goto v___jp_2388_;
}
}
else
{
uint8_t v_tag_2506_; 
lean_del_object(v___x_2466_);
lean_dec(v_snd_2464_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2506_ = 1;
struct lean_results_1 _res = {v___y_2468_, v_tag_2506_};
return _res;
}
}
}
else
{
lean_dec(v___y_2459_);
v_isEq_2389_ = v___x_2281_;
v___y_2390_ = v___y_2455_;
v___y_2391_ = v___y_2456_;
v___y_2392_ = v___y_2457_;
v___y_2393_ = v___y_2458_;
goto v___jp_2388_;
}
}
else
{
uint8_t v_tag_2508_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2508_ = 1;
struct lean_results_1 _res = {v___y_2459_, v_tag_2508_};
return _res;
}
}
v___jp_2509_:
{
lean_object* v___y_2514_; uint8_t v___y_2515_; 
lean_inc_ref(v___x_2282_);
{
struct lean_results_1 _res = l_Lean_refutableHasNotBit_x3f(v___x_2282_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v___y_2514_ = _res.v0;
v___y_2515_ = _res.v1;
}
if (v___y_2515_ == 0)
{
if (lean_obj_tag(v___y_2514_) == 1)
{
lean_object* v_val_2516_; lean_object* v___x_2518_; uint8_t v_isShared_2519_; uint8_t v_isSharedCheck_2535_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec_ref(v_config_2223_);
v_val_2516_ = lean_ctor_get(v___y_2514_, 0);
v_isSharedCheck_2535_ = !lean_is_exclusive(v___y_2514_);
if (v_isSharedCheck_2535_ == 0)
{
v___x_2518_ = v___y_2514_;
v_isShared_2519_ = v_isSharedCheck_2535_;
goto v_resetjp_2517_;
}
else
{
lean_inc(v_val_2516_);
lean_dec(v___y_2514_);
v___x_2518_ = lean_box(0);
v_isShared_2519_ = v_isSharedCheck_2535_;
goto v_resetjp_2517_;
}
v_resetjp_2517_:
{
lean_object* v___y_2520_; uint8_t v___y_2521_; 
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2224_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v___y_2520_ = _res.v0;
v___y_2521_ = _res.v1;
}
if (v___y_2521_ == 0)
{
lean_object* v___x_2522_; lean_object* v___y_2523_; uint8_t v___y_2524_; 
v___x_2522_ = l_Lean_LocalDecl_toExpr(v_val_2256_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2520_, v_val_2516_, v___x_2522_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v___y_2523_ = _res.v0;
v___y_2524_ = _res.v1;
}
if (v___y_2524_ == 0)
{
lean_object* v___y_2525_; uint8_t v___y_2526_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2224_, v___y_2523_, v___y_2511_);
v___y_2525_ = _res.v0;
v___y_2526_ = _res.v1;
}
if (v___y_2526_ == 0)
{
lean_object* v___x_2527_; lean_object* v___x_2529_; 
lean_dec(v___y_2525_);
v___x_2527_ = lean_box(v___x_2234_);
if (v_isShared_2519_ == 0)
{
lean_ctor_set(v___x_2518_, 0, v___x_2527_);
v___x_2529_ = v___x_2518_;
goto v_reusejp_2528_;
}
else
{
lean_object* v_reuseFailAlloc_2531_; 
v_reuseFailAlloc_2531_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2531_, 0, v___x_2527_);
v___x_2529_ = v_reuseFailAlloc_2531_;
goto v_reusejp_2528_;
}
v_reusejp_2528_:
{
lean_object* v___x_2530_; 
v___x_2530_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2530_, 0, v___x_2529_);
lean_ctor_set(v___x_2530_, 1, v___x_2260_);
v_a_2241_ = v___x_2530_;
goto v___jp_2240_;
}
}
else
{
uint8_t v_tag_2532_; 
lean_del_object(v___x_2518_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_tag_2532_ = 1;
struct lean_results_1 _res = {v___y_2525_, v_tag_2532_};
return _res;
}
}
else
{
uint8_t v_tag_2533_; 
lean_del_object(v___x_2518_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2533_ = 1;
struct lean_results_1 _res = {v___y_2523_, v_tag_2533_};
return _res;
}
}
else
{
uint8_t v_tag_2534_; 
lean_del_object(v___x_2518_);
lean_dec(v_val_2516_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2534_ = 1;
struct lean_results_1 _res = {v___y_2520_, v_tag_2534_};
return _res;
}
}
}
else
{
lean_object* v___y_2536_; uint8_t v___y_2537_; 
lean_dec(v___y_2514_);
lean_inc_ref(v___x_2282_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNe_x3f(v___x_2282_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v___y_2536_ = _res.v0;
v___y_2537_ = _res.v1;
}
if (v___y_2537_ == 0)
{
if (lean_obj_tag(v___y_2536_) == 1)
{
lean_object* v_val_2538_; lean_object* v___x_2540_; uint8_t v_isShared_2541_; uint8_t v_isSharedCheck_2573_; 
v_val_2538_ = lean_ctor_get(v___y_2536_, 0);
v_isSharedCheck_2573_ = !lean_is_exclusive(v___y_2536_);
if (v_isSharedCheck_2573_ == 0)
{
v___x_2540_ = v___y_2536_;
v_isShared_2541_ = v_isSharedCheck_2573_;
goto v_resetjp_2539_;
}
else
{
lean_inc(v_val_2538_);
lean_dec(v___y_2536_);
v___x_2540_ = lean_box(0);
v_isShared_2541_ = v_isSharedCheck_2573_;
goto v_resetjp_2539_;
}
v_resetjp_2539_:
{
lean_object* v_snd_2542_; lean_object* v_fst_2543_; lean_object* v_snd_2544_; lean_object* v___x_2546_; uint8_t v_isShared_2547_; uint8_t v_isSharedCheck_2572_; 
v_snd_2542_ = lean_ctor_get(v_val_2538_, 1);
lean_inc(v_snd_2542_);
lean_dec(v_val_2538_);
v_fst_2543_ = lean_ctor_get(v_snd_2542_, 0);
v_snd_2544_ = lean_ctor_get(v_snd_2542_, 1);
v_isSharedCheck_2572_ = !lean_is_exclusive(v_snd_2542_);
if (v_isSharedCheck_2572_ == 0)
{
v___x_2546_ = v_snd_2542_;
v_isShared_2547_ = v_isSharedCheck_2572_;
goto v_resetjp_2545_;
}
else
{
lean_inc(v_snd_2544_);
lean_inc(v_fst_2543_);
lean_dec(v_snd_2542_);
v___x_2546_ = lean_box(0);
v_isShared_2547_ = v_isSharedCheck_2572_;
goto v_resetjp_2545_;
}
v_resetjp_2545_:
{
lean_object* v___y_2548_; uint8_t v___y_2549_; 
lean_inc(v_fst_2543_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_2543_, v_snd_2544_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v___y_2548_ = _res.v0;
v___y_2549_ = _res.v1;
}
if (v___y_2549_ == 0)
{
uint8_t v___x_2550_; 
v___x_2550_ = lean_unbox(v___y_2548_);
lean_dec(v___y_2548_);
if (v___x_2550_ == 0)
{
lean_del_object(v___x_2546_);
lean_dec(v_fst_2543_);
lean_del_object(v___x_2540_);
v___y_2455_ = v___y_2510_;
v___y_2456_ = v___y_2511_;
v___y_2457_ = v___y_2512_;
v___y_2458_ = v___y_2513_;
goto v___jp_2454_;
}
else
{
lean_object* v___y_2551_; uint8_t v___y_2552_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec_ref(v_config_2223_);
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2224_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v___y_2551_ = _res.v0;
v___y_2552_ = _res.v1;
}
if (v___y_2552_ == 0)
{
lean_object* v___y_2553_; uint8_t v___y_2554_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_fst_2543_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v___y_2553_ = _res.v0;
v___y_2554_ = _res.v1;
}
if (v___y_2554_ == 0)
{
lean_object* v___x_2555_; lean_object* v___y_2556_; uint8_t v___y_2557_; 
v___x_2555_ = l_Lean_LocalDecl_toExpr(v_val_2256_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2551_, v___y_2553_, v___x_2555_, v___y_2510_, v___y_2511_, v___y_2512_, v___y_2513_);
v___y_2556_ = _res.v0;
v___y_2557_ = _res.v1;
}
if (v___y_2557_ == 0)
{
lean_object* v___y_2558_; uint8_t v___y_2559_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2224_, v___y_2556_, v___y_2511_);
v___y_2558_ = _res.v0;
v___y_2559_ = _res.v1;
}
if (v___y_2559_ == 0)
{
lean_object* v___x_2560_; lean_object* v___x_2562_; 
lean_dec(v___y_2558_);
v___x_2560_ = lean_box(v___x_2234_);
if (v_isShared_2541_ == 0)
{
lean_ctor_set(v___x_2540_, 0, v___x_2560_);
v___x_2562_ = v___x_2540_;
goto v_reusejp_2561_;
}
else
{
lean_object* v_reuseFailAlloc_2566_; 
v_reuseFailAlloc_2566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2566_, 0, v___x_2560_);
v___x_2562_ = v_reuseFailAlloc_2566_;
goto v_reusejp_2561_;
}
v_reusejp_2561_:
{
lean_object* v___x_2564_; 
if (v_isShared_2547_ == 0)
{
lean_ctor_set(v___x_2546_, 1, v___x_2260_);
lean_ctor_set(v___x_2546_, 0, v___x_2562_);
v___x_2564_ = v___x_2546_;
goto v_reusejp_2563_;
}
else
{
lean_object* v_reuseFailAlloc_2565_; 
v_reuseFailAlloc_2565_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2565_, 0, v___x_2562_);
lean_ctor_set(v_reuseFailAlloc_2565_, 1, v___x_2260_);
v___x_2564_ = v_reuseFailAlloc_2565_;
goto v_reusejp_2563_;
}
v_reusejp_2563_:
{
v_a_2241_ = v___x_2564_;
goto v___jp_2240_;
}
}
}
else
{
uint8_t v_tag_2567_; 
lean_del_object(v___x_2546_);
lean_del_object(v___x_2540_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_tag_2567_ = 1;
struct lean_results_1 _res = {v___y_2558_, v_tag_2567_};
return _res;
}
}
else
{
uint8_t v_tag_2568_; 
lean_del_object(v___x_2546_);
lean_del_object(v___x_2540_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2568_ = 1;
struct lean_results_1 _res = {v___y_2556_, v_tag_2568_};
return _res;
}
}
else
{
uint8_t v_tag_2569_; 
lean_dec(v___y_2551_);
lean_del_object(v___x_2546_);
lean_del_object(v___x_2540_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2569_ = 1;
struct lean_results_1 _res = {v___y_2553_, v_tag_2569_};
return _res;
}
}
else
{
uint8_t v_tag_2570_; 
lean_del_object(v___x_2546_);
lean_dec(v_fst_2543_);
lean_del_object(v___x_2540_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
v_tag_2570_ = 1;
struct lean_results_1 _res = {v___y_2551_, v_tag_2570_};
return _res;
}
}
}
else
{
uint8_t v_tag_2571_; 
lean_del_object(v___x_2546_);
lean_dec(v_fst_2543_);
lean_del_object(v___x_2540_);
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2571_ = 1;
struct lean_results_1 _res = {v___y_2548_, v_tag_2571_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_2536_);
v___y_2455_ = v___y_2510_;
v___y_2456_ = v___y_2511_;
v___y_2457_ = v___y_2512_;
v___y_2458_ = v___y_2513_;
goto v___jp_2454_;
}
}
else
{
uint8_t v_tag_2574_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2574_ = 1;
struct lean_results_1 _res = {v___y_2536_, v_tag_2574_};
return _res;
}
}
}
else
{
uint8_t v_tag_2575_; 
lean_dec_ref(v___x_2282_);
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2575_ = 1;
struct lean_results_1 _res = {v___y_2514_, v_tag_2575_};
return _res;
}
}
}
else
{
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_a_2249_ = v___x_2261_;
goto v___jp_2248_;
}
v___jp_2262_:
{
uint8_t v_emptyType_2269_; 
v_emptyType_2269_ = lean_ctor_get_uint8(v_config_2223_, sizeof(void*)*1 + 1);
if (v_emptyType_2269_ == 0)
{
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_a_2249_ = v___x_2261_;
goto v___jp_2248_;
}
else
{
if (v___y_2264_ == 0)
{
if (v___y_2263_ == 0)
{
lean_object* v_searchFuel_2270_; lean_object* v___x_2271_; lean_object* v___y_2272_; uint8_t v___y_2273_; 
v_searchFuel_2270_ = lean_ctor_get(v_config_2223_, 0);
v___x_2271_ = l_Lean_LocalDecl_fvarId(v_val_2256_);
lean_dec(v_val_2256_);
lean_inc(v_searchFuel_2270_);
lean_inc(v_mvarId_2224_);
{
struct lean_results_1 _res = l_Lean_Meta_elimEmptyInductive(v_mvarId_2224_, v___x_2271_, v_searchFuel_2270_, v___y_2265_, v___y_2266_, v___y_2267_, v___y_2268_);
v___y_2272_ = _res.v0;
v___y_2273_ = _res.v1;
}
if (v___y_2273_ == 0)
{
uint8_t v___x_2274_; 
v___x_2274_ = lean_unbox(v___y_2272_);
lean_dec(v___y_2272_);
if (v___x_2274_ == 0)
{
lean_del_object(v___x_2258_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_a_2249_ = v___x_2261_;
goto v___jp_2248_;
}
else
{
lean_object* v___x_2275_; lean_object* v___x_2277_; 
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v___x_2275_ = lean_box(v___x_2234_);
if (v_isShared_2259_ == 0)
{
lean_ctor_set(v___x_2258_, 0, v___x_2275_);
v___x_2277_ = v___x_2258_;
goto v_reusejp_2276_;
}
else
{
lean_object* v_reuseFailAlloc_2279_; 
v_reuseFailAlloc_2279_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2279_, 0, v___x_2275_);
v___x_2277_ = v_reuseFailAlloc_2279_;
goto v_reusejp_2276_;
}
v_reusejp_2276_:
{
lean_object* v___x_2278_; 
v___x_2278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2278_, 0, v___x_2277_);
lean_ctor_set(v___x_2278_, 1, v___x_2260_);
v_a_2241_ = v___x_2278_;
goto v___jp_2240_;
}
}
}
else
{
uint8_t v_tag_2280_; 
lean_del_object(v___x_2258_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
lean_dec(v_mvarId_2224_);
lean_dec_ref(v_config_2223_);
v_tag_2280_ = 1;
struct lean_results_1 _res = {v___y_2272_, v_tag_2280_};
return _res;
}
}
else
{
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_a_2249_ = v___x_2261_;
goto v___jp_2248_;
}
}
else
{
lean_del_object(v___x_2258_);
lean_dec(v_val_2256_);
lean_del_object(v___x_2238_);
lean_dec(v_snd_2236_);
v_a_2249_ = v___x_2261_;
goto v___jp_2248_;
}
}
}
}
}
else
{
lean_del_object(v___x_2238_);
v_a_2249_ = v_snd_2236_;
goto v___jp_2248_;
}
v___jp_2240_:
{
lean_object* v___x_2242_; lean_object* v___x_2244_; 
v___x_2242_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2242_, 0, v_a_2241_);
if (v_isShared_2239_ == 0)
{
lean_ctor_set(v___x_2238_, 0, v___x_2242_);
v___x_2244_ = v___x_2238_;
goto v_reusejp_2243_;
}
else
{
lean_object* v_reuseFailAlloc_2246_; 
v_reuseFailAlloc_2246_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2246_, 0, v___x_2242_);
lean_ctor_set(v_reuseFailAlloc_2246_, 1, v_snd_2236_);
v___x_2244_ = v_reuseFailAlloc_2246_;
goto v_reusejp_2243_;
}
v_reusejp_2243_:
{
uint8_t v_tag_2245_; 
v_tag_2245_ = 0;
struct lean_results_1 _res = {v___x_2244_, v_tag_2245_};
return _res;
}
}
v___jp_2248_:
{
lean_object* v___x_2250_; size_t v___x_2251_; size_t v___x_2252_; 
v___x_2250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2250_, 0, v___x_2247_);
lean_ctor_set(v___x_2250_, 1, v_a_2249_);
v___x_2251_ = ((size_t)1ULL);
v___x_2252_ = lean_usize_add(v_i_2227_, v___x_2251_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7(v_config_2223_, v_mvarId_2224_, v_as_2225_, v_sz_2226_, v___x_2252_, v___x_2250_, v___y_2229_, v___y_2230_, v___y_2231_, v___y_2232_);
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3___boxed(lean_object* v_config_2608_, lean_object* v_mvarId_2609_, lean_object* v_as_2610_, lean_object* v_sz_2611_, lean_object* v_i_2612_, lean_object* v_b_2613_, lean_object* v___y_2614_, lean_object* v___y_2615_, lean_object* v___y_2616_, lean_object* v___y_2617_, lean_object* v___y_2618_){
_start:
{
size_t v_sz_boxed_2619_; size_t v_i_boxed_2620_; lean_object* v_res_2621_; 
v_sz_boxed_2619_ = lean_unbox_usize(v_sz_2611_);
lean_dec(v_sz_2611_);
v_i_boxed_2620_ = lean_unbox_usize(v_i_2612_);
lean_dec(v_i_2612_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3(v_config_2608_, v_mvarId_2609_, v_as_2610_, v_sz_boxed_2619_, v_i_boxed_2620_, v_b_2613_, v___y_2614_, v___y_2615_, v___y_2616_, v___y_2617_);
v_res_2621_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2621_, 0, _res.v0);
}
lean_dec(v___y_2617_);
lean_dec_ref(v___y_2616_);
lean_dec(v___y_2615_);
lean_dec_ref(v___y_2614_);
lean_dec_ref(v_as_2610_);
return v_res_2621_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7(lean_object* v_config_2625_, lean_object* v_mvarId_2626_, lean_object* v_as_2627_, size_t v_sz_2628_, size_t v_i_2629_, lean_object* v_b_2630_, lean_object* v___y_2631_, lean_object* v___y_2632_, lean_object* v___y_2633_, lean_object* v___y_2634_){
_start:
{
uint8_t v___x_2636_; 
v___x_2636_ = lean_usize_dec_lt(v_i_2629_, v_sz_2628_);
if (v___x_2636_ == 0)
{
uint8_t v_tag_2637_; 
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2637_ = 0;
struct lean_results_1 _res = {v_b_2630_, v_tag_2637_};
return _res;
}
else
{
lean_object* v_snd_2638_; lean_object* v___x_2640_; uint8_t v_isShared_2641_; uint8_t v_isSharedCheck_3034_; 
v_snd_2638_ = lean_ctor_get(v_b_2630_, 1);
v_isSharedCheck_3034_ = !lean_is_exclusive(v_b_2630_);
if (v_isSharedCheck_3034_ == 0)
{
lean_object* v_unused_3035_; 
v_unused_3035_ = lean_ctor_get(v_b_2630_, 0);
lean_dec(v_unused_3035_);
v___x_2640_ = v_b_2630_;
v_isShared_2641_ = v_isSharedCheck_3034_;
goto v_resetjp_2639_;
}
else
{
lean_inc(v_snd_2638_);
lean_dec(v_b_2630_);
v___x_2640_ = lean_box(0);
v_isShared_2641_ = v_isSharedCheck_3034_;
goto v_resetjp_2639_;
}
v_resetjp_2639_:
{
lean_object* v_a_2643_; lean_object* v___x_2649_; lean_object* v_a_2651_; lean_object* v_a_2657_; 
v___x_2649_ = lean_box(0);
v_a_2657_ = lean_array_uget(v_as_2627_, v_i_2629_);
if (!lean_is_scalar(v_a_2657_))
{
lean_object* v_val_2658_; lean_object* v___x_2660_; uint8_t v_isShared_2661_; uint8_t v_isSharedCheck_3033_; 
v_val_2658_ = lean_ctor_get(v_a_2657_, 0);
v_isSharedCheck_3033_ = !lean_is_exclusive(v_a_2657_);
if (v_isSharedCheck_3033_ == 0)
{
v___x_2660_ = v_a_2657_;
v_isShared_2661_ = v_isSharedCheck_3033_;
goto v_resetjp_2659_;
}
else
{
lean_inc(v_val_2658_);
lean_dec(v_a_2657_);
v___x_2660_ = lean_box(0);
v_isShared_2661_ = v_isSharedCheck_3033_;
goto v_resetjp_2659_;
}
v_resetjp_2659_:
{
lean_object* v___x_2662_; lean_object* v___x_2663_; uint8_t v___y_2665_; uint8_t v___y_2666_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; uint8_t v___x_2684_; 
v___x_2662_ = lean_box(0);
v___x_2663_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0));
v___x_2684_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2658_);
if (v___x_2684_ == 0)
{
lean_object* v___x_2685_; uint8_t v___y_2687_; uint8_t v___y_2688_; lean_object* v___y_2689_; lean_object* v___y_2690_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v___y_2704_; uint8_t v___y_2705_; lean_object* v___y_2706_; lean_object* v___y_2707_; uint8_t v___y_2708_; lean_object* v___y_2709_; lean_object* v_a_2710_; lean_object* v___y_2716_; uint8_t v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; uint8_t v___y_2721_; lean_object* v___y_2722_; lean_object* v___y_2723_; lean_object* v___y_2724_; lean_object* v___y_2739_; uint8_t v___y_2740_; lean_object* v___y_2741_; lean_object* v___y_2742_; lean_object* v___y_2743_; uint8_t v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2746_; uint8_t v___y_2759_; uint8_t v_isHEq_2760_; lean_object* v___y_2761_; lean_object* v___y_2762_; lean_object* v___y_2763_; lean_object* v___y_2764_; uint8_t v_isEq_2794_; lean_object* v___y_2795_; lean_object* v___y_2796_; lean_object* v___y_2797_; lean_object* v___y_2798_; lean_object* v___y_2867_; lean_object* v___y_2868_; lean_object* v___y_2869_; lean_object* v___y_2870_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; lean_object* v___y_2997_; uint8_t v___y_2998_; 
v___x_2685_ = l_Lean_LocalDecl_type(v_val_2658_);
lean_inc_ref(v___x_2685_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNot_x3f(v___x_2685_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_2997_ = _res.v0;
v___y_2998_ = _res.v1;
}
if (v___y_2998_ == 0)
{
if (lean_obj_tag(v___y_2997_) == 1)
{
lean_object* v_val_2999_; lean_object* v___x_3001_; uint8_t v_isShared_3002_; uint8_t v_isSharedCheck_3031_; 
v_val_2999_ = lean_ctor_get(v___y_2997_, 0);
v_isSharedCheck_3031_ = !lean_is_exclusive(v___y_2997_);
if (v_isSharedCheck_3031_ == 0)
{
v___x_3001_ = v___y_2997_;
v_isShared_3002_ = v_isSharedCheck_3031_;
goto v_resetjp_3000_;
}
else
{
lean_inc(v_val_2999_);
lean_dec(v___y_2997_);
v___x_3001_ = lean_box(0);
v_isShared_3002_ = v_isSharedCheck_3031_;
goto v_resetjp_3000_;
}
v_resetjp_3000_:
{
lean_object* v___y_3003_; uint8_t v___y_3004_; 
{
struct lean_results_1 _res = l_Lean_Meta_findLocalDeclWithType_x3f(v_val_2999_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_3003_ = _res.v0;
v___y_3004_ = _res.v1;
}
if (v___y_3004_ == 0)
{
if (lean_obj_tag(v___y_3003_) == 1)
{
lean_object* v_val_3005_; lean_object* v___x_3007_; uint8_t v_isShared_3008_; uint8_t v_isSharedCheck_3029_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec_ref(v_config_2625_);
v_val_3005_ = lean_ctor_get(v___y_3003_, 0);
v_isSharedCheck_3029_ = !lean_is_exclusive(v___y_3003_);
if (v_isSharedCheck_3029_ == 0)
{
v___x_3007_ = v___y_3003_;
v_isShared_3008_ = v_isSharedCheck_3029_;
goto v_resetjp_3006_;
}
else
{
lean_inc(v_val_3005_);
lean_dec(v___y_3003_);
v___x_3007_ = lean_box(0);
v_isShared_3008_ = v_isSharedCheck_3029_;
goto v_resetjp_3006_;
}
v_resetjp_3006_:
{
lean_object* v___y_3009_; uint8_t v___y_3010_; 
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2626_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_3009_ = _res.v0;
v___y_3010_ = _res.v1;
}
if (v___y_3010_ == 0)
{
lean_object* v___x_3011_; lean_object* v___x_3012_; lean_object* v___x_3013_; lean_object* v___y_3014_; uint8_t v___y_3015_; 
v___x_3011_ = l_Lean_LocalDecl_toExpr(v_val_2658_);
v___x_3012_ = l_Lean_mkFVar(v_val_3005_);
v___x_3013_ = l_Lean_Expr_app___override(v___x_3011_, v___x_3012_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v___y_3009_, v___x_3013_, v___y_2631_, v___y_2632_, v___y_2633_, v___y_2634_);
v___y_3014_ = _res.v0;
v___y_3015_ = _res.v1;
}
if (v___y_3015_ == 0)
{
lean_object* v___y_3016_; uint8_t v___y_3017_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2626_, v___y_3014_, v___y_2632_);
v___y_3016_ = _res.v0;
v___y_3017_ = _res.v1;
}
if (v___y_3017_ == 0)
{
lean_object* v___x_3018_; lean_object* v___x_3020_; 
lean_dec(v___y_3016_);
v___x_3018_ = lean_box(v___x_2636_);
if (v_isShared_3008_ == 0)
{
lean_ctor_set(v___x_3007_, 0, v___x_3018_);
v___x_3020_ = v___x_3007_;
goto v_reusejp_3019_;
}
else
{
lean_object* v_reuseFailAlloc_3025_; 
v_reuseFailAlloc_3025_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3025_, 0, v___x_3018_);
v___x_3020_ = v_reuseFailAlloc_3025_;
goto v_reusejp_3019_;
}
v_reusejp_3019_:
{
lean_object* v___x_3021_; lean_object* v___x_3023_; 
v___x_3021_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3021_, 0, v___x_3020_);
lean_ctor_set(v___x_3021_, 1, v___x_2662_);
if (v_isShared_3002_ == 0)
{
lean_ctor_set_tag(v___x_3001_, 0);
lean_ctor_set(v___x_3001_, 0, v___x_3021_);
v___x_3023_ = v___x_3001_;
goto v_reusejp_3022_;
}
else
{
lean_object* v_reuseFailAlloc_3024_; 
v_reuseFailAlloc_3024_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3024_, 0, v___x_3021_);
v___x_3023_ = v_reuseFailAlloc_3024_;
goto v_reusejp_3022_;
}
v_reusejp_3022_:
{
v_a_2643_ = v___x_3023_;
goto v___jp_2642_;
}
}
}
else
{
uint8_t v_tag_3026_; 
lean_del_object(v___x_3007_);
lean_del_object(v___x_3001_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_tag_3026_ = 1;
struct lean_results_1 _res = {v___y_3016_, v_tag_3026_};
return _res;
}
}
else
{
uint8_t v_tag_3027_; 
lean_del_object(v___x_3007_);
lean_del_object(v___x_3001_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_3027_ = 1;
struct lean_results_1 _res = {v___y_3014_, v_tag_3027_};
return _res;
}
}
else
{
uint8_t v_tag_3028_; 
lean_del_object(v___x_3007_);
lean_dec(v_val_3005_);
lean_del_object(v___x_3001_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_3028_ = 1;
struct lean_results_1 _res = {v___y_3009_, v_tag_3028_};
return _res;
}
}
}
else
{
lean_dec(v___y_3003_);
lean_del_object(v___x_3001_);
v___y_2929_ = v___y_2631_;
v___y_2930_ = v___y_2632_;
v___y_2931_ = v___y_2633_;
v___y_2932_ = v___y_2634_;
goto v___jp_2928_;
}
}
else
{
uint8_t v_tag_3030_; 
lean_del_object(v___x_3001_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_3030_ = 1;
struct lean_results_1 _res = {v___y_3003_, v_tag_3030_};
return _res;
}
}
}
else
{
lean_dec(v___y_2997_);
v___y_2929_ = v___y_2631_;
v___y_2930_ = v___y_2632_;
v___y_2931_ = v___y_2633_;
v___y_2932_ = v___y_2634_;
goto v___jp_2928_;
}
}
else
{
uint8_t v_tag_3032_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_3032_ = 1;
struct lean_results_1 _res = {v___y_2997_, v_tag_3032_};
return _res;
}
v___jp_2686_:
{
uint8_t v_genDiseq_2693_; 
v_genDiseq_2693_ = lean_ctor_get_uint8(v_config_2625_, sizeof(void*)*1 + 2);
if (v_genDiseq_2693_ == 0)
{
lean_dec_ref(v___x_2685_);
v___y_2665_ = v___y_2687_;
v___y_2666_ = v___y_2688_;
v___y_2667_ = v___y_2689_;
v___y_2668_ = v___y_2690_;
v___y_2669_ = v___y_2691_;
v___y_2670_ = v___y_2692_;
goto v___jp_2664_;
}
else
{
uint8_t v___x_2694_; 
v___x_2694_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___x_2685_);
lean_dec_ref(v___x_2685_);
if (v___x_2694_ == 0)
{
v___y_2665_ = v___y_2687_;
v___y_2666_ = v___y_2688_;
v___y_2667_ = v___y_2689_;
v___y_2668_ = v___y_2690_;
v___y_2669_ = v___y_2691_;
v___y_2670_ = v___y_2692_;
goto v___jp_2664_;
}
else
{
lean_object* v___y_2695_; uint8_t v___y_2696_; 
lean_inc(v_val_2658_);
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_Meta_processGenDiseq(v_mvarId_2626_, v_val_2658_, v___y_2689_, v___y_2690_, v___y_2691_, v___y_2692_);
v___y_2695_ = _res.v0;
v___y_2696_ = _res.v1;
}
if (v___y_2696_ == 0)
{
uint8_t v___x_2697_; 
v___x_2697_ = lean_unbox(v___y_2695_);
lean_dec(v___y_2695_);
if (v___x_2697_ == 0)
{
v___y_2665_ = v___y_2687_;
v___y_2666_ = v___y_2688_;
v___y_2667_ = v___y_2689_;
v___y_2668_ = v___y_2690_;
v___y_2669_ = v___y_2691_;
v___y_2670_ = v___y_2692_;
goto v___jp_2664_;
}
else
{
lean_object* v___x_2698_; lean_object* v___x_2699_; lean_object* v___x_2700_; lean_object* v___x_2701_; 
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v___x_2698_ = lean_box(v___x_2636_);
v___x_2699_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2699_, 0, v___x_2698_);
v___x_2700_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2700_, 0, v___x_2699_);
lean_ctor_set(v___x_2700_, 1, v___x_2662_);
v___x_2701_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2701_, 0, v___x_2700_);
v_a_2643_ = v___x_2701_;
goto v___jp_2642_;
}
}
else
{
uint8_t v_tag_2702_; 
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2702_ = 1;
struct lean_results_1 _res = {v___y_2695_, v_tag_2702_};
return _res;
}
}
}
}
v___jp_2703_:
{
uint8_t v___x_2711_; 
v___x_2711_ = l_Lean_Exception_isInterrupt(v_a_2710_);
if (v___x_2711_ == 0)
{
uint8_t v___x_2712_; 
lean_inc_ref(v_a_2710_);
v___x_2712_ = l_Lean_Exception_isRuntime(v_a_2710_);
if (v___x_2712_ == 0)
{
lean_dec_ref(v_a_2710_);
v___y_2687_ = v___y_2705_;
v___y_2688_ = v___y_2708_;
v___y_2689_ = v___y_2704_;
v___y_2690_ = v___y_2707_;
v___y_2691_ = v___y_2709_;
v___y_2692_ = v___y_2706_;
goto v___jp_2686_;
}
else
{
uint8_t v_tag_2713_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2713_ = 1;
struct lean_results_1 _res = {v_a_2710_, v_tag_2713_};
return _res;
}
}
else
{
uint8_t v_tag_2714_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2714_ = 1;
struct lean_results_1 _res = {v_a_2710_, v_tag_2714_};
return _res;
}
}
v___jp_2715_:
{
lean_object* v___x_2725_; lean_object* v___x_2726_; lean_object* v___y_2727_; uint8_t v___y_2728_; 
v___x_2725_ = lean_array_push(v___y_2724_, v___y_2723_);
lean_inc_ref(v___y_2718_);
v___x_2726_ = l_Lean_mkAppN(v___y_2718_, v___x_2725_);
lean_dec_ref(v___x_2725_);
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2626_, v___y_2716_, v___y_2720_, v___y_2722_, v___y_2719_);
v___y_2727_ = _res.v0;
v___y_2728_ = _res.v1;
}
if (v___y_2728_ == 0)
{
lean_object* v___x_2729_; lean_object* v___y_2730_; uint8_t v___y_2731_; 
lean_inc(v_val_2658_);
v___x_2729_ = l_Lean_LocalDecl_toExpr(v_val_2658_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2727_, v___x_2729_, v___x_2726_, v___y_2716_, v___y_2720_, v___y_2722_, v___y_2719_);
v___y_2730_ = _res.v0;
v___y_2731_ = _res.v1;
}
if (v___y_2731_ == 0)
{
lean_object* v___y_2732_; uint8_t v___y_2733_; 
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2626_, v___y_2730_, v___y_2720_);
v___y_2732_ = _res.v0;
v___y_2733_ = _res.v1;
}
if (v___y_2733_ == 0)
{
lean_object* v___x_2734_; lean_object* v___x_2735_; lean_object* v___x_2736_; lean_object* v___x_2737_; 
lean_dec(v___y_2732_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v___x_2734_ = lean_box(v___x_2636_);
v___x_2735_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2734_);
v___x_2736_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2736_, 0, v___x_2735_);
lean_ctor_set(v___x_2736_, 1, v___x_2662_);
v___x_2737_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2737_, 0, v___x_2736_);
v_a_2643_ = v___x_2737_;
goto v___jp_2642_;
}
else
{
v___y_2704_ = v___y_2716_;
v___y_2705_ = v___y_2717_;
v___y_2706_ = v___y_2719_;
v___y_2707_ = v___y_2720_;
v___y_2708_ = v___y_2721_;
v___y_2709_ = v___y_2722_;
v_a_2710_ = v___y_2732_;
goto v___jp_2703_;
}
}
else
{
v___y_2704_ = v___y_2716_;
v___y_2705_ = v___y_2717_;
v___y_2706_ = v___y_2719_;
v___y_2707_ = v___y_2720_;
v___y_2708_ = v___y_2721_;
v___y_2709_ = v___y_2722_;
v_a_2710_ = v___y_2730_;
goto v___jp_2703_;
}
}
else
{
lean_dec_ref(v___x_2726_);
v___y_2704_ = v___y_2716_;
v___y_2705_ = v___y_2717_;
v___y_2706_ = v___y_2719_;
v___y_2707_ = v___y_2720_;
v___y_2708_ = v___y_2721_;
v___y_2709_ = v___y_2722_;
v_a_2710_ = v___y_2727_;
goto v___jp_2703_;
}
}
v___jp_2738_:
{
if (lean_ptr_tag(v___y_2746_) == 0)
{
lean_object* v_a_2747_; lean_object* v___x_2748_; uint8_t v___x_2749_; 
v_a_2747_ = lean_ctor_get(v___y_2746_, 0);
lean_inc(v_a_2747_);
lean_dec_ref_known(v___y_2746_, 1);
v___x_2748_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3));
v___x_2749_ = l_Lean_Expr_isConstOf(v_a_2747_, v___x_2748_);
lean_dec(v_a_2747_);
if (v___x_2749_ == 0)
{
lean_dec_ref(v___y_2742_);
v___y_2687_ = v___y_2740_;
v___y_2688_ = v___y_2744_;
v___y_2689_ = v___y_2739_;
v___y_2690_ = v___y_2743_;
v___y_2691_ = v___y_2745_;
v___y_2692_ = v___y_2741_;
goto v___jp_2686_;
}
else
{
lean_object* v___y_2750_; uint8_t v___y_2751_; 
lean_inc_ref(v___y_2742_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___y_2742_, v___y_2739_, v___y_2743_, v___y_2745_, v___y_2741_);
v___y_2750_ = _res.v0;
v___y_2751_ = _res.v1;
}
if (v___y_2751_ == 0)
{
lean_object* v___x_2752_; uint8_t v___x_2753_; 
v___x_2752_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6);
v___x_2753_ = l_Lean_Expr_isApp(v___y_2742_);
if (v___x_2753_ == 0)
{
lean_object* v___x_2754_; 
lean_dec_ref(v___y_2742_);
v___x_2754_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7));
v___y_2716_ = v___y_2739_;
v___y_2717_ = v___y_2740_;
v___y_2718_ = v___x_2752_;
v___y_2719_ = v___y_2741_;
v___y_2720_ = v___y_2743_;
v___y_2721_ = v___y_2744_;
v___y_2722_ = v___y_2745_;
v___y_2723_ = v___y_2750_;
v___y_2724_ = v___x_2754_;
goto v___jp_2715_;
}
else
{
lean_object* v___x_2755_; lean_object* v___x_2756_; 
v___x_2755_ = l_Lean_Expr_getAppNumArgs(v___y_2742_);
v___x_2756_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2755_, v___y_2742_);
lean_dec_ref(v___y_2742_);
lean_dec(v___x_2755_);
v___y_2716_ = v___y_2739_;
v___y_2717_ = v___y_2740_;
v___y_2718_ = v___x_2752_;
v___y_2719_ = v___y_2741_;
v___y_2720_ = v___y_2743_;
v___y_2721_ = v___y_2744_;
v___y_2722_ = v___y_2745_;
v___y_2723_ = v___y_2750_;
v___y_2724_ = v___x_2756_;
goto v___jp_2715_;
}
}
else
{
lean_dec_ref(v___y_2742_);
v___y_2704_ = v___y_2739_;
v___y_2705_ = v___y_2740_;
v___y_2706_ = v___y_2741_;
v___y_2707_ = v___y_2743_;
v___y_2708_ = v___y_2744_;
v___y_2709_ = v___y_2745_;
v_a_2710_ = v___y_2750_;
goto v___jp_2703_;
}
}
}
else
{
lean_object* v_a_2757_; 
lean_dec_ref(v___y_2742_);
v_a_2757_ = lean_ctor_get(v___y_2746_, 0);
lean_inc(v_a_2757_);
lean_dec_ref_known(v___y_2746_, 1);
v___y_2704_ = v___y_2739_;
v___y_2705_ = v___y_2740_;
v___y_2706_ = v___y_2741_;
v___y_2707_ = v___y_2743_;
v___y_2708_ = v___y_2744_;
v___y_2709_ = v___y_2745_;
v_a_2710_ = v_a_2757_;
goto v___jp_2703_;
}
}
v___jp_2758_:
{
uint8_t v_useDecide_2765_; 
v_useDecide_2765_ = lean_ctor_get_uint8(v_config_2625_, sizeof(void*)*1);
if (v_useDecide_2765_ == 0)
{
v___y_2687_ = v___y_2759_;
v___y_2688_ = v_isHEq_2760_;
v___y_2689_ = v___y_2761_;
v___y_2690_ = v___y_2762_;
v___y_2691_ = v___y_2763_;
v___y_2692_ = v___y_2764_;
goto v___jp_2686_;
}
else
{
uint8_t v___x_2766_; 
v___x_2766_ = l_Lean_Expr_hasFVar(v___x_2685_);
if (v___x_2766_ == 0)
{
lean_object* v___y_2767_; uint8_t v___y_2768_; 
lean_inc_ref(v___x_2685_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_2685_, v___y_2762_);
v___y_2767_ = _res.v0;
v___y_2768_ = _res.v1;
}
if (v___y_2768_ == 0)
{
uint8_t v___x_2769_; 
v___x_2769_ = l_Lean_Expr_hasMVar(v___y_2767_);
if (v___x_2769_ == 0)
{
uint8_t v___x_2770_; 
v___x_2770_ = l_Lean_Expr_hasFVar(v___y_2767_);
lean_dec(v___y_2767_);
if (v___x_2770_ == 0)
{
lean_object* v___y_2771_; uint8_t v___y_2772_; 
lean_inc_ref(v___x_2685_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecide(v___x_2685_, v___y_2761_, v___y_2762_, v___y_2763_, v___y_2764_);
v___y_2771_ = _res.v0;
v___y_2772_ = _res.v1;
}
if (v___y_2772_ == 0)
{
lean_object* v___x_2773_; uint8_t v_transparency_2774_; uint8_t v___x_2775_; uint8_t v___x_2776_; 
v___x_2773_ = l_Lean_Meta_Context_config(v___y_2761_);
v_transparency_2774_ = lean_ctor_get_uint8(v___x_2773_, 9);
lean_dec_ref(v___x_2773_);
v___x_2775_ = 1;
v___x_2776_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2774_, v___x_2775_);
if (v___x_2776_ == 0)
{
lean_object* v_keyedConfig_2777_; uint8_t v_trackZetaDelta_2778_; lean_object* v_zetaDeltaSet_2779_; lean_object* v_lctx_2780_; lean_object* v_localInstances_2781_; lean_object* v_defEqCtx_x3f_2782_; lean_object* v_synthPendingDepth_2783_; lean_object* v_customCanUnfoldPredicate_x3f_2784_; uint8_t v_univApprox_2785_; uint8_t v_inTypeClassResolution_2786_; uint8_t v_cacheInferType_2787_; lean_object* v___x_2788_; lean_object* v___x_2789_; lean_object* v___x_2790_; 
v_keyedConfig_2777_ = lean_ctor_get(v___y_2761_, 0);
v_trackZetaDelta_2778_ = lean_ctor_get_uint8(v___y_2761_, sizeof(void*)*7);
v_zetaDeltaSet_2779_ = lean_ctor_get(v___y_2761_, 1);
v_lctx_2780_ = lean_ctor_get(v___y_2761_, 2);
v_localInstances_2781_ = lean_ctor_get(v___y_2761_, 3);
v_defEqCtx_x3f_2782_ = lean_ctor_get(v___y_2761_, 4);
v_synthPendingDepth_2783_ = lean_ctor_get(v___y_2761_, 5);
v_customCanUnfoldPredicate_x3f_2784_ = lean_ctor_get(v___y_2761_, 6);
v_univApprox_2785_ = lean_ctor_get_uint8(v___y_2761_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2786_ = lean_ctor_get_uint8(v___y_2761_, sizeof(void*)*7 + 2);
v_cacheInferType_2787_ = lean_ctor_get_uint8(v___y_2761_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2777_);
v___x_2788_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2775_, v_keyedConfig_2777_);
lean_inc(v_customCanUnfoldPredicate_x3f_2784_);
lean_inc(v_synthPendingDepth_2783_);
lean_inc(v_defEqCtx_x3f_2782_);
lean_inc_ref(v_localInstances_2781_);
lean_inc_ref(v_lctx_2780_);
lean_inc(v_zetaDeltaSet_2779_);
v___x_2789_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2789_, 0, v___x_2788_);
lean_ctor_set(v___x_2789_, 1, v_zetaDeltaSet_2779_);
lean_ctor_set(v___x_2789_, 2, v_lctx_2780_);
lean_ctor_set(v___x_2789_, 3, v_localInstances_2781_);
lean_ctor_set(v___x_2789_, 4, v_defEqCtx_x3f_2782_);
lean_ctor_set(v___x_2789_, 5, v_synthPendingDepth_2783_);
lean_ctor_set(v___x_2789_, 6, v_customCanUnfoldPredicate_x3f_2784_);
lean_ctor_set_uint8(v___x_2789_, sizeof(void*)*7, v_trackZetaDelta_2778_);
lean_ctor_set_uint8(v___x_2789_, sizeof(void*)*7 + 1, v_univApprox_2785_);
lean_ctor_set_uint8(v___x_2789_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2786_);
lean_ctor_set_uint8(v___x_2789_, sizeof(void*)*7 + 3, v_cacheInferType_2787_);
lean_inc(v___y_2771_);
v___x_2790_ = lean_whnf(v___y_2771_, v___x_2789_, v___y_2762_, v___y_2763_, v___y_2764_);
lean_dec_ref_known(v___x_2789_, 7);
v___y_2739_ = v___y_2761_;
v___y_2740_ = v___y_2759_;
v___y_2741_ = v___y_2764_;
v___y_2742_ = v___y_2771_;
v___y_2743_ = v___y_2762_;
v___y_2744_ = v_isHEq_2760_;
v___y_2745_ = v___y_2763_;
v___y_2746_ = v___x_2790_;
goto v___jp_2738_;
}
else
{
lean_object* v___x_2791_; 
lean_inc(v___y_2771_);
v___x_2791_ = lean_whnf(v___y_2771_, v___y_2761_, v___y_2762_, v___y_2763_, v___y_2764_);
v___y_2739_ = v___y_2761_;
v___y_2740_ = v___y_2759_;
v___y_2741_ = v___y_2764_;
v___y_2742_ = v___y_2771_;
v___y_2743_ = v___y_2762_;
v___y_2744_ = v_isHEq_2760_;
v___y_2745_ = v___y_2763_;
v___y_2746_ = v___x_2791_;
goto v___jp_2738_;
}
}
else
{
v___y_2704_ = v___y_2761_;
v___y_2705_ = v___y_2759_;
v___y_2706_ = v___y_2764_;
v___y_2707_ = v___y_2762_;
v___y_2708_ = v_isHEq_2760_;
v___y_2709_ = v___y_2763_;
v_a_2710_ = v___y_2771_;
goto v___jp_2703_;
}
}
else
{
v___y_2687_ = v___y_2759_;
v___y_2688_ = v_isHEq_2760_;
v___y_2689_ = v___y_2761_;
v___y_2690_ = v___y_2762_;
v___y_2691_ = v___y_2763_;
v___y_2692_ = v___y_2764_;
goto v___jp_2686_;
}
}
else
{
lean_dec(v___y_2767_);
v___y_2687_ = v___y_2759_;
v___y_2688_ = v_isHEq_2760_;
v___y_2689_ = v___y_2761_;
v___y_2690_ = v___y_2762_;
v___y_2691_ = v___y_2763_;
v___y_2692_ = v___y_2764_;
goto v___jp_2686_;
}
}
else
{
uint8_t v_tag_2792_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2792_ = 1;
struct lean_results_1 _res = {v___y_2767_, v_tag_2792_};
return _res;
}
}
else
{
v___y_2687_ = v___y_2759_;
v___y_2688_ = v_isHEq_2760_;
v___y_2689_ = v___y_2761_;
v___y_2690_ = v___y_2762_;
v___y_2691_ = v___y_2763_;
v___y_2692_ = v___y_2764_;
goto v___jp_2686_;
}
}
}
v___jp_2793_:
{
lean_object* v___y_2799_; uint8_t v___y_2800_; 
lean_inc_ref(v___x_2685_);
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v___x_2685_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2799_ = _res.v0;
v___y_2800_ = _res.v1;
}
if (v___y_2800_ == 0)
{
if (lean_obj_tag(v___y_2799_) == 1)
{
lean_object* v_val_2801_; lean_object* v_snd_2802_; lean_object* v_snd_2803_; lean_object* v_fst_2804_; lean_object* v_fst_2805_; lean_object* v_fst_2806_; lean_object* v_snd_2807_; lean_object* v___x_2809_; uint8_t v_isShared_2810_; uint8_t v_isSharedCheck_2864_; 
v_val_2801_ = lean_ctor_get(v___y_2799_, 0);
lean_inc(v_val_2801_);
lean_dec_ref_known(v___y_2799_, 1);
v_snd_2802_ = lean_ctor_get(v_val_2801_, 1);
lean_inc(v_snd_2802_);
v_snd_2803_ = lean_ctor_get(v_snd_2802_, 1);
lean_inc(v_snd_2803_);
v_fst_2804_ = lean_ctor_get(v_val_2801_, 0);
lean_inc(v_fst_2804_);
lean_dec(v_val_2801_);
v_fst_2805_ = lean_ctor_get(v_snd_2802_, 0);
lean_inc(v_fst_2805_);
lean_dec(v_snd_2802_);
v_fst_2806_ = lean_ctor_get(v_snd_2803_, 0);
v_snd_2807_ = lean_ctor_get(v_snd_2803_, 1);
v_isSharedCheck_2864_ = !lean_is_exclusive(v_snd_2803_);
if (v_isSharedCheck_2864_ == 0)
{
v___x_2809_ = v_snd_2803_;
v_isShared_2810_ = v_isSharedCheck_2864_;
goto v_resetjp_2808_;
}
else
{
lean_inc(v_snd_2807_);
lean_inc(v_fst_2806_);
lean_dec(v_snd_2803_);
v___x_2809_ = lean_box(0);
v_isShared_2810_ = v_isSharedCheck_2864_;
goto v_resetjp_2808_;
}
v_resetjp_2808_:
{
lean_object* v___y_2811_; uint8_t v___y_2812_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_fst_2805_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2811_ = _res.v0;
v___y_2812_ = _res.v1;
}
if (v___y_2812_ == 0)
{
if (lean_obj_tag(v___y_2811_) == 1)
{
lean_object* v_val_2813_; lean_object* v___x_2815_; uint8_t v_isShared_2816_; uint8_t v_isSharedCheck_2862_; 
v_val_2813_ = lean_ctor_get(v___y_2811_, 0);
v_isSharedCheck_2862_ = !lean_is_exclusive(v___y_2811_);
if (v_isSharedCheck_2862_ == 0)
{
v___x_2815_ = v___y_2811_;
v_isShared_2816_ = v_isSharedCheck_2862_;
goto v_resetjp_2814_;
}
else
{
lean_inc(v_val_2813_);
lean_dec(v___y_2811_);
v___x_2815_ = lean_box(0);
v_isShared_2816_ = v_isSharedCheck_2862_;
goto v_resetjp_2814_;
}
v_resetjp_2814_:
{
lean_object* v___y_2817_; uint8_t v___y_2818_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_snd_2807_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2817_ = _res.v0;
v___y_2818_ = _res.v1;
}
if (v___y_2818_ == 0)
{
if (lean_obj_tag(v___y_2817_) == 1)
{
lean_object* v_val_2819_; lean_object* v___x_2821_; uint8_t v_isShared_2822_; uint8_t v_isSharedCheck_2860_; 
v_val_2819_ = lean_ctor_get(v___y_2817_, 0);
v_isSharedCheck_2860_ = !lean_is_exclusive(v___y_2817_);
if (v_isSharedCheck_2860_ == 0)
{
v___x_2821_ = v___y_2817_;
v_isShared_2822_ = v_isSharedCheck_2860_;
goto v_resetjp_2820_;
}
else
{
lean_inc(v_val_2819_);
lean_dec(v___y_2817_);
v___x_2821_ = lean_box(0);
v_isShared_2822_ = v_isSharedCheck_2860_;
goto v_resetjp_2820_;
}
v_resetjp_2820_:
{
lean_object* v_toConstantVal_2823_; lean_object* v_induct_2824_; lean_object* v___y_2825_; uint8_t v___y_2826_; 
v_toConstantVal_2823_ = lean_ctor_get(v_val_2813_, 0);
lean_inc_ref(v_toConstantVal_2823_);
v_induct_2824_ = lean_ctor_get(v_val_2813_, 1);
lean_inc(v_induct_2824_);
lean_dec(v_val_2813_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_2824_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2825_ = _res.v0;
v___y_2826_ = _res.v1;
}
if (v___y_2826_ == 0)
{
lean_object* v_toConstantVal_2827_; lean_object* v_name_2828_; lean_object* v_name_2829_; uint8_t v___x_2830_; 
v_toConstantVal_2827_ = lean_ctor_get(v_val_2819_, 0);
lean_inc_ref(v_toConstantVal_2827_);
lean_dec(v_val_2819_);
v_name_2828_ = lean_ctor_get(v_toConstantVal_2823_, 0);
lean_inc(v_name_2828_);
lean_dec_ref(v_toConstantVal_2823_);
v_name_2829_ = lean_ctor_get(v_toConstantVal_2827_, 0);
lean_inc(v_name_2829_);
lean_dec_ref(v_toConstantVal_2827_);
v___x_2830_ = lean_name_eq(v_name_2828_, v_name_2829_);
lean_dec(v_name_2829_);
lean_dec(v_name_2828_);
if (v___x_2830_ == 0)
{
uint8_t v___x_2831_; 
v___x_2831_ = lean_unbox(v___y_2825_);
lean_dec(v___y_2825_);
if (v___x_2831_ == 0)
{
lean_del_object(v___x_2821_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
lean_dec(v_fst_2806_);
lean_dec(v_fst_2804_);
v___y_2759_ = v_isEq_2794_;
v_isHEq_2760_ = v___x_2636_;
v___y_2761_ = v___y_2795_;
v___y_2762_ = v___y_2796_;
v___y_2763_ = v___y_2797_;
v___y_2764_ = v___y_2798_;
goto v___jp_2758_;
}
else
{
lean_object* v___y_2832_; uint8_t v___y_2833_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_2804_, v_fst_2806_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2832_ = _res.v0;
v___y_2833_ = _res.v1;
}
if (v___y_2833_ == 0)
{
uint8_t v___x_2834_; 
v___x_2834_ = lean_unbox(v___y_2832_);
lean_dec(v___y_2832_);
if (v___x_2834_ == 0)
{
lean_del_object(v___x_2821_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
v___y_2759_ = v_isEq_2794_;
v_isHEq_2760_ = v___x_2636_;
v___y_2761_ = v___y_2795_;
v___y_2762_ = v___y_2796_;
v___y_2763_ = v___y_2797_;
v___y_2764_ = v___y_2798_;
goto v___jp_2758_;
}
else
{
lean_object* v___y_2835_; uint8_t v___y_2836_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec_ref(v_config_2625_);
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2626_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2835_ = _res.v0;
v___y_2836_ = _res.v1;
}
if (v___y_2836_ == 0)
{
lean_object* v___x_2837_; lean_object* v___y_2838_; uint8_t v___y_2839_; 
v___x_2837_ = l_Lean_LocalDecl_toExpr(v_val_2658_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_2837_, v___x_2636_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2838_ = _res.v0;
v___y_2839_ = _res.v1;
}
if (v___y_2839_ == 0)
{
lean_object* v___y_2840_; uint8_t v___y_2841_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_2835_, v___y_2838_, v___y_2795_, v___y_2796_, v___y_2797_, v___y_2798_);
v___y_2840_ = _res.v0;
v___y_2841_ = _res.v1;
}
if (v___y_2841_ == 0)
{
lean_object* v___y_2842_; uint8_t v___y_2843_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2626_, v___y_2840_, v___y_2796_);
v___y_2842_ = _res.v0;
v___y_2843_ = _res.v1;
}
if (v___y_2843_ == 0)
{
lean_object* v___x_2844_; lean_object* v___x_2846_; 
lean_dec(v___y_2842_);
v___x_2844_ = lean_box(v___x_2636_);
if (v_isShared_2822_ == 0)
{
lean_ctor_set(v___x_2821_, 0, v___x_2844_);
v___x_2846_ = v___x_2821_;
goto v_reusejp_2845_;
}
else
{
lean_object* v_reuseFailAlloc_2853_; 
v_reuseFailAlloc_2853_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2853_, 0, v___x_2844_);
v___x_2846_ = v_reuseFailAlloc_2853_;
goto v_reusejp_2845_;
}
v_reusejp_2845_:
{
lean_object* v___x_2848_; 
if (v_isShared_2810_ == 0)
{
lean_ctor_set(v___x_2809_, 1, v___x_2662_);
lean_ctor_set(v___x_2809_, 0, v___x_2846_);
v___x_2848_ = v___x_2809_;
goto v_reusejp_2847_;
}
else
{
lean_object* v_reuseFailAlloc_2852_; 
v_reuseFailAlloc_2852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2852_, 0, v___x_2846_);
lean_ctor_set(v_reuseFailAlloc_2852_, 1, v___x_2662_);
v___x_2848_ = v_reuseFailAlloc_2852_;
goto v_reusejp_2847_;
}
v_reusejp_2847_:
{
lean_object* v___x_2850_; 
if (v_isShared_2816_ == 0)
{
lean_ctor_set_tag(v___x_2815_, 0);
lean_ctor_set(v___x_2815_, 0, v___x_2848_);
v___x_2850_ = v___x_2815_;
goto v_reusejp_2849_;
}
else
{
lean_object* v_reuseFailAlloc_2851_; 
v_reuseFailAlloc_2851_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2851_, 0, v___x_2848_);
v___x_2850_ = v_reuseFailAlloc_2851_;
goto v_reusejp_2849_;
}
v_reusejp_2849_:
{
v_a_2643_ = v___x_2850_;
goto v___jp_2642_;
}
}
}
}
else
{
uint8_t v_tag_2854_; 
lean_del_object(v___x_2821_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_tag_2854_ = 1;
struct lean_results_1 _res = {v___y_2842_, v_tag_2854_};
return _res;
}
}
else
{
uint8_t v_tag_2855_; 
lean_del_object(v___x_2821_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2855_ = 1;
struct lean_results_1 _res = {v___y_2840_, v_tag_2855_};
return _res;
}
}
else
{
uint8_t v_tag_2856_; 
lean_dec(v___y_2835_);
lean_del_object(v___x_2821_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2856_ = 1;
struct lean_results_1 _res = {v___y_2838_, v_tag_2856_};
return _res;
}
}
else
{
uint8_t v_tag_2857_; 
lean_del_object(v___x_2821_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2857_ = 1;
struct lean_results_1 _res = {v___y_2835_, v_tag_2857_};
return _res;
}
}
}
else
{
uint8_t v_tag_2858_; 
lean_del_object(v___x_2821_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2858_ = 1;
struct lean_results_1 _res = {v___y_2832_, v_tag_2858_};
return _res;
}
}
}
else
{
lean_dec(v___y_2825_);
lean_del_object(v___x_2821_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
lean_dec(v_fst_2806_);
lean_dec(v_fst_2804_);
v___y_2759_ = v_isEq_2794_;
v_isHEq_2760_ = v___x_2636_;
v___y_2761_ = v___y_2795_;
v___y_2762_ = v___y_2796_;
v___y_2763_ = v___y_2797_;
v___y_2764_ = v___y_2798_;
goto v___jp_2758_;
}
}
else
{
uint8_t v_tag_2859_; 
lean_dec_ref(v_toConstantVal_2823_);
lean_del_object(v___x_2821_);
lean_dec(v_val_2819_);
lean_del_object(v___x_2815_);
lean_del_object(v___x_2809_);
lean_dec(v_fst_2806_);
lean_dec(v_fst_2804_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2859_ = 1;
struct lean_results_1 _res = {v___y_2825_, v_tag_2859_};
return _res;
}
}
}
else
{
lean_dec(v___y_2817_);
lean_del_object(v___x_2815_);
lean_dec(v_val_2813_);
lean_del_object(v___x_2809_);
lean_dec(v_fst_2806_);
lean_dec(v_fst_2804_);
v___y_2759_ = v_isEq_2794_;
v_isHEq_2760_ = v___x_2636_;
v___y_2761_ = v___y_2795_;
v___y_2762_ = v___y_2796_;
v___y_2763_ = v___y_2797_;
v___y_2764_ = v___y_2798_;
goto v___jp_2758_;
}
}
else
{
uint8_t v_tag_2861_; 
lean_del_object(v___x_2815_);
lean_dec(v_val_2813_);
lean_del_object(v___x_2809_);
lean_dec(v_fst_2806_);
lean_dec(v_fst_2804_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2861_ = 1;
struct lean_results_1 _res = {v___y_2817_, v_tag_2861_};
return _res;
}
}
}
else
{
lean_dec(v___y_2811_);
lean_del_object(v___x_2809_);
lean_dec(v_snd_2807_);
lean_dec(v_fst_2806_);
lean_dec(v_fst_2804_);
v___y_2759_ = v_isEq_2794_;
v_isHEq_2760_ = v___x_2636_;
v___y_2761_ = v___y_2795_;
v___y_2762_ = v___y_2796_;
v___y_2763_ = v___y_2797_;
v___y_2764_ = v___y_2798_;
goto v___jp_2758_;
}
}
else
{
uint8_t v_tag_2863_; 
lean_del_object(v___x_2809_);
lean_dec(v_snd_2807_);
lean_dec(v_fst_2806_);
lean_dec(v_fst_2804_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2863_ = 1;
struct lean_results_1 _res = {v___y_2811_, v_tag_2863_};
return _res;
}
}
}
else
{
lean_dec(v___y_2799_);
v___y_2759_ = v_isEq_2794_;
v_isHEq_2760_ = v___x_2684_;
v___y_2761_ = v___y_2795_;
v___y_2762_ = v___y_2796_;
v___y_2763_ = v___y_2797_;
v___y_2764_ = v___y_2798_;
goto v___jp_2758_;
}
}
else
{
uint8_t v_tag_2865_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2865_ = 1;
struct lean_results_1 _res = {v___y_2799_, v_tag_2865_};
return _res;
}
}
v___jp_2866_:
{
lean_object* v___y_2871_; uint8_t v___y_2872_; 
lean_inc_ref(v___x_2685_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_2685_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
v___y_2871_ = _res.v0;
v___y_2872_ = _res.v1;
}
if (v___y_2872_ == 0)
{
if (lean_obj_tag(v___y_2871_) == 1)
{
lean_object* v_val_2873_; lean_object* v_snd_2874_; lean_object* v_fst_2875_; lean_object* v_snd_2876_; lean_object* v___x_2878_; uint8_t v_isShared_2879_; uint8_t v_isSharedCheck_2926_; 
v_val_2873_ = lean_ctor_get(v___y_2871_, 0);
lean_inc(v_val_2873_);
lean_dec_ref_known(v___y_2871_, 1);
v_snd_2874_ = lean_ctor_get(v_val_2873_, 1);
lean_inc(v_snd_2874_);
lean_dec(v_val_2873_);
v_fst_2875_ = lean_ctor_get(v_snd_2874_, 0);
v_snd_2876_ = lean_ctor_get(v_snd_2874_, 1);
v_isSharedCheck_2926_ = !lean_is_exclusive(v_snd_2874_);
if (v_isSharedCheck_2926_ == 0)
{
v___x_2878_ = v_snd_2874_;
v_isShared_2879_ = v_isSharedCheck_2926_;
goto v_resetjp_2877_;
}
else
{
lean_inc(v_snd_2876_);
lean_inc(v_fst_2875_);
lean_dec(v_snd_2874_);
v___x_2878_ = lean_box(0);
v_isShared_2879_ = v_isSharedCheck_2926_;
goto v_resetjp_2877_;
}
v_resetjp_2877_:
{
lean_object* v___y_2880_; uint8_t v___y_2881_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_fst_2875_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
v___y_2880_ = _res.v0;
v___y_2881_ = _res.v1;
}
if (v___y_2881_ == 0)
{
if (lean_obj_tag(v___y_2880_) == 1)
{
lean_object* v_val_2882_; lean_object* v___x_2884_; uint8_t v_isShared_2885_; uint8_t v_isSharedCheck_2924_; 
v_val_2882_ = lean_ctor_get(v___y_2880_, 0);
v_isSharedCheck_2924_ = !lean_is_exclusive(v___y_2880_);
if (v_isSharedCheck_2924_ == 0)
{
v___x_2884_ = v___y_2880_;
v_isShared_2885_ = v_isSharedCheck_2924_;
goto v_resetjp_2883_;
}
else
{
lean_inc(v_val_2882_);
lean_dec(v___y_2880_);
v___x_2884_ = lean_box(0);
v_isShared_2885_ = v_isSharedCheck_2924_;
goto v_resetjp_2883_;
}
v_resetjp_2883_:
{
lean_object* v___y_2886_; uint8_t v___y_2887_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_snd_2876_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
v___y_2886_ = _res.v0;
v___y_2887_ = _res.v1;
}
if (v___y_2887_ == 0)
{
if (lean_obj_tag(v___y_2886_) == 1)
{
lean_object* v_val_2888_; lean_object* v___x_2890_; uint8_t v_isShared_2891_; uint8_t v_isSharedCheck_2922_; 
v_val_2888_ = lean_ctor_get(v___y_2886_, 0);
v_isSharedCheck_2922_ = !lean_is_exclusive(v___y_2886_);
if (v_isSharedCheck_2922_ == 0)
{
v___x_2890_ = v___y_2886_;
v_isShared_2891_ = v_isSharedCheck_2922_;
goto v_resetjp_2889_;
}
else
{
lean_inc(v_val_2888_);
lean_dec(v___y_2886_);
v___x_2890_ = lean_box(0);
v_isShared_2891_ = v_isSharedCheck_2922_;
goto v_resetjp_2889_;
}
v_resetjp_2889_:
{
lean_object* v_toConstantVal_2892_; lean_object* v_induct_2893_; lean_object* v___y_2894_; uint8_t v___y_2895_; 
v_toConstantVal_2892_ = lean_ctor_get(v_val_2882_, 0);
lean_inc_ref(v_toConstantVal_2892_);
v_induct_2893_ = lean_ctor_get(v_val_2882_, 1);
lean_inc(v_induct_2893_);
lean_dec(v_val_2882_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_2893_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
v___y_2894_ = _res.v0;
v___y_2895_ = _res.v1;
}
if (v___y_2895_ == 0)
{
lean_object* v_toConstantVal_2896_; lean_object* v_name_2897_; lean_object* v_name_2898_; uint8_t v___x_2899_; 
v_toConstantVal_2896_ = lean_ctor_get(v_val_2888_, 0);
lean_inc_ref(v_toConstantVal_2896_);
lean_dec(v_val_2888_);
v_name_2897_ = lean_ctor_get(v_toConstantVal_2892_, 0);
lean_inc(v_name_2897_);
lean_dec_ref(v_toConstantVal_2892_);
v_name_2898_ = lean_ctor_get(v_toConstantVal_2896_, 0);
lean_inc(v_name_2898_);
lean_dec_ref(v_toConstantVal_2896_);
v___x_2899_ = lean_name_eq(v_name_2897_, v_name_2898_);
lean_dec(v_name_2898_);
lean_dec(v_name_2897_);
if (v___x_2899_ == 0)
{
uint8_t v___x_2900_; 
v___x_2900_ = lean_unbox(v___y_2894_);
lean_dec(v___y_2894_);
if (v___x_2900_ == 0)
{
lean_del_object(v___x_2890_);
lean_del_object(v___x_2884_);
lean_del_object(v___x_2878_);
v_isEq_2794_ = v___x_2636_;
v___y_2795_ = v___y_2867_;
v___y_2796_ = v___y_2868_;
v___y_2797_ = v___y_2869_;
v___y_2798_ = v___y_2870_;
goto v___jp_2793_;
}
else
{
lean_object* v___y_2901_; uint8_t v___y_2902_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec_ref(v_config_2625_);
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2626_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
v___y_2901_ = _res.v0;
v___y_2902_ = _res.v1;
}
if (v___y_2902_ == 0)
{
lean_object* v___x_2903_; lean_object* v___y_2904_; uint8_t v___y_2905_; 
v___x_2903_ = l_Lean_LocalDecl_toExpr(v_val_2658_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_2901_, v___x_2903_, v___y_2867_, v___y_2868_, v___y_2869_, v___y_2870_);
v___y_2904_ = _res.v0;
v___y_2905_ = _res.v1;
}
if (v___y_2905_ == 0)
{
lean_object* v___y_2906_; uint8_t v___y_2907_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2626_, v___y_2904_, v___y_2868_);
v___y_2906_ = _res.v0;
v___y_2907_ = _res.v1;
}
if (v___y_2907_ == 0)
{
lean_object* v___x_2908_; lean_object* v___x_2910_; 
lean_dec(v___y_2906_);
v___x_2908_ = lean_box(v___x_2636_);
if (v_isShared_2891_ == 0)
{
lean_ctor_set(v___x_2890_, 0, v___x_2908_);
v___x_2910_ = v___x_2890_;
goto v_reusejp_2909_;
}
else
{
lean_object* v_reuseFailAlloc_2917_; 
v_reuseFailAlloc_2917_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2917_, 0, v___x_2908_);
v___x_2910_ = v_reuseFailAlloc_2917_;
goto v_reusejp_2909_;
}
v_reusejp_2909_:
{
lean_object* v___x_2912_; 
if (v_isShared_2879_ == 0)
{
lean_ctor_set(v___x_2878_, 1, v___x_2662_);
lean_ctor_set(v___x_2878_, 0, v___x_2910_);
v___x_2912_ = v___x_2878_;
goto v_reusejp_2911_;
}
else
{
lean_object* v_reuseFailAlloc_2916_; 
v_reuseFailAlloc_2916_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2916_, 0, v___x_2910_);
lean_ctor_set(v_reuseFailAlloc_2916_, 1, v___x_2662_);
v___x_2912_ = v_reuseFailAlloc_2916_;
goto v_reusejp_2911_;
}
v_reusejp_2911_:
{
lean_object* v___x_2914_; 
if (v_isShared_2885_ == 0)
{
lean_ctor_set_tag(v___x_2884_, 0);
lean_ctor_set(v___x_2884_, 0, v___x_2912_);
v___x_2914_ = v___x_2884_;
goto v_reusejp_2913_;
}
else
{
lean_object* v_reuseFailAlloc_2915_; 
v_reuseFailAlloc_2915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2915_, 0, v___x_2912_);
v___x_2914_ = v_reuseFailAlloc_2915_;
goto v_reusejp_2913_;
}
v_reusejp_2913_:
{
v_a_2643_ = v___x_2914_;
goto v___jp_2642_;
}
}
}
}
else
{
uint8_t v_tag_2918_; 
lean_del_object(v___x_2890_);
lean_del_object(v___x_2884_);
lean_del_object(v___x_2878_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_tag_2918_ = 1;
struct lean_results_1 _res = {v___y_2906_, v_tag_2918_};
return _res;
}
}
else
{
uint8_t v_tag_2919_; 
lean_del_object(v___x_2890_);
lean_del_object(v___x_2884_);
lean_del_object(v___x_2878_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2919_ = 1;
struct lean_results_1 _res = {v___y_2904_, v_tag_2919_};
return _res;
}
}
else
{
uint8_t v_tag_2920_; 
lean_del_object(v___x_2890_);
lean_del_object(v___x_2884_);
lean_del_object(v___x_2878_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2920_ = 1;
struct lean_results_1 _res = {v___y_2901_, v_tag_2920_};
return _res;
}
}
}
else
{
lean_dec(v___y_2894_);
lean_del_object(v___x_2890_);
lean_del_object(v___x_2884_);
lean_del_object(v___x_2878_);
v_isEq_2794_ = v___x_2636_;
v___y_2795_ = v___y_2867_;
v___y_2796_ = v___y_2868_;
v___y_2797_ = v___y_2869_;
v___y_2798_ = v___y_2870_;
goto v___jp_2793_;
}
}
else
{
uint8_t v_tag_2921_; 
lean_dec_ref(v_toConstantVal_2892_);
lean_del_object(v___x_2890_);
lean_dec(v_val_2888_);
lean_del_object(v___x_2884_);
lean_del_object(v___x_2878_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2921_ = 1;
struct lean_results_1 _res = {v___y_2894_, v_tag_2921_};
return _res;
}
}
}
else
{
lean_dec(v___y_2886_);
lean_del_object(v___x_2884_);
lean_dec(v_val_2882_);
lean_del_object(v___x_2878_);
v_isEq_2794_ = v___x_2636_;
v___y_2795_ = v___y_2867_;
v___y_2796_ = v___y_2868_;
v___y_2797_ = v___y_2869_;
v___y_2798_ = v___y_2870_;
goto v___jp_2793_;
}
}
else
{
uint8_t v_tag_2923_; 
lean_del_object(v___x_2884_);
lean_dec(v_val_2882_);
lean_del_object(v___x_2878_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2923_ = 1;
struct lean_results_1 _res = {v___y_2886_, v_tag_2923_};
return _res;
}
}
}
else
{
lean_dec(v___y_2880_);
lean_del_object(v___x_2878_);
lean_dec(v_snd_2876_);
v_isEq_2794_ = v___x_2636_;
v___y_2795_ = v___y_2867_;
v___y_2796_ = v___y_2868_;
v___y_2797_ = v___y_2869_;
v___y_2798_ = v___y_2870_;
goto v___jp_2793_;
}
}
else
{
uint8_t v_tag_2925_; 
lean_del_object(v___x_2878_);
lean_dec(v_snd_2876_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2925_ = 1;
struct lean_results_1 _res = {v___y_2880_, v_tag_2925_};
return _res;
}
}
}
else
{
lean_dec(v___y_2871_);
v_isEq_2794_ = v___x_2684_;
v___y_2795_ = v___y_2867_;
v___y_2796_ = v___y_2868_;
v___y_2797_ = v___y_2869_;
v___y_2798_ = v___y_2870_;
goto v___jp_2793_;
}
}
else
{
uint8_t v_tag_2927_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2927_ = 1;
struct lean_results_1 _res = {v___y_2871_, v_tag_2927_};
return _res;
}
}
v___jp_2928_:
{
lean_object* v___y_2933_; uint8_t v___y_2934_; 
lean_inc_ref(v___x_2685_);
{
struct lean_results_1 _res = l_Lean_refutableHasNotBit_x3f(v___x_2685_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v___y_2933_ = _res.v0;
v___y_2934_ = _res.v1;
}
if (v___y_2934_ == 0)
{
if (lean_obj_tag(v___y_2933_) == 1)
{
lean_object* v_val_2935_; lean_object* v___x_2937_; uint8_t v_isShared_2938_; uint8_t v_isSharedCheck_2955_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec_ref(v_config_2625_);
v_val_2935_ = lean_ctor_get(v___y_2933_, 0);
v_isSharedCheck_2955_ = !lean_is_exclusive(v___y_2933_);
if (v_isSharedCheck_2955_ == 0)
{
v___x_2937_ = v___y_2933_;
v_isShared_2938_ = v_isSharedCheck_2955_;
goto v_resetjp_2936_;
}
else
{
lean_inc(v_val_2935_);
lean_dec(v___y_2933_);
v___x_2937_ = lean_box(0);
v_isShared_2938_ = v_isSharedCheck_2955_;
goto v_resetjp_2936_;
}
v_resetjp_2936_:
{
lean_object* v___y_2939_; uint8_t v___y_2940_; 
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2626_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v___y_2939_ = _res.v0;
v___y_2940_ = _res.v1;
}
if (v___y_2940_ == 0)
{
lean_object* v___x_2941_; lean_object* v___y_2942_; uint8_t v___y_2943_; 
v___x_2941_ = l_Lean_LocalDecl_toExpr(v_val_2658_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2939_, v_val_2935_, v___x_2941_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v___y_2942_ = _res.v0;
v___y_2943_ = _res.v1;
}
if (v___y_2943_ == 0)
{
lean_object* v___y_2944_; uint8_t v___y_2945_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2626_, v___y_2942_, v___y_2930_);
v___y_2944_ = _res.v0;
v___y_2945_ = _res.v1;
}
if (v___y_2945_ == 0)
{
lean_object* v___x_2946_; lean_object* v___x_2948_; 
lean_dec(v___y_2944_);
v___x_2946_ = lean_box(v___x_2636_);
if (v_isShared_2938_ == 0)
{
lean_ctor_set(v___x_2937_, 0, v___x_2946_);
v___x_2948_ = v___x_2937_;
goto v_reusejp_2947_;
}
else
{
lean_object* v_reuseFailAlloc_2951_; 
v_reuseFailAlloc_2951_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2951_, 0, v___x_2946_);
v___x_2948_ = v_reuseFailAlloc_2951_;
goto v_reusejp_2947_;
}
v_reusejp_2947_:
{
lean_object* v___x_2949_; lean_object* v___x_2950_; 
v___x_2949_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2949_, 0, v___x_2948_);
lean_ctor_set(v___x_2949_, 1, v___x_2662_);
v___x_2950_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2950_, 0, v___x_2949_);
v_a_2643_ = v___x_2950_;
goto v___jp_2642_;
}
}
else
{
uint8_t v_tag_2952_; 
lean_del_object(v___x_2937_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_tag_2952_ = 1;
struct lean_results_1 _res = {v___y_2944_, v_tag_2952_};
return _res;
}
}
else
{
uint8_t v_tag_2953_; 
lean_del_object(v___x_2937_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2953_ = 1;
struct lean_results_1 _res = {v___y_2942_, v_tag_2953_};
return _res;
}
}
else
{
uint8_t v_tag_2954_; 
lean_del_object(v___x_2937_);
lean_dec(v_val_2935_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2954_ = 1;
struct lean_results_1 _res = {v___y_2939_, v_tag_2954_};
return _res;
}
}
}
else
{
lean_object* v___y_2956_; uint8_t v___y_2957_; 
lean_dec(v___y_2933_);
lean_inc_ref(v___x_2685_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNe_x3f(v___x_2685_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v___y_2956_ = _res.v0;
v___y_2957_ = _res.v1;
}
if (v___y_2957_ == 0)
{
if (lean_obj_tag(v___y_2956_) == 1)
{
lean_object* v_val_2958_; lean_object* v___x_2960_; uint8_t v_isShared_2961_; uint8_t v_isSharedCheck_2994_; 
v_val_2958_ = lean_ctor_get(v___y_2956_, 0);
v_isSharedCheck_2994_ = !lean_is_exclusive(v___y_2956_);
if (v_isSharedCheck_2994_ == 0)
{
v___x_2960_ = v___y_2956_;
v_isShared_2961_ = v_isSharedCheck_2994_;
goto v_resetjp_2959_;
}
else
{
lean_inc(v_val_2958_);
lean_dec(v___y_2956_);
v___x_2960_ = lean_box(0);
v_isShared_2961_ = v_isSharedCheck_2994_;
goto v_resetjp_2959_;
}
v_resetjp_2959_:
{
lean_object* v_snd_2962_; lean_object* v_fst_2963_; lean_object* v_snd_2964_; lean_object* v___x_2966_; uint8_t v_isShared_2967_; uint8_t v_isSharedCheck_2993_; 
v_snd_2962_ = lean_ctor_get(v_val_2958_, 1);
lean_inc(v_snd_2962_);
lean_dec(v_val_2958_);
v_fst_2963_ = lean_ctor_get(v_snd_2962_, 0);
v_snd_2964_ = lean_ctor_get(v_snd_2962_, 1);
v_isSharedCheck_2993_ = !lean_is_exclusive(v_snd_2962_);
if (v_isSharedCheck_2993_ == 0)
{
v___x_2966_ = v_snd_2962_;
v_isShared_2967_ = v_isSharedCheck_2993_;
goto v_resetjp_2965_;
}
else
{
lean_inc(v_snd_2964_);
lean_inc(v_fst_2963_);
lean_dec(v_snd_2962_);
v___x_2966_ = lean_box(0);
v_isShared_2967_ = v_isSharedCheck_2993_;
goto v_resetjp_2965_;
}
v_resetjp_2965_:
{
lean_object* v___y_2968_; uint8_t v___y_2969_; 
lean_inc(v_fst_2963_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_2963_, v_snd_2964_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v___y_2968_ = _res.v0;
v___y_2969_ = _res.v1;
}
if (v___y_2969_ == 0)
{
uint8_t v___x_2970_; 
v___x_2970_ = lean_unbox(v___y_2968_);
lean_dec(v___y_2968_);
if (v___x_2970_ == 0)
{
lean_del_object(v___x_2966_);
lean_dec(v_fst_2963_);
lean_del_object(v___x_2960_);
v___y_2867_ = v___y_2929_;
v___y_2868_ = v___y_2930_;
v___y_2869_ = v___y_2931_;
v___y_2870_ = v___y_2932_;
goto v___jp_2866_;
}
else
{
lean_object* v___y_2971_; uint8_t v___y_2972_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec_ref(v_config_2625_);
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2626_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v___y_2971_ = _res.v0;
v___y_2972_ = _res.v1;
}
if (v___y_2972_ == 0)
{
lean_object* v___y_2973_; uint8_t v___y_2974_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_fst_2963_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v___y_2973_ = _res.v0;
v___y_2974_ = _res.v1;
}
if (v___y_2974_ == 0)
{
lean_object* v___x_2975_; lean_object* v___y_2976_; uint8_t v___y_2977_; 
v___x_2975_ = l_Lean_LocalDecl_toExpr(v_val_2658_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_2971_, v___y_2973_, v___x_2975_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
lean_object* v___y_2978_; uint8_t v___y_2979_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2626_, v___y_2976_, v___y_2930_);
v___y_2978_ = _res.v0;
v___y_2979_ = _res.v1;
}
if (v___y_2979_ == 0)
{
lean_object* v___x_2980_; lean_object* v___x_2982_; 
lean_dec(v___y_2978_);
v___x_2980_ = lean_box(v___x_2636_);
if (v_isShared_2961_ == 0)
{
lean_ctor_set(v___x_2960_, 0, v___x_2980_);
v___x_2982_ = v___x_2960_;
goto v_reusejp_2981_;
}
else
{
lean_object* v_reuseFailAlloc_2987_; 
v_reuseFailAlloc_2987_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2987_, 0, v___x_2980_);
v___x_2982_ = v_reuseFailAlloc_2987_;
goto v_reusejp_2981_;
}
v_reusejp_2981_:
{
lean_object* v___x_2984_; 
if (v_isShared_2967_ == 0)
{
lean_ctor_set(v___x_2966_, 1, v___x_2662_);
lean_ctor_set(v___x_2966_, 0, v___x_2982_);
v___x_2984_ = v___x_2966_;
goto v_reusejp_2983_;
}
else
{
lean_object* v_reuseFailAlloc_2986_; 
v_reuseFailAlloc_2986_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2986_, 0, v___x_2982_);
lean_ctor_set(v_reuseFailAlloc_2986_, 1, v___x_2662_);
v___x_2984_ = v_reuseFailAlloc_2986_;
goto v_reusejp_2983_;
}
v_reusejp_2983_:
{
lean_object* v___x_2985_; 
v___x_2985_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2985_, 0, v___x_2984_);
v_a_2643_ = v___x_2985_;
goto v___jp_2642_;
}
}
}
else
{
uint8_t v_tag_2988_; 
lean_del_object(v___x_2966_);
lean_del_object(v___x_2960_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_tag_2988_ = 1;
struct lean_results_1 _res = {v___y_2978_, v_tag_2988_};
return _res;
}
}
else
{
uint8_t v_tag_2989_; 
lean_del_object(v___x_2966_);
lean_del_object(v___x_2960_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2989_ = 1;
struct lean_results_1 _res = {v___y_2976_, v_tag_2989_};
return _res;
}
}
else
{
uint8_t v_tag_2990_; 
lean_dec(v___y_2971_);
lean_del_object(v___x_2966_);
lean_del_object(v___x_2960_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2990_ = 1;
struct lean_results_1 _res = {v___y_2973_, v_tag_2990_};
return _res;
}
}
else
{
uint8_t v_tag_2991_; 
lean_del_object(v___x_2966_);
lean_dec(v_fst_2963_);
lean_del_object(v___x_2960_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
v_tag_2991_ = 1;
struct lean_results_1 _res = {v___y_2971_, v_tag_2991_};
return _res;
}
}
}
else
{
uint8_t v_tag_2992_; 
lean_del_object(v___x_2966_);
lean_dec(v_fst_2963_);
lean_del_object(v___x_2960_);
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2992_ = 1;
struct lean_results_1 _res = {v___y_2968_, v_tag_2992_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_2956_);
v___y_2867_ = v___y_2929_;
v___y_2868_ = v___y_2930_;
v___y_2869_ = v___y_2931_;
v___y_2870_ = v___y_2932_;
goto v___jp_2866_;
}
}
else
{
uint8_t v_tag_2995_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2995_ = 1;
struct lean_results_1 _res = {v___y_2956_, v_tag_2995_};
return _res;
}
}
}
else
{
uint8_t v_tag_2996_; 
lean_dec_ref(v___x_2685_);
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2996_ = 1;
struct lean_results_1 _res = {v___y_2933_, v_tag_2996_};
return _res;
}
}
}
else
{
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_a_2651_ = v___x_2663_;
goto v___jp_2650_;
}
v___jp_2664_:
{
uint8_t v_emptyType_2671_; 
v_emptyType_2671_ = lean_ctor_get_uint8(v_config_2625_, sizeof(void*)*1 + 1);
if (v_emptyType_2671_ == 0)
{
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_a_2651_ = v___x_2663_;
goto v___jp_2650_;
}
else
{
if (v___y_2665_ == 0)
{
if (v___y_2666_ == 0)
{
lean_object* v_searchFuel_2672_; lean_object* v___x_2673_; lean_object* v___y_2674_; uint8_t v___y_2675_; 
v_searchFuel_2672_ = lean_ctor_get(v_config_2625_, 0);
v___x_2673_ = l_Lean_LocalDecl_fvarId(v_val_2658_);
lean_dec(v_val_2658_);
lean_inc(v_searchFuel_2672_);
lean_inc(v_mvarId_2626_);
{
struct lean_results_1 _res = l_Lean_Meta_elimEmptyInductive(v_mvarId_2626_, v___x_2673_, v_searchFuel_2672_, v___y_2667_, v___y_2668_, v___y_2669_, v___y_2670_);
v___y_2674_ = _res.v0;
v___y_2675_ = _res.v1;
}
if (v___y_2675_ == 0)
{
uint8_t v___x_2676_; 
v___x_2676_ = lean_unbox(v___y_2674_);
lean_dec(v___y_2674_);
if (v___x_2676_ == 0)
{
lean_del_object(v___x_2660_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_a_2651_ = v___x_2663_;
goto v___jp_2650_;
}
else
{
lean_object* v___x_2677_; lean_object* v___x_2679_; 
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v___x_2677_ = lean_box(v___x_2636_);
if (v_isShared_2661_ == 0)
{
lean_ctor_set(v___x_2660_, 0, v___x_2677_);
v___x_2679_ = v___x_2660_;
goto v_reusejp_2678_;
}
else
{
lean_object* v_reuseFailAlloc_2682_; 
v_reuseFailAlloc_2682_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2682_, 0, v___x_2677_);
v___x_2679_ = v_reuseFailAlloc_2682_;
goto v_reusejp_2678_;
}
v_reusejp_2678_:
{
lean_object* v___x_2680_; lean_object* v___x_2681_; 
v___x_2680_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2680_, 0, v___x_2679_);
lean_ctor_set(v___x_2680_, 1, v___x_2662_);
v___x_2681_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2681_, 0, v___x_2680_);
v_a_2643_ = v___x_2681_;
goto v___jp_2642_;
}
}
}
else
{
uint8_t v_tag_2683_; 
lean_del_object(v___x_2660_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
lean_dec(v_mvarId_2626_);
lean_dec_ref(v_config_2625_);
v_tag_2683_ = 1;
struct lean_results_1 _res = {v___y_2674_, v_tag_2683_};
return _res;
}
}
else
{
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_a_2651_ = v___x_2663_;
goto v___jp_2650_;
}
}
else
{
lean_del_object(v___x_2660_);
lean_dec(v_val_2658_);
lean_del_object(v___x_2640_);
lean_dec(v_snd_2638_);
v_a_2651_ = v___x_2663_;
goto v___jp_2650_;
}
}
}
}
}
else
{
lean_del_object(v___x_2640_);
v_a_2651_ = v_snd_2638_;
goto v___jp_2650_;
}
v___jp_2642_:
{
lean_object* v___x_2644_; lean_object* v___x_2646_; 
v___x_2644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2644_, 0, v_a_2643_);
if (v_isShared_2641_ == 0)
{
lean_ctor_set(v___x_2640_, 0, v___x_2644_);
v___x_2646_ = v___x_2640_;
goto v_reusejp_2645_;
}
else
{
lean_object* v_reuseFailAlloc_2648_; 
v_reuseFailAlloc_2648_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2648_, 0, v___x_2644_);
lean_ctor_set(v_reuseFailAlloc_2648_, 1, v_snd_2638_);
v___x_2646_ = v_reuseFailAlloc_2648_;
goto v_reusejp_2645_;
}
v_reusejp_2645_:
{
uint8_t v_tag_2647_; 
v_tag_2647_ = 0;
struct lean_results_1 _res = {v___x_2646_, v_tag_2647_};
return _res;
}
}
v___jp_2650_:
{
lean_object* v___x_2652_; size_t v___x_2653_; size_t v___x_2654_; 
v___x_2652_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2652_, 0, v___x_2649_);
lean_ctor_set(v___x_2652_, 1, v_a_2651_);
v___x_2653_ = ((size_t)1ULL);
v___x_2654_ = lean_usize_add(v_i_2629_, v___x_2653_);
v_i_2629_ = v___x_2654_;
v_b_2630_ = v___x_2652_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_config_3036_, lean_object* v_mvarId_3037_, lean_object* v_as_3038_, lean_object* v_sz_3039_, lean_object* v_i_3040_, lean_object* v_b_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_, lean_object* v___y_3045_, lean_object* v___y_3046_){
_start:
{
size_t v_sz_boxed_3047_; size_t v_i_boxed_3048_; lean_object* v_res_3049_; 
v_sz_boxed_3047_ = lean_unbox_usize(v_sz_3039_);
lean_dec(v_sz_3039_);
v_i_boxed_3048_ = lean_unbox_usize(v_i_3040_);
lean_dec(v_i_3040_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7(v_config_3036_, v_mvarId_3037_, v_as_3038_, v_sz_boxed_3047_, v_i_boxed_3048_, v_b_3041_, v___y_3042_, v___y_3043_, v___y_3044_, v___y_3045_);
v_res_3049_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3049_, 0, _res.v0);
}
lean_dec(v___y_3045_);
lean_dec_ref(v___y_3044_);
lean_dec(v___y_3043_);
lean_dec_ref(v___y_3042_);
lean_dec_ref(v_as_3038_);
return v_res_3049_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5(lean_object* v_config_3050_, lean_object* v_mvarId_3051_, lean_object* v_as_3052_, size_t v_sz_3053_, size_t v_i_3054_, lean_object* v_b_3055_, lean_object* v___y_3056_, lean_object* v___y_3057_, lean_object* v___y_3058_, lean_object* v___y_3059_){
_start:
{
uint8_t v___x_3061_; 
v___x_3061_ = lean_usize_dec_lt(v_i_3054_, v_sz_3053_);
if (v___x_3061_ == 0)
{
uint8_t v_tag_3062_; 
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3062_ = 0;
struct lean_results_1 _res = {v_b_3055_, v_tag_3062_};
return _res;
}
else
{
lean_object* v_snd_3063_; lean_object* v___x_3065_; uint8_t v_isShared_3066_; uint8_t v_isSharedCheck_3459_; 
v_snd_3063_ = lean_ctor_get(v_b_3055_, 1);
v_isSharedCheck_3459_ = !lean_is_exclusive(v_b_3055_);
if (v_isSharedCheck_3459_ == 0)
{
lean_object* v_unused_3460_; 
v_unused_3460_ = lean_ctor_get(v_b_3055_, 0);
lean_dec(v_unused_3460_);
v___x_3065_ = v_b_3055_;
v_isShared_3066_ = v_isSharedCheck_3459_;
goto v_resetjp_3064_;
}
else
{
lean_inc(v_snd_3063_);
lean_dec(v_b_3055_);
v___x_3065_ = lean_box(0);
v_isShared_3066_ = v_isSharedCheck_3459_;
goto v_resetjp_3064_;
}
v_resetjp_3064_:
{
lean_object* v_a_3068_; lean_object* v___x_3074_; lean_object* v_a_3076_; lean_object* v_a_3082_; 
v___x_3074_ = lean_box(0);
v_a_3082_ = lean_array_uget(v_as_3052_, v_i_3054_);
if (!lean_is_scalar(v_a_3082_))
{
lean_object* v_val_3083_; lean_object* v___x_3085_; uint8_t v_isShared_3086_; uint8_t v_isSharedCheck_3458_; 
v_val_3083_ = lean_ctor_get(v_a_3082_, 0);
v_isSharedCheck_3458_ = !lean_is_exclusive(v_a_3082_);
if (v_isSharedCheck_3458_ == 0)
{
v___x_3085_ = v_a_3082_;
v_isShared_3086_ = v_isSharedCheck_3458_;
goto v_resetjp_3084_;
}
else
{
lean_inc(v_val_3083_);
lean_dec(v_a_3082_);
v___x_3085_ = lean_box(0);
v_isShared_3086_ = v_isSharedCheck_3458_;
goto v_resetjp_3084_;
}
v_resetjp_3084_:
{
lean_object* v___x_3087_; lean_object* v___x_3088_; uint8_t v___y_3090_; uint8_t v___y_3091_; lean_object* v___y_3092_; lean_object* v___y_3093_; lean_object* v___y_3094_; lean_object* v___y_3095_; uint8_t v___x_3109_; 
v___x_3087_ = lean_box(0);
v___x_3088_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0));
v___x_3109_ = l_Lean_LocalDecl_isImplementationDetail(v_val_3083_);
if (v___x_3109_ == 0)
{
lean_object* v___x_3110_; uint8_t v___y_3112_; uint8_t v___y_3113_; lean_object* v___y_3114_; lean_object* v___y_3115_; lean_object* v___y_3116_; lean_object* v___y_3117_; uint8_t v___y_3129_; uint8_t v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3132_; lean_object* v___y_3133_; lean_object* v___y_3134_; lean_object* v_a_3135_; uint8_t v___y_3141_; lean_object* v___y_3142_; lean_object* v___y_3143_; uint8_t v___y_3144_; lean_object* v___y_3145_; lean_object* v___y_3146_; lean_object* v___y_3147_; lean_object* v___y_3148_; lean_object* v___y_3149_; uint8_t v___y_3164_; uint8_t v___y_3165_; lean_object* v___y_3166_; lean_object* v___y_3167_; lean_object* v___y_3168_; lean_object* v___y_3169_; lean_object* v___y_3170_; lean_object* v___y_3171_; uint8_t v___y_3184_; uint8_t v_isHEq_3185_; lean_object* v___y_3186_; lean_object* v___y_3187_; lean_object* v___y_3188_; lean_object* v___y_3189_; uint8_t v_isEq_3219_; lean_object* v___y_3220_; lean_object* v___y_3221_; lean_object* v___y_3222_; lean_object* v___y_3223_; lean_object* v___y_3292_; lean_object* v___y_3293_; lean_object* v___y_3294_; lean_object* v___y_3295_; lean_object* v___y_3354_; lean_object* v___y_3355_; lean_object* v___y_3356_; lean_object* v___y_3357_; lean_object* v___y_3422_; uint8_t v___y_3423_; 
v___x_3110_ = l_Lean_LocalDecl_type(v_val_3083_);
lean_inc_ref(v___x_3110_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNot_x3f(v___x_3110_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
v___y_3422_ = _res.v0;
v___y_3423_ = _res.v1;
}
if (v___y_3423_ == 0)
{
if (lean_obj_tag(v___y_3422_) == 1)
{
lean_object* v_val_3424_; lean_object* v___x_3426_; uint8_t v_isShared_3427_; uint8_t v_isSharedCheck_3456_; 
v_val_3424_ = lean_ctor_get(v___y_3422_, 0);
v_isSharedCheck_3456_ = !lean_is_exclusive(v___y_3422_);
if (v_isSharedCheck_3456_ == 0)
{
v___x_3426_ = v___y_3422_;
v_isShared_3427_ = v_isSharedCheck_3456_;
goto v_resetjp_3425_;
}
else
{
lean_inc(v_val_3424_);
lean_dec(v___y_3422_);
v___x_3426_ = lean_box(0);
v_isShared_3427_ = v_isSharedCheck_3456_;
goto v_resetjp_3425_;
}
v_resetjp_3425_:
{
lean_object* v___y_3428_; uint8_t v___y_3429_; 
{
struct lean_results_1 _res = l_Lean_Meta_findLocalDeclWithType_x3f(v_val_3424_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
v___y_3428_ = _res.v0;
v___y_3429_ = _res.v1;
}
if (v___y_3429_ == 0)
{
if (lean_obj_tag(v___y_3428_) == 1)
{
lean_object* v_val_3430_; lean_object* v___x_3432_; uint8_t v_isShared_3433_; uint8_t v_isSharedCheck_3454_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec_ref(v_config_3050_);
v_val_3430_ = lean_ctor_get(v___y_3428_, 0);
v_isSharedCheck_3454_ = !lean_is_exclusive(v___y_3428_);
if (v_isSharedCheck_3454_ == 0)
{
v___x_3432_ = v___y_3428_;
v_isShared_3433_ = v_isSharedCheck_3454_;
goto v_resetjp_3431_;
}
else
{
lean_inc(v_val_3430_);
lean_dec(v___y_3428_);
v___x_3432_ = lean_box(0);
v_isShared_3433_ = v_isSharedCheck_3454_;
goto v_resetjp_3431_;
}
v_resetjp_3431_:
{
lean_object* v___y_3434_; uint8_t v___y_3435_; 
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3051_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
v___y_3434_ = _res.v0;
v___y_3435_ = _res.v1;
}
if (v___y_3435_ == 0)
{
lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___x_3438_; lean_object* v___y_3439_; uint8_t v___y_3440_; 
v___x_3436_ = l_Lean_LocalDecl_toExpr(v_val_3083_);
v___x_3437_ = l_Lean_mkFVar(v_val_3430_);
v___x_3438_ = l_Lean_Expr_app___override(v___x_3436_, v___x_3437_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFalseElim(v___y_3434_, v___x_3438_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
v___y_3439_ = _res.v0;
v___y_3440_ = _res.v1;
}
if (v___y_3440_ == 0)
{
lean_object* v___y_3441_; uint8_t v___y_3442_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3051_, v___y_3439_, v___y_3057_);
v___y_3441_ = _res.v0;
v___y_3442_ = _res.v1;
}
if (v___y_3442_ == 0)
{
lean_object* v___x_3443_; lean_object* v___x_3445_; 
lean_dec(v___y_3441_);
v___x_3443_ = lean_box(v___x_3061_);
if (v_isShared_3433_ == 0)
{
lean_ctor_set(v___x_3432_, 0, v___x_3443_);
v___x_3445_ = v___x_3432_;
goto v_reusejp_3444_;
}
else
{
lean_object* v_reuseFailAlloc_3450_; 
v_reuseFailAlloc_3450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3450_, 0, v___x_3443_);
v___x_3445_ = v_reuseFailAlloc_3450_;
goto v_reusejp_3444_;
}
v_reusejp_3444_:
{
lean_object* v___x_3446_; lean_object* v___x_3448_; 
v___x_3446_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3446_, 0, v___x_3445_);
lean_ctor_set(v___x_3446_, 1, v___x_3087_);
if (v_isShared_3427_ == 0)
{
lean_ctor_set_tag(v___x_3426_, 0);
lean_ctor_set(v___x_3426_, 0, v___x_3446_);
v___x_3448_ = v___x_3426_;
goto v_reusejp_3447_;
}
else
{
lean_object* v_reuseFailAlloc_3449_; 
v_reuseFailAlloc_3449_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3449_, 0, v___x_3446_);
v___x_3448_ = v_reuseFailAlloc_3449_;
goto v_reusejp_3447_;
}
v_reusejp_3447_:
{
v_a_3068_ = v___x_3448_;
goto v___jp_3067_;
}
}
}
else
{
uint8_t v_tag_3451_; 
lean_del_object(v___x_3432_);
lean_del_object(v___x_3426_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_tag_3451_ = 1;
struct lean_results_1 _res = {v___y_3441_, v_tag_3451_};
return _res;
}
}
else
{
uint8_t v_tag_3452_; 
lean_del_object(v___x_3432_);
lean_del_object(v___x_3426_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3452_ = 1;
struct lean_results_1 _res = {v___y_3439_, v_tag_3452_};
return _res;
}
}
else
{
uint8_t v_tag_3453_; 
lean_del_object(v___x_3432_);
lean_dec(v_val_3430_);
lean_del_object(v___x_3426_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3453_ = 1;
struct lean_results_1 _res = {v___y_3434_, v_tag_3453_};
return _res;
}
}
}
else
{
lean_dec(v___y_3428_);
lean_del_object(v___x_3426_);
v___y_3354_ = v___y_3056_;
v___y_3355_ = v___y_3057_;
v___y_3356_ = v___y_3058_;
v___y_3357_ = v___y_3059_;
goto v___jp_3353_;
}
}
else
{
uint8_t v_tag_3455_; 
lean_del_object(v___x_3426_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3455_ = 1;
struct lean_results_1 _res = {v___y_3428_, v_tag_3455_};
return _res;
}
}
}
else
{
lean_dec(v___y_3422_);
v___y_3354_ = v___y_3056_;
v___y_3355_ = v___y_3057_;
v___y_3356_ = v___y_3058_;
v___y_3357_ = v___y_3059_;
goto v___jp_3353_;
}
}
else
{
uint8_t v_tag_3457_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3457_ = 1;
struct lean_results_1 _res = {v___y_3422_, v_tag_3457_};
return _res;
}
v___jp_3111_:
{
uint8_t v_genDiseq_3118_; 
v_genDiseq_3118_ = lean_ctor_get_uint8(v_config_3050_, sizeof(void*)*1 + 2);
if (v_genDiseq_3118_ == 0)
{
lean_dec_ref(v___x_3110_);
v___y_3090_ = v___y_3112_;
v___y_3091_ = v___y_3113_;
v___y_3092_ = v___y_3114_;
v___y_3093_ = v___y_3115_;
v___y_3094_ = v___y_3116_;
v___y_3095_ = v___y_3117_;
goto v___jp_3089_;
}
else
{
uint8_t v___x_3119_; 
v___x_3119_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___x_3110_);
lean_dec_ref(v___x_3110_);
if (v___x_3119_ == 0)
{
v___y_3090_ = v___y_3112_;
v___y_3091_ = v___y_3113_;
v___y_3092_ = v___y_3114_;
v___y_3093_ = v___y_3115_;
v___y_3094_ = v___y_3116_;
v___y_3095_ = v___y_3117_;
goto v___jp_3089_;
}
else
{
lean_object* v___y_3120_; uint8_t v___y_3121_; 
lean_inc(v_val_3083_);
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_Meta_processGenDiseq(v_mvarId_3051_, v_val_3083_, v___y_3114_, v___y_3115_, v___y_3116_, v___y_3117_);
v___y_3120_ = _res.v0;
v___y_3121_ = _res.v1;
}
if (v___y_3121_ == 0)
{
uint8_t v___x_3122_; 
v___x_3122_ = lean_unbox(v___y_3120_);
lean_dec(v___y_3120_);
if (v___x_3122_ == 0)
{
v___y_3090_ = v___y_3112_;
v___y_3091_ = v___y_3113_;
v___y_3092_ = v___y_3114_;
v___y_3093_ = v___y_3115_;
v___y_3094_ = v___y_3116_;
v___y_3095_ = v___y_3117_;
goto v___jp_3089_;
}
else
{
lean_object* v___x_3123_; lean_object* v___x_3124_; lean_object* v___x_3125_; lean_object* v___x_3126_; 
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v___x_3123_ = lean_box(v___x_3061_);
v___x_3124_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3124_, 0, v___x_3123_);
v___x_3125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3125_, 0, v___x_3124_);
lean_ctor_set(v___x_3125_, 1, v___x_3087_);
v___x_3126_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3126_, 0, v___x_3125_);
v_a_3068_ = v___x_3126_;
goto v___jp_3067_;
}
}
else
{
uint8_t v_tag_3127_; 
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3127_ = 1;
struct lean_results_1 _res = {v___y_3120_, v_tag_3127_};
return _res;
}
}
}
}
v___jp_3128_:
{
uint8_t v___x_3136_; 
v___x_3136_ = l_Lean_Exception_isInterrupt(v_a_3135_);
if (v___x_3136_ == 0)
{
uint8_t v___x_3137_; 
lean_inc_ref(v_a_3135_);
v___x_3137_ = l_Lean_Exception_isRuntime(v_a_3135_);
if (v___x_3137_ == 0)
{
lean_dec_ref(v_a_3135_);
v___y_3112_ = v___y_3129_;
v___y_3113_ = v___y_3130_;
v___y_3114_ = v___y_3134_;
v___y_3115_ = v___y_3133_;
v___y_3116_ = v___y_3131_;
v___y_3117_ = v___y_3132_;
goto v___jp_3111_;
}
else
{
uint8_t v_tag_3138_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3138_ = 1;
struct lean_results_1 _res = {v_a_3135_, v_tag_3138_};
return _res;
}
}
else
{
uint8_t v_tag_3139_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3139_ = 1;
struct lean_results_1 _res = {v_a_3135_, v_tag_3139_};
return _res;
}
}
v___jp_3140_:
{
lean_object* v___x_3150_; lean_object* v___x_3151_; lean_object* v___y_3152_; uint8_t v___y_3153_; 
v___x_3150_ = lean_array_push(v___y_3149_, v___y_3143_);
lean_inc_ref(v___y_3142_);
v___x_3151_ = l_Lean_mkAppN(v___y_3142_, v___x_3150_);
lean_dec_ref(v___x_3150_);
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3051_, v___y_3148_, v___y_3147_, v___y_3145_, v___y_3146_);
v___y_3152_ = _res.v0;
v___y_3153_ = _res.v1;
}
if (v___y_3153_ == 0)
{
lean_object* v___x_3154_; lean_object* v___y_3155_; uint8_t v___y_3156_; 
lean_inc(v_val_3083_);
v___x_3154_ = l_Lean_LocalDecl_toExpr(v_val_3083_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_3152_, v___x_3154_, v___x_3151_, v___y_3148_, v___y_3147_, v___y_3145_, v___y_3146_);
v___y_3155_ = _res.v0;
v___y_3156_ = _res.v1;
}
if (v___y_3156_ == 0)
{
lean_object* v___y_3157_; uint8_t v___y_3158_; 
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3051_, v___y_3155_, v___y_3147_);
v___y_3157_ = _res.v0;
v___y_3158_ = _res.v1;
}
if (v___y_3158_ == 0)
{
lean_object* v___x_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; 
lean_dec(v___y_3157_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v___x_3159_ = lean_box(v___x_3061_);
v___x_3160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3160_, 0, v___x_3159_);
v___x_3161_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3161_, 0, v___x_3160_);
lean_ctor_set(v___x_3161_, 1, v___x_3087_);
v___x_3162_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3162_, 0, v___x_3161_);
v_a_3068_ = v___x_3162_;
goto v___jp_3067_;
}
else
{
v___y_3129_ = v___y_3141_;
v___y_3130_ = v___y_3144_;
v___y_3131_ = v___y_3145_;
v___y_3132_ = v___y_3146_;
v___y_3133_ = v___y_3147_;
v___y_3134_ = v___y_3148_;
v_a_3135_ = v___y_3157_;
goto v___jp_3128_;
}
}
else
{
v___y_3129_ = v___y_3141_;
v___y_3130_ = v___y_3144_;
v___y_3131_ = v___y_3145_;
v___y_3132_ = v___y_3146_;
v___y_3133_ = v___y_3147_;
v___y_3134_ = v___y_3148_;
v_a_3135_ = v___y_3155_;
goto v___jp_3128_;
}
}
else
{
lean_dec_ref(v___x_3151_);
v___y_3129_ = v___y_3141_;
v___y_3130_ = v___y_3144_;
v___y_3131_ = v___y_3145_;
v___y_3132_ = v___y_3146_;
v___y_3133_ = v___y_3147_;
v___y_3134_ = v___y_3148_;
v_a_3135_ = v___y_3152_;
goto v___jp_3128_;
}
}
v___jp_3163_:
{
if (lean_ptr_tag(v___y_3171_) == 0)
{
lean_object* v_a_3172_; lean_object* v___x_3173_; uint8_t v___x_3174_; 
v_a_3172_ = lean_ctor_get(v___y_3171_, 0);
lean_inc(v_a_3172_);
lean_dec_ref_known(v___y_3171_, 1);
v___x_3173_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3));
v___x_3174_ = l_Lean_Expr_isConstOf(v_a_3172_, v___x_3173_);
lean_dec(v_a_3172_);
if (v___x_3174_ == 0)
{
lean_dec_ref(v___y_3166_);
v___y_3112_ = v___y_3164_;
v___y_3113_ = v___y_3165_;
v___y_3114_ = v___y_3170_;
v___y_3115_ = v___y_3169_;
v___y_3116_ = v___y_3167_;
v___y_3117_ = v___y_3168_;
goto v___jp_3111_;
}
else
{
lean_object* v___y_3175_; uint8_t v___y_3176_; 
lean_inc_ref(v___y_3166_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v___y_3166_, v___y_3170_, v___y_3169_, v___y_3167_, v___y_3168_);
v___y_3175_ = _res.v0;
v___y_3176_ = _res.v1;
}
if (v___y_3176_ == 0)
{
lean_object* v___x_3177_; uint8_t v___x_3178_; 
v___x_3177_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6);
v___x_3178_ = l_Lean_Expr_isApp(v___y_3166_);
if (v___x_3178_ == 0)
{
lean_object* v___x_3179_; 
lean_dec_ref(v___y_3166_);
v___x_3179_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7));
v___y_3141_ = v___y_3164_;
v___y_3142_ = v___x_3177_;
v___y_3143_ = v___y_3175_;
v___y_3144_ = v___y_3165_;
v___y_3145_ = v___y_3167_;
v___y_3146_ = v___y_3168_;
v___y_3147_ = v___y_3169_;
v___y_3148_ = v___y_3170_;
v___y_3149_ = v___x_3179_;
goto v___jp_3140_;
}
else
{
lean_object* v___x_3180_; lean_object* v___x_3181_; 
v___x_3180_ = l_Lean_Expr_getAppNumArgs(v___y_3166_);
v___x_3181_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3180_, v___y_3166_);
lean_dec_ref(v___y_3166_);
lean_dec(v___x_3180_);
v___y_3141_ = v___y_3164_;
v___y_3142_ = v___x_3177_;
v___y_3143_ = v___y_3175_;
v___y_3144_ = v___y_3165_;
v___y_3145_ = v___y_3167_;
v___y_3146_ = v___y_3168_;
v___y_3147_ = v___y_3169_;
v___y_3148_ = v___y_3170_;
v___y_3149_ = v___x_3181_;
goto v___jp_3140_;
}
}
else
{
lean_dec_ref(v___y_3166_);
v___y_3129_ = v___y_3164_;
v___y_3130_ = v___y_3165_;
v___y_3131_ = v___y_3167_;
v___y_3132_ = v___y_3168_;
v___y_3133_ = v___y_3169_;
v___y_3134_ = v___y_3170_;
v_a_3135_ = v___y_3175_;
goto v___jp_3128_;
}
}
}
else
{
lean_object* v_a_3182_; 
lean_dec_ref(v___y_3166_);
v_a_3182_ = lean_ctor_get(v___y_3171_, 0);
lean_inc(v_a_3182_);
lean_dec_ref_known(v___y_3171_, 1);
v___y_3129_ = v___y_3164_;
v___y_3130_ = v___y_3165_;
v___y_3131_ = v___y_3167_;
v___y_3132_ = v___y_3168_;
v___y_3133_ = v___y_3169_;
v___y_3134_ = v___y_3170_;
v_a_3135_ = v_a_3182_;
goto v___jp_3128_;
}
}
v___jp_3183_:
{
uint8_t v_useDecide_3190_; 
v_useDecide_3190_ = lean_ctor_get_uint8(v_config_3050_, sizeof(void*)*1);
if (v_useDecide_3190_ == 0)
{
v___y_3112_ = v___y_3184_;
v___y_3113_ = v_isHEq_3185_;
v___y_3114_ = v___y_3186_;
v___y_3115_ = v___y_3187_;
v___y_3116_ = v___y_3188_;
v___y_3117_ = v___y_3189_;
goto v___jp_3111_;
}
else
{
uint8_t v___x_3191_; 
v___x_3191_ = l_Lean_Expr_hasFVar(v___x_3110_);
if (v___x_3191_ == 0)
{
lean_object* v___y_3192_; uint8_t v___y_3193_; 
lean_inc_ref(v___x_3110_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_3110_, v___y_3187_);
v___y_3192_ = _res.v0;
v___y_3193_ = _res.v1;
}
if (v___y_3193_ == 0)
{
uint8_t v___x_3194_; 
v___x_3194_ = l_Lean_Expr_hasMVar(v___y_3192_);
if (v___x_3194_ == 0)
{
uint8_t v___x_3195_; 
v___x_3195_ = l_Lean_Expr_hasFVar(v___y_3192_);
lean_dec(v___y_3192_);
if (v___x_3195_ == 0)
{
lean_object* v___y_3196_; uint8_t v___y_3197_; 
lean_inc_ref(v___x_3110_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecide(v___x_3110_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_);
v___y_3196_ = _res.v0;
v___y_3197_ = _res.v1;
}
if (v___y_3197_ == 0)
{
lean_object* v___x_3198_; uint8_t v_transparency_3199_; uint8_t v___x_3200_; uint8_t v___x_3201_; 
v___x_3198_ = l_Lean_Meta_Context_config(v___y_3186_);
v_transparency_3199_ = lean_ctor_get_uint8(v___x_3198_, 9);
lean_dec_ref(v___x_3198_);
v___x_3200_ = 1;
v___x_3201_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3199_, v___x_3200_);
if (v___x_3201_ == 0)
{
lean_object* v_keyedConfig_3202_; uint8_t v_trackZetaDelta_3203_; lean_object* v_zetaDeltaSet_3204_; lean_object* v_lctx_3205_; lean_object* v_localInstances_3206_; lean_object* v_defEqCtx_x3f_3207_; lean_object* v_synthPendingDepth_3208_; lean_object* v_customCanUnfoldPredicate_x3f_3209_; uint8_t v_univApprox_3210_; uint8_t v_inTypeClassResolution_3211_; uint8_t v_cacheInferType_3212_; lean_object* v___x_3213_; lean_object* v___x_3214_; lean_object* v___x_3215_; 
v_keyedConfig_3202_ = lean_ctor_get(v___y_3186_, 0);
v_trackZetaDelta_3203_ = lean_ctor_get_uint8(v___y_3186_, sizeof(void*)*7);
v_zetaDeltaSet_3204_ = lean_ctor_get(v___y_3186_, 1);
v_lctx_3205_ = lean_ctor_get(v___y_3186_, 2);
v_localInstances_3206_ = lean_ctor_get(v___y_3186_, 3);
v_defEqCtx_x3f_3207_ = lean_ctor_get(v___y_3186_, 4);
v_synthPendingDepth_3208_ = lean_ctor_get(v___y_3186_, 5);
v_customCanUnfoldPredicate_x3f_3209_ = lean_ctor_get(v___y_3186_, 6);
v_univApprox_3210_ = lean_ctor_get_uint8(v___y_3186_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3211_ = lean_ctor_get_uint8(v___y_3186_, sizeof(void*)*7 + 2);
v_cacheInferType_3212_ = lean_ctor_get_uint8(v___y_3186_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3202_);
v___x_3213_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3200_, v_keyedConfig_3202_);
lean_inc(v_customCanUnfoldPredicate_x3f_3209_);
lean_inc(v_synthPendingDepth_3208_);
lean_inc(v_defEqCtx_x3f_3207_);
lean_inc_ref(v_localInstances_3206_);
lean_inc_ref(v_lctx_3205_);
lean_inc(v_zetaDeltaSet_3204_);
v___x_3214_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3214_, 0, v___x_3213_);
lean_ctor_set(v___x_3214_, 1, v_zetaDeltaSet_3204_);
lean_ctor_set(v___x_3214_, 2, v_lctx_3205_);
lean_ctor_set(v___x_3214_, 3, v_localInstances_3206_);
lean_ctor_set(v___x_3214_, 4, v_defEqCtx_x3f_3207_);
lean_ctor_set(v___x_3214_, 5, v_synthPendingDepth_3208_);
lean_ctor_set(v___x_3214_, 6, v_customCanUnfoldPredicate_x3f_3209_);
lean_ctor_set_uint8(v___x_3214_, sizeof(void*)*7, v_trackZetaDelta_3203_);
lean_ctor_set_uint8(v___x_3214_, sizeof(void*)*7 + 1, v_univApprox_3210_);
lean_ctor_set_uint8(v___x_3214_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3211_);
lean_ctor_set_uint8(v___x_3214_, sizeof(void*)*7 + 3, v_cacheInferType_3212_);
lean_inc(v___y_3196_);
v___x_3215_ = lean_whnf(v___y_3196_, v___x_3214_, v___y_3187_, v___y_3188_, v___y_3189_);
lean_dec_ref_known(v___x_3214_, 7);
v___y_3164_ = v___y_3184_;
v___y_3165_ = v_isHEq_3185_;
v___y_3166_ = v___y_3196_;
v___y_3167_ = v___y_3188_;
v___y_3168_ = v___y_3189_;
v___y_3169_ = v___y_3187_;
v___y_3170_ = v___y_3186_;
v___y_3171_ = v___x_3215_;
goto v___jp_3163_;
}
else
{
lean_object* v___x_3216_; 
lean_inc(v___y_3196_);
v___x_3216_ = lean_whnf(v___y_3196_, v___y_3186_, v___y_3187_, v___y_3188_, v___y_3189_);
v___y_3164_ = v___y_3184_;
v___y_3165_ = v_isHEq_3185_;
v___y_3166_ = v___y_3196_;
v___y_3167_ = v___y_3188_;
v___y_3168_ = v___y_3189_;
v___y_3169_ = v___y_3187_;
v___y_3170_ = v___y_3186_;
v___y_3171_ = v___x_3216_;
goto v___jp_3163_;
}
}
else
{
v___y_3129_ = v___y_3184_;
v___y_3130_ = v_isHEq_3185_;
v___y_3131_ = v___y_3188_;
v___y_3132_ = v___y_3189_;
v___y_3133_ = v___y_3187_;
v___y_3134_ = v___y_3186_;
v_a_3135_ = v___y_3196_;
goto v___jp_3128_;
}
}
else
{
v___y_3112_ = v___y_3184_;
v___y_3113_ = v_isHEq_3185_;
v___y_3114_ = v___y_3186_;
v___y_3115_ = v___y_3187_;
v___y_3116_ = v___y_3188_;
v___y_3117_ = v___y_3189_;
goto v___jp_3111_;
}
}
else
{
lean_dec(v___y_3192_);
v___y_3112_ = v___y_3184_;
v___y_3113_ = v_isHEq_3185_;
v___y_3114_ = v___y_3186_;
v___y_3115_ = v___y_3187_;
v___y_3116_ = v___y_3188_;
v___y_3117_ = v___y_3189_;
goto v___jp_3111_;
}
}
else
{
uint8_t v_tag_3217_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3217_ = 1;
struct lean_results_1 _res = {v___y_3192_, v_tag_3217_};
return _res;
}
}
else
{
v___y_3112_ = v___y_3184_;
v___y_3113_ = v_isHEq_3185_;
v___y_3114_ = v___y_3186_;
v___y_3115_ = v___y_3187_;
v___y_3116_ = v___y_3188_;
v___y_3117_ = v___y_3189_;
goto v___jp_3111_;
}
}
}
v___jp_3218_:
{
lean_object* v___y_3224_; uint8_t v___y_3225_; 
lean_inc_ref(v___x_3110_);
{
struct lean_results_1 _res = l_Lean_Meta_matchHEq_x3f(v___x_3110_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3224_ = _res.v0;
v___y_3225_ = _res.v1;
}
if (v___y_3225_ == 0)
{
if (lean_obj_tag(v___y_3224_) == 1)
{
lean_object* v_val_3226_; lean_object* v_snd_3227_; lean_object* v_snd_3228_; lean_object* v_fst_3229_; lean_object* v_fst_3230_; lean_object* v_fst_3231_; lean_object* v_snd_3232_; lean_object* v___x_3234_; uint8_t v_isShared_3235_; uint8_t v_isSharedCheck_3289_; 
v_val_3226_ = lean_ctor_get(v___y_3224_, 0);
lean_inc(v_val_3226_);
lean_dec_ref_known(v___y_3224_, 1);
v_snd_3227_ = lean_ctor_get(v_val_3226_, 1);
lean_inc(v_snd_3227_);
v_snd_3228_ = lean_ctor_get(v_snd_3227_, 1);
lean_inc(v_snd_3228_);
v_fst_3229_ = lean_ctor_get(v_val_3226_, 0);
lean_inc(v_fst_3229_);
lean_dec(v_val_3226_);
v_fst_3230_ = lean_ctor_get(v_snd_3227_, 0);
lean_inc(v_fst_3230_);
lean_dec(v_snd_3227_);
v_fst_3231_ = lean_ctor_get(v_snd_3228_, 0);
v_snd_3232_ = lean_ctor_get(v_snd_3228_, 1);
v_isSharedCheck_3289_ = !lean_is_exclusive(v_snd_3228_);
if (v_isSharedCheck_3289_ == 0)
{
v___x_3234_ = v_snd_3228_;
v_isShared_3235_ = v_isSharedCheck_3289_;
goto v_resetjp_3233_;
}
else
{
lean_inc(v_snd_3232_);
lean_inc(v_fst_3231_);
lean_dec(v_snd_3228_);
v___x_3234_ = lean_box(0);
v_isShared_3235_ = v_isSharedCheck_3289_;
goto v_resetjp_3233_;
}
v_resetjp_3233_:
{
lean_object* v___y_3236_; uint8_t v___y_3237_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_fst_3230_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3236_ = _res.v0;
v___y_3237_ = _res.v1;
}
if (v___y_3237_ == 0)
{
if (lean_obj_tag(v___y_3236_) == 1)
{
lean_object* v_val_3238_; lean_object* v___x_3240_; uint8_t v_isShared_3241_; uint8_t v_isSharedCheck_3287_; 
v_val_3238_ = lean_ctor_get(v___y_3236_, 0);
v_isSharedCheck_3287_ = !lean_is_exclusive(v___y_3236_);
if (v_isSharedCheck_3287_ == 0)
{
v___x_3240_ = v___y_3236_;
v_isShared_3241_ = v_isSharedCheck_3287_;
goto v_resetjp_3239_;
}
else
{
lean_inc(v_val_3238_);
lean_dec(v___y_3236_);
v___x_3240_ = lean_box(0);
v_isShared_3241_ = v_isSharedCheck_3287_;
goto v_resetjp_3239_;
}
v_resetjp_3239_:
{
lean_object* v___y_3242_; uint8_t v___y_3243_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_snd_3232_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3242_ = _res.v0;
v___y_3243_ = _res.v1;
}
if (v___y_3243_ == 0)
{
if (lean_obj_tag(v___y_3242_) == 1)
{
lean_object* v_val_3244_; lean_object* v___x_3246_; uint8_t v_isShared_3247_; uint8_t v_isSharedCheck_3285_; 
v_val_3244_ = lean_ctor_get(v___y_3242_, 0);
v_isSharedCheck_3285_ = !lean_is_exclusive(v___y_3242_);
if (v_isSharedCheck_3285_ == 0)
{
v___x_3246_ = v___y_3242_;
v_isShared_3247_ = v_isSharedCheck_3285_;
goto v_resetjp_3245_;
}
else
{
lean_inc(v_val_3244_);
lean_dec(v___y_3242_);
v___x_3246_ = lean_box(0);
v_isShared_3247_ = v_isSharedCheck_3285_;
goto v_resetjp_3245_;
}
v_resetjp_3245_:
{
lean_object* v_toConstantVal_3248_; lean_object* v_induct_3249_; lean_object* v___y_3250_; uint8_t v___y_3251_; 
v_toConstantVal_3248_ = lean_ctor_get(v_val_3238_, 0);
lean_inc_ref(v_toConstantVal_3248_);
v_induct_3249_ = lean_ctor_get(v_val_3238_, 1);
lean_inc(v_induct_3249_);
lean_dec(v_val_3238_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_3249_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3250_ = _res.v0;
v___y_3251_ = _res.v1;
}
if (v___y_3251_ == 0)
{
lean_object* v_toConstantVal_3252_; lean_object* v_name_3253_; lean_object* v_name_3254_; uint8_t v___x_3255_; 
v_toConstantVal_3252_ = lean_ctor_get(v_val_3244_, 0);
lean_inc_ref(v_toConstantVal_3252_);
lean_dec(v_val_3244_);
v_name_3253_ = lean_ctor_get(v_toConstantVal_3248_, 0);
lean_inc(v_name_3253_);
lean_dec_ref(v_toConstantVal_3248_);
v_name_3254_ = lean_ctor_get(v_toConstantVal_3252_, 0);
lean_inc(v_name_3254_);
lean_dec_ref(v_toConstantVal_3252_);
v___x_3255_ = lean_name_eq(v_name_3253_, v_name_3254_);
lean_dec(v_name_3254_);
lean_dec(v_name_3253_);
if (v___x_3255_ == 0)
{
uint8_t v___x_3256_; 
v___x_3256_ = lean_unbox(v___y_3250_);
lean_dec(v___y_3250_);
if (v___x_3256_ == 0)
{
lean_del_object(v___x_3246_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
lean_dec(v_fst_3231_);
lean_dec(v_fst_3229_);
v___y_3184_ = v_isEq_3219_;
v_isHEq_3185_ = v___x_3061_;
v___y_3186_ = v___y_3220_;
v___y_3187_ = v___y_3221_;
v___y_3188_ = v___y_3222_;
v___y_3189_ = v___y_3223_;
goto v___jp_3183_;
}
else
{
lean_object* v___y_3257_; uint8_t v___y_3258_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_3229_, v_fst_3231_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3257_ = _res.v0;
v___y_3258_ = _res.v1;
}
if (v___y_3258_ == 0)
{
uint8_t v___x_3259_; 
v___x_3259_ = lean_unbox(v___y_3257_);
lean_dec(v___y_3257_);
if (v___x_3259_ == 0)
{
lean_del_object(v___x_3246_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
v___y_3184_ = v_isEq_3219_;
v_isHEq_3185_ = v___x_3061_;
v___y_3186_ = v___y_3220_;
v___y_3187_ = v___y_3221_;
v___y_3188_ = v___y_3222_;
v___y_3189_ = v___y_3223_;
goto v___jp_3183_;
}
else
{
lean_object* v___y_3260_; uint8_t v___y_3261_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec_ref(v_config_3050_);
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3051_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3260_ = _res.v0;
v___y_3261_ = _res.v1;
}
if (v___y_3261_ == 0)
{
lean_object* v___x_3262_; lean_object* v___y_3263_; uint8_t v___y_3264_; 
v___x_3262_ = l_Lean_LocalDecl_toExpr(v_val_3083_);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___x_3262_, v___x_3061_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3263_ = _res.v0;
v___y_3264_ = _res.v1;
}
if (v___y_3264_ == 0)
{
lean_object* v___y_3265_; uint8_t v___y_3266_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_3260_, v___y_3263_, v___y_3220_, v___y_3221_, v___y_3222_, v___y_3223_);
v___y_3265_ = _res.v0;
v___y_3266_ = _res.v1;
}
if (v___y_3266_ == 0)
{
lean_object* v___y_3267_; uint8_t v___y_3268_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3051_, v___y_3265_, v___y_3221_);
v___y_3267_ = _res.v0;
v___y_3268_ = _res.v1;
}
if (v___y_3268_ == 0)
{
lean_object* v___x_3269_; lean_object* v___x_3271_; 
lean_dec(v___y_3267_);
v___x_3269_ = lean_box(v___x_3061_);
if (v_isShared_3247_ == 0)
{
lean_ctor_set(v___x_3246_, 0, v___x_3269_);
v___x_3271_ = v___x_3246_;
goto v_reusejp_3270_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v___x_3269_);
v___x_3271_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3270_;
}
v_reusejp_3270_:
{
lean_object* v___x_3273_; 
if (v_isShared_3235_ == 0)
{
lean_ctor_set(v___x_3234_, 1, v___x_3087_);
lean_ctor_set(v___x_3234_, 0, v___x_3271_);
v___x_3273_ = v___x_3234_;
goto v_reusejp_3272_;
}
else
{
lean_object* v_reuseFailAlloc_3277_; 
v_reuseFailAlloc_3277_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3277_, 0, v___x_3271_);
lean_ctor_set(v_reuseFailAlloc_3277_, 1, v___x_3087_);
v___x_3273_ = v_reuseFailAlloc_3277_;
goto v_reusejp_3272_;
}
v_reusejp_3272_:
{
lean_object* v___x_3275_; 
if (v_isShared_3241_ == 0)
{
lean_ctor_set_tag(v___x_3240_, 0);
lean_ctor_set(v___x_3240_, 0, v___x_3273_);
v___x_3275_ = v___x_3240_;
goto v_reusejp_3274_;
}
else
{
lean_object* v_reuseFailAlloc_3276_; 
v_reuseFailAlloc_3276_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3276_, 0, v___x_3273_);
v___x_3275_ = v_reuseFailAlloc_3276_;
goto v_reusejp_3274_;
}
v_reusejp_3274_:
{
v_a_3068_ = v___x_3275_;
goto v___jp_3067_;
}
}
}
}
else
{
uint8_t v_tag_3279_; 
lean_del_object(v___x_3246_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_tag_3279_ = 1;
struct lean_results_1 _res = {v___y_3267_, v_tag_3279_};
return _res;
}
}
else
{
uint8_t v_tag_3280_; 
lean_del_object(v___x_3246_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3280_ = 1;
struct lean_results_1 _res = {v___y_3265_, v_tag_3280_};
return _res;
}
}
else
{
uint8_t v_tag_3281_; 
lean_dec(v___y_3260_);
lean_del_object(v___x_3246_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3281_ = 1;
struct lean_results_1 _res = {v___y_3263_, v_tag_3281_};
return _res;
}
}
else
{
uint8_t v_tag_3282_; 
lean_del_object(v___x_3246_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3282_ = 1;
struct lean_results_1 _res = {v___y_3260_, v_tag_3282_};
return _res;
}
}
}
else
{
uint8_t v_tag_3283_; 
lean_del_object(v___x_3246_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3283_ = 1;
struct lean_results_1 _res = {v___y_3257_, v_tag_3283_};
return _res;
}
}
}
else
{
lean_dec(v___y_3250_);
lean_del_object(v___x_3246_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
lean_dec(v_fst_3231_);
lean_dec(v_fst_3229_);
v___y_3184_ = v_isEq_3219_;
v_isHEq_3185_ = v___x_3061_;
v___y_3186_ = v___y_3220_;
v___y_3187_ = v___y_3221_;
v___y_3188_ = v___y_3222_;
v___y_3189_ = v___y_3223_;
goto v___jp_3183_;
}
}
else
{
uint8_t v_tag_3284_; 
lean_dec_ref(v_toConstantVal_3248_);
lean_del_object(v___x_3246_);
lean_dec(v_val_3244_);
lean_del_object(v___x_3240_);
lean_del_object(v___x_3234_);
lean_dec(v_fst_3231_);
lean_dec(v_fst_3229_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3284_ = 1;
struct lean_results_1 _res = {v___y_3250_, v_tag_3284_};
return _res;
}
}
}
else
{
lean_dec(v___y_3242_);
lean_del_object(v___x_3240_);
lean_dec(v_val_3238_);
lean_del_object(v___x_3234_);
lean_dec(v_fst_3231_);
lean_dec(v_fst_3229_);
v___y_3184_ = v_isEq_3219_;
v_isHEq_3185_ = v___x_3061_;
v___y_3186_ = v___y_3220_;
v___y_3187_ = v___y_3221_;
v___y_3188_ = v___y_3222_;
v___y_3189_ = v___y_3223_;
goto v___jp_3183_;
}
}
else
{
uint8_t v_tag_3286_; 
lean_del_object(v___x_3240_);
lean_dec(v_val_3238_);
lean_del_object(v___x_3234_);
lean_dec(v_fst_3231_);
lean_dec(v_fst_3229_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3286_ = 1;
struct lean_results_1 _res = {v___y_3242_, v_tag_3286_};
return _res;
}
}
}
else
{
lean_dec(v___y_3236_);
lean_del_object(v___x_3234_);
lean_dec(v_snd_3232_);
lean_dec(v_fst_3231_);
lean_dec(v_fst_3229_);
v___y_3184_ = v_isEq_3219_;
v_isHEq_3185_ = v___x_3061_;
v___y_3186_ = v___y_3220_;
v___y_3187_ = v___y_3221_;
v___y_3188_ = v___y_3222_;
v___y_3189_ = v___y_3223_;
goto v___jp_3183_;
}
}
else
{
uint8_t v_tag_3288_; 
lean_del_object(v___x_3234_);
lean_dec(v_snd_3232_);
lean_dec(v_fst_3231_);
lean_dec(v_fst_3229_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3288_ = 1;
struct lean_results_1 _res = {v___y_3236_, v_tag_3288_};
return _res;
}
}
}
else
{
lean_dec(v___y_3224_);
v___y_3184_ = v_isEq_3219_;
v_isHEq_3185_ = v___x_3109_;
v___y_3186_ = v___y_3220_;
v___y_3187_ = v___y_3221_;
v___y_3188_ = v___y_3222_;
v___y_3189_ = v___y_3223_;
goto v___jp_3183_;
}
}
else
{
uint8_t v_tag_3290_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3290_ = 1;
struct lean_results_1 _res = {v___y_3224_, v_tag_3290_};
return _res;
}
}
v___jp_3291_:
{
lean_object* v___y_3296_; uint8_t v___y_3297_; 
lean_inc_ref(v___x_3110_);
{
struct lean_results_1 _res = l_Lean_Meta_matchEq_x3f(v___x_3110_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
v___y_3296_ = _res.v0;
v___y_3297_ = _res.v1;
}
if (v___y_3297_ == 0)
{
if (lean_obj_tag(v___y_3296_) == 1)
{
lean_object* v_val_3298_; lean_object* v_snd_3299_; lean_object* v_fst_3300_; lean_object* v_snd_3301_; lean_object* v___x_3303_; uint8_t v_isShared_3304_; uint8_t v_isSharedCheck_3351_; 
v_val_3298_ = lean_ctor_get(v___y_3296_, 0);
lean_inc(v_val_3298_);
lean_dec_ref_known(v___y_3296_, 1);
v_snd_3299_ = lean_ctor_get(v_val_3298_, 1);
lean_inc(v_snd_3299_);
lean_dec(v_val_3298_);
v_fst_3300_ = lean_ctor_get(v_snd_3299_, 0);
v_snd_3301_ = lean_ctor_get(v_snd_3299_, 1);
v_isSharedCheck_3351_ = !lean_is_exclusive(v_snd_3299_);
if (v_isSharedCheck_3351_ == 0)
{
v___x_3303_ = v_snd_3299_;
v_isShared_3304_ = v_isSharedCheck_3351_;
goto v_resetjp_3302_;
}
else
{
lean_inc(v_snd_3301_);
lean_inc(v_fst_3300_);
lean_dec(v_snd_3299_);
v___x_3303_ = lean_box(0);
v_isShared_3304_ = v_isSharedCheck_3351_;
goto v_resetjp_3302_;
}
v_resetjp_3302_:
{
lean_object* v___y_3305_; uint8_t v___y_3306_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_fst_3300_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
v___y_3305_ = _res.v0;
v___y_3306_ = _res.v1;
}
if (v___y_3306_ == 0)
{
if (lean_obj_tag(v___y_3305_) == 1)
{
lean_object* v_val_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3349_; 
v_val_3307_ = lean_ctor_get(v___y_3305_, 0);
v_isSharedCheck_3349_ = !lean_is_exclusive(v___y_3305_);
if (v_isSharedCheck_3349_ == 0)
{
v___x_3309_ = v___y_3305_;
v_isShared_3310_ = v_isSharedCheck_3349_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_val_3307_);
lean_dec(v___y_3305_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3349_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v___y_3311_; uint8_t v___y_3312_; 
{
struct lean_results_1 _res = l_Lean_Meta_matchConstructorApp_x3f(v_snd_3301_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
v___y_3311_ = _res.v0;
v___y_3312_ = _res.v1;
}
if (v___y_3312_ == 0)
{
if (lean_obj_tag(v___y_3311_) == 1)
{
lean_object* v_val_3313_; lean_object* v___x_3315_; uint8_t v_isShared_3316_; uint8_t v_isSharedCheck_3347_; 
v_val_3313_ = lean_ctor_get(v___y_3311_, 0);
v_isSharedCheck_3347_ = !lean_is_exclusive(v___y_3311_);
if (v_isSharedCheck_3347_ == 0)
{
v___x_3315_ = v___y_3311_;
v_isShared_3316_ = v_isSharedCheck_3347_;
goto v_resetjp_3314_;
}
else
{
lean_inc(v_val_3313_);
lean_dec(v___y_3311_);
v___x_3315_ = lean_box(0);
v_isShared_3316_ = v_isSharedCheck_3347_;
goto v_resetjp_3314_;
}
v_resetjp_3314_:
{
lean_object* v_toConstantVal_3317_; lean_object* v_induct_3318_; lean_object* v___y_3319_; uint8_t v___y_3320_; 
v_toConstantVal_3317_ = lean_ctor_get(v_val_3307_, 0);
lean_inc_ref(v_toConstantVal_3317_);
v_induct_3318_ = lean_ctor_get(v_val_3307_, 1);
lean_inc(v_induct_3318_);
lean_dec(v_val_3307_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_3318_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
v___y_3319_ = _res.v0;
v___y_3320_ = _res.v1;
}
if (v___y_3320_ == 0)
{
lean_object* v_toConstantVal_3321_; lean_object* v_name_3322_; lean_object* v_name_3323_; uint8_t v___x_3324_; 
v_toConstantVal_3321_ = lean_ctor_get(v_val_3313_, 0);
lean_inc_ref(v_toConstantVal_3321_);
lean_dec(v_val_3313_);
v_name_3322_ = lean_ctor_get(v_toConstantVal_3317_, 0);
lean_inc(v_name_3322_);
lean_dec_ref(v_toConstantVal_3317_);
v_name_3323_ = lean_ctor_get(v_toConstantVal_3321_, 0);
lean_inc(v_name_3323_);
lean_dec_ref(v_toConstantVal_3321_);
v___x_3324_ = lean_name_eq(v_name_3322_, v_name_3323_);
lean_dec(v_name_3323_);
lean_dec(v_name_3322_);
if (v___x_3324_ == 0)
{
uint8_t v___x_3325_; 
v___x_3325_ = lean_unbox(v___y_3319_);
lean_dec(v___y_3319_);
if (v___x_3325_ == 0)
{
lean_del_object(v___x_3315_);
lean_del_object(v___x_3309_);
lean_del_object(v___x_3303_);
v_isEq_3219_ = v___x_3061_;
v___y_3220_ = v___y_3292_;
v___y_3221_ = v___y_3293_;
v___y_3222_ = v___y_3294_;
v___y_3223_ = v___y_3295_;
goto v___jp_3218_;
}
else
{
lean_object* v___y_3326_; uint8_t v___y_3327_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec_ref(v_config_3050_);
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3051_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
v___y_3326_ = _res.v0;
v___y_3327_ = _res.v1;
}
if (v___y_3327_ == 0)
{
lean_object* v___x_3328_; lean_object* v___y_3329_; uint8_t v___y_3330_; 
v___x_3328_ = l_Lean_LocalDecl_toExpr(v_val_3083_);
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_3326_, v___x_3328_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_);
v___y_3329_ = _res.v0;
v___y_3330_ = _res.v1;
}
if (v___y_3330_ == 0)
{
lean_object* v___y_3331_; uint8_t v___y_3332_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3051_, v___y_3329_, v___y_3293_);
v___y_3331_ = _res.v0;
v___y_3332_ = _res.v1;
}
if (v___y_3332_ == 0)
{
lean_object* v___x_3333_; lean_object* v___x_3335_; 
lean_dec(v___y_3331_);
v___x_3333_ = lean_box(v___x_3061_);
if (v_isShared_3316_ == 0)
{
lean_ctor_set(v___x_3315_, 0, v___x_3333_);
v___x_3335_ = v___x_3315_;
goto v_reusejp_3334_;
}
else
{
lean_object* v_reuseFailAlloc_3342_; 
v_reuseFailAlloc_3342_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3342_, 0, v___x_3333_);
v___x_3335_ = v_reuseFailAlloc_3342_;
goto v_reusejp_3334_;
}
v_reusejp_3334_:
{
lean_object* v___x_3337_; 
if (v_isShared_3304_ == 0)
{
lean_ctor_set(v___x_3303_, 1, v___x_3087_);
lean_ctor_set(v___x_3303_, 0, v___x_3335_);
v___x_3337_ = v___x_3303_;
goto v_reusejp_3336_;
}
else
{
lean_object* v_reuseFailAlloc_3341_; 
v_reuseFailAlloc_3341_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3341_, 0, v___x_3335_);
lean_ctor_set(v_reuseFailAlloc_3341_, 1, v___x_3087_);
v___x_3337_ = v_reuseFailAlloc_3341_;
goto v_reusejp_3336_;
}
v_reusejp_3336_:
{
lean_object* v___x_3339_; 
if (v_isShared_3310_ == 0)
{
lean_ctor_set_tag(v___x_3309_, 0);
lean_ctor_set(v___x_3309_, 0, v___x_3337_);
v___x_3339_ = v___x_3309_;
goto v_reusejp_3338_;
}
else
{
lean_object* v_reuseFailAlloc_3340_; 
v_reuseFailAlloc_3340_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3340_, 0, v___x_3337_);
v___x_3339_ = v_reuseFailAlloc_3340_;
goto v_reusejp_3338_;
}
v_reusejp_3338_:
{
v_a_3068_ = v___x_3339_;
goto v___jp_3067_;
}
}
}
}
else
{
uint8_t v_tag_3343_; 
lean_del_object(v___x_3315_);
lean_del_object(v___x_3309_);
lean_del_object(v___x_3303_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_tag_3343_ = 1;
struct lean_results_1 _res = {v___y_3331_, v_tag_3343_};
return _res;
}
}
else
{
uint8_t v_tag_3344_; 
lean_del_object(v___x_3315_);
lean_del_object(v___x_3309_);
lean_del_object(v___x_3303_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3344_ = 1;
struct lean_results_1 _res = {v___y_3329_, v_tag_3344_};
return _res;
}
}
else
{
uint8_t v_tag_3345_; 
lean_del_object(v___x_3315_);
lean_del_object(v___x_3309_);
lean_del_object(v___x_3303_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3345_ = 1;
struct lean_results_1 _res = {v___y_3326_, v_tag_3345_};
return _res;
}
}
}
else
{
lean_dec(v___y_3319_);
lean_del_object(v___x_3315_);
lean_del_object(v___x_3309_);
lean_del_object(v___x_3303_);
v_isEq_3219_ = v___x_3061_;
v___y_3220_ = v___y_3292_;
v___y_3221_ = v___y_3293_;
v___y_3222_ = v___y_3294_;
v___y_3223_ = v___y_3295_;
goto v___jp_3218_;
}
}
else
{
uint8_t v_tag_3346_; 
lean_dec_ref(v_toConstantVal_3317_);
lean_del_object(v___x_3315_);
lean_dec(v_val_3313_);
lean_del_object(v___x_3309_);
lean_del_object(v___x_3303_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3346_ = 1;
struct lean_results_1 _res = {v___y_3319_, v_tag_3346_};
return _res;
}
}
}
else
{
lean_dec(v___y_3311_);
lean_del_object(v___x_3309_);
lean_dec(v_val_3307_);
lean_del_object(v___x_3303_);
v_isEq_3219_ = v___x_3061_;
v___y_3220_ = v___y_3292_;
v___y_3221_ = v___y_3293_;
v___y_3222_ = v___y_3294_;
v___y_3223_ = v___y_3295_;
goto v___jp_3218_;
}
}
else
{
uint8_t v_tag_3348_; 
lean_del_object(v___x_3309_);
lean_dec(v_val_3307_);
lean_del_object(v___x_3303_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3348_ = 1;
struct lean_results_1 _res = {v___y_3311_, v_tag_3348_};
return _res;
}
}
}
else
{
lean_dec(v___y_3305_);
lean_del_object(v___x_3303_);
lean_dec(v_snd_3301_);
v_isEq_3219_ = v___x_3061_;
v___y_3220_ = v___y_3292_;
v___y_3221_ = v___y_3293_;
v___y_3222_ = v___y_3294_;
v___y_3223_ = v___y_3295_;
goto v___jp_3218_;
}
}
else
{
uint8_t v_tag_3350_; 
lean_del_object(v___x_3303_);
lean_dec(v_snd_3301_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3350_ = 1;
struct lean_results_1 _res = {v___y_3305_, v_tag_3350_};
return _res;
}
}
}
else
{
lean_dec(v___y_3296_);
v_isEq_3219_ = v___x_3109_;
v___y_3220_ = v___y_3292_;
v___y_3221_ = v___y_3293_;
v___y_3222_ = v___y_3294_;
v___y_3223_ = v___y_3295_;
goto v___jp_3218_;
}
}
else
{
uint8_t v_tag_3352_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3352_ = 1;
struct lean_results_1 _res = {v___y_3296_, v_tag_3352_};
return _res;
}
}
v___jp_3353_:
{
lean_object* v___y_3358_; uint8_t v___y_3359_; 
lean_inc_ref(v___x_3110_);
{
struct lean_results_1 _res = l_Lean_refutableHasNotBit_x3f(v___x_3110_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v___y_3358_ = _res.v0;
v___y_3359_ = _res.v1;
}
if (v___y_3359_ == 0)
{
if (lean_obj_tag(v___y_3358_) == 1)
{
lean_object* v_val_3360_; lean_object* v___x_3362_; uint8_t v_isShared_3363_; uint8_t v_isSharedCheck_3380_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec_ref(v_config_3050_);
v_val_3360_ = lean_ctor_get(v___y_3358_, 0);
v_isSharedCheck_3380_ = !lean_is_exclusive(v___y_3358_);
if (v_isSharedCheck_3380_ == 0)
{
v___x_3362_ = v___y_3358_;
v_isShared_3363_ = v_isSharedCheck_3380_;
goto v_resetjp_3361_;
}
else
{
lean_inc(v_val_3360_);
lean_dec(v___y_3358_);
v___x_3362_ = lean_box(0);
v_isShared_3363_ = v_isSharedCheck_3380_;
goto v_resetjp_3361_;
}
v_resetjp_3361_:
{
lean_object* v___y_3364_; uint8_t v___y_3365_; 
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3051_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v___y_3364_ = _res.v0;
v___y_3365_ = _res.v1;
}
if (v___y_3365_ == 0)
{
lean_object* v___x_3366_; lean_object* v___y_3367_; uint8_t v___y_3368_; 
v___x_3366_ = l_Lean_LocalDecl_toExpr(v_val_3083_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_3364_, v_val_3360_, v___x_3366_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v___y_3367_ = _res.v0;
v___y_3368_ = _res.v1;
}
if (v___y_3368_ == 0)
{
lean_object* v___y_3369_; uint8_t v___y_3370_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3051_, v___y_3367_, v___y_3355_);
v___y_3369_ = _res.v0;
v___y_3370_ = _res.v1;
}
if (v___y_3370_ == 0)
{
lean_object* v___x_3371_; lean_object* v___x_3373_; 
lean_dec(v___y_3369_);
v___x_3371_ = lean_box(v___x_3061_);
if (v_isShared_3363_ == 0)
{
lean_ctor_set(v___x_3362_, 0, v___x_3371_);
v___x_3373_ = v___x_3362_;
goto v_reusejp_3372_;
}
else
{
lean_object* v_reuseFailAlloc_3376_; 
v_reuseFailAlloc_3376_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3376_, 0, v___x_3371_);
v___x_3373_ = v_reuseFailAlloc_3376_;
goto v_reusejp_3372_;
}
v_reusejp_3372_:
{
lean_object* v___x_3374_; lean_object* v___x_3375_; 
v___x_3374_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3374_, 0, v___x_3373_);
lean_ctor_set(v___x_3374_, 1, v___x_3087_);
v___x_3375_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3375_, 0, v___x_3374_);
v_a_3068_ = v___x_3375_;
goto v___jp_3067_;
}
}
else
{
uint8_t v_tag_3377_; 
lean_del_object(v___x_3362_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_tag_3377_ = 1;
struct lean_results_1 _res = {v___y_3369_, v_tag_3377_};
return _res;
}
}
else
{
uint8_t v_tag_3378_; 
lean_del_object(v___x_3362_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3378_ = 1;
struct lean_results_1 _res = {v___y_3367_, v_tag_3378_};
return _res;
}
}
else
{
uint8_t v_tag_3379_; 
lean_del_object(v___x_3362_);
lean_dec(v_val_3360_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3379_ = 1;
struct lean_results_1 _res = {v___y_3364_, v_tag_3379_};
return _res;
}
}
}
else
{
lean_object* v___y_3381_; uint8_t v___y_3382_; 
lean_dec(v___y_3358_);
lean_inc_ref(v___x_3110_);
{
struct lean_results_1 _res = l_Lean_Meta_matchNe_x3f(v___x_3110_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v___y_3381_ = _res.v0;
v___y_3382_ = _res.v1;
}
if (v___y_3382_ == 0)
{
if (lean_obj_tag(v___y_3381_) == 1)
{
lean_object* v_val_3383_; lean_object* v___x_3385_; uint8_t v_isShared_3386_; uint8_t v_isSharedCheck_3419_; 
v_val_3383_ = lean_ctor_get(v___y_3381_, 0);
v_isSharedCheck_3419_ = !lean_is_exclusive(v___y_3381_);
if (v_isSharedCheck_3419_ == 0)
{
v___x_3385_ = v___y_3381_;
v_isShared_3386_ = v_isSharedCheck_3419_;
goto v_resetjp_3384_;
}
else
{
lean_inc(v_val_3383_);
lean_dec(v___y_3381_);
v___x_3385_ = lean_box(0);
v_isShared_3386_ = v_isSharedCheck_3419_;
goto v_resetjp_3384_;
}
v_resetjp_3384_:
{
lean_object* v_snd_3387_; lean_object* v_fst_3388_; lean_object* v_snd_3389_; lean_object* v___x_3391_; uint8_t v_isShared_3392_; uint8_t v_isSharedCheck_3418_; 
v_snd_3387_ = lean_ctor_get(v_val_3383_, 1);
lean_inc(v_snd_3387_);
lean_dec(v_val_3383_);
v_fst_3388_ = lean_ctor_get(v_snd_3387_, 0);
v_snd_3389_ = lean_ctor_get(v_snd_3387_, 1);
v_isSharedCheck_3418_ = !lean_is_exclusive(v_snd_3387_);
if (v_isSharedCheck_3418_ == 0)
{
v___x_3391_ = v_snd_3387_;
v_isShared_3392_ = v_isSharedCheck_3418_;
goto v_resetjp_3390_;
}
else
{
lean_inc(v_snd_3389_);
lean_inc(v_fst_3388_);
lean_dec(v_snd_3387_);
v___x_3391_ = lean_box(0);
v_isShared_3392_ = v_isSharedCheck_3418_;
goto v_resetjp_3390_;
}
v_resetjp_3390_:
{
lean_object* v___y_3393_; uint8_t v___y_3394_; 
lean_inc(v_fst_3388_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_fst_3388_, v_snd_3389_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v___y_3393_ = _res.v0;
v___y_3394_ = _res.v1;
}
if (v___y_3394_ == 0)
{
uint8_t v___x_3395_; 
v___x_3395_ = lean_unbox(v___y_3393_);
lean_dec(v___y_3393_);
if (v___x_3395_ == 0)
{
lean_del_object(v___x_3391_);
lean_dec(v_fst_3388_);
lean_del_object(v___x_3385_);
v___y_3292_ = v___y_3354_;
v___y_3293_ = v___y_3355_;
v___y_3294_ = v___y_3356_;
v___y_3295_ = v___y_3357_;
goto v___jp_3291_;
}
else
{
lean_object* v___y_3396_; uint8_t v___y_3397_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec_ref(v_config_3050_);
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3051_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v___y_3396_ = _res.v0;
v___y_3397_ = _res.v1;
}
if (v___y_3397_ == 0)
{
lean_object* v___y_3398_; uint8_t v___y_3399_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqRefl(v_fst_3388_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v___y_3398_ = _res.v0;
v___y_3399_ = _res.v1;
}
if (v___y_3399_ == 0)
{
lean_object* v___x_3400_; lean_object* v___y_3401_; uint8_t v___y_3402_; 
v___x_3400_ = l_Lean_LocalDecl_toExpr(v_val_3083_);
{
struct lean_results_1 _res = l_Lean_Meta_mkAbsurd(v___y_3396_, v___y_3398_, v___x_3400_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_);
v___y_3401_ = _res.v0;
v___y_3402_ = _res.v1;
}
if (v___y_3402_ == 0)
{
lean_object* v___y_3403_; uint8_t v___y_3404_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3051_, v___y_3401_, v___y_3355_);
v___y_3403_ = _res.v0;
v___y_3404_ = _res.v1;
}
if (v___y_3404_ == 0)
{
lean_object* v___x_3405_; lean_object* v___x_3407_; 
lean_dec(v___y_3403_);
v___x_3405_ = lean_box(v___x_3061_);
if (v_isShared_3386_ == 0)
{
lean_ctor_set(v___x_3385_, 0, v___x_3405_);
v___x_3407_ = v___x_3385_;
goto v_reusejp_3406_;
}
else
{
lean_object* v_reuseFailAlloc_3412_; 
v_reuseFailAlloc_3412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3412_, 0, v___x_3405_);
v___x_3407_ = v_reuseFailAlloc_3412_;
goto v_reusejp_3406_;
}
v_reusejp_3406_:
{
lean_object* v___x_3409_; 
if (v_isShared_3392_ == 0)
{
lean_ctor_set(v___x_3391_, 1, v___x_3087_);
lean_ctor_set(v___x_3391_, 0, v___x_3407_);
v___x_3409_ = v___x_3391_;
goto v_reusejp_3408_;
}
else
{
lean_object* v_reuseFailAlloc_3411_; 
v_reuseFailAlloc_3411_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3411_, 0, v___x_3407_);
lean_ctor_set(v_reuseFailAlloc_3411_, 1, v___x_3087_);
v___x_3409_ = v_reuseFailAlloc_3411_;
goto v_reusejp_3408_;
}
v_reusejp_3408_:
{
lean_object* v___x_3410_; 
v___x_3410_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3410_, 0, v___x_3409_);
v_a_3068_ = v___x_3410_;
goto v___jp_3067_;
}
}
}
else
{
uint8_t v_tag_3413_; 
lean_del_object(v___x_3391_);
lean_del_object(v___x_3385_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_tag_3413_ = 1;
struct lean_results_1 _res = {v___y_3403_, v_tag_3413_};
return _res;
}
}
else
{
uint8_t v_tag_3414_; 
lean_del_object(v___x_3391_);
lean_del_object(v___x_3385_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3414_ = 1;
struct lean_results_1 _res = {v___y_3401_, v_tag_3414_};
return _res;
}
}
else
{
uint8_t v_tag_3415_; 
lean_dec(v___y_3396_);
lean_del_object(v___x_3391_);
lean_del_object(v___x_3385_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3415_ = 1;
struct lean_results_1 _res = {v___y_3398_, v_tag_3415_};
return _res;
}
}
else
{
uint8_t v_tag_3416_; 
lean_del_object(v___x_3391_);
lean_dec(v_fst_3388_);
lean_del_object(v___x_3385_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
v_tag_3416_ = 1;
struct lean_results_1 _res = {v___y_3396_, v_tag_3416_};
return _res;
}
}
}
else
{
uint8_t v_tag_3417_; 
lean_del_object(v___x_3391_);
lean_dec(v_fst_3388_);
lean_del_object(v___x_3385_);
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3417_ = 1;
struct lean_results_1 _res = {v___y_3393_, v_tag_3417_};
return _res;
}
}
}
}
else
{
lean_dec(v___y_3381_);
v___y_3292_ = v___y_3354_;
v___y_3293_ = v___y_3355_;
v___y_3294_ = v___y_3356_;
v___y_3295_ = v___y_3357_;
goto v___jp_3291_;
}
}
else
{
uint8_t v_tag_3420_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3420_ = 1;
struct lean_results_1 _res = {v___y_3381_, v_tag_3420_};
return _res;
}
}
}
else
{
uint8_t v_tag_3421_; 
lean_dec_ref(v___x_3110_);
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3421_ = 1;
struct lean_results_1 _res = {v___y_3358_, v_tag_3421_};
return _res;
}
}
}
else
{
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_a_3076_ = v___x_3088_;
goto v___jp_3075_;
}
v___jp_3089_:
{
uint8_t v_emptyType_3096_; 
v_emptyType_3096_ = lean_ctor_get_uint8(v_config_3050_, sizeof(void*)*1 + 1);
if (v_emptyType_3096_ == 0)
{
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_a_3076_ = v___x_3088_;
goto v___jp_3075_;
}
else
{
if (v___y_3090_ == 0)
{
if (v___y_3091_ == 0)
{
lean_object* v_searchFuel_3097_; lean_object* v___x_3098_; lean_object* v___y_3099_; uint8_t v___y_3100_; 
v_searchFuel_3097_ = lean_ctor_get(v_config_3050_, 0);
v___x_3098_ = l_Lean_LocalDecl_fvarId(v_val_3083_);
lean_dec(v_val_3083_);
lean_inc(v_searchFuel_3097_);
lean_inc(v_mvarId_3051_);
{
struct lean_results_1 _res = l_Lean_Meta_elimEmptyInductive(v_mvarId_3051_, v___x_3098_, v_searchFuel_3097_, v___y_3092_, v___y_3093_, v___y_3094_, v___y_3095_);
v___y_3099_ = _res.v0;
v___y_3100_ = _res.v1;
}
if (v___y_3100_ == 0)
{
uint8_t v___x_3101_; 
v___x_3101_ = lean_unbox(v___y_3099_);
lean_dec(v___y_3099_);
if (v___x_3101_ == 0)
{
lean_del_object(v___x_3085_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_a_3076_ = v___x_3088_;
goto v___jp_3075_;
}
else
{
lean_object* v___x_3102_; lean_object* v___x_3104_; 
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v___x_3102_ = lean_box(v___x_3061_);
if (v_isShared_3086_ == 0)
{
lean_ctor_set(v___x_3085_, 0, v___x_3102_);
v___x_3104_ = v___x_3085_;
goto v_reusejp_3103_;
}
else
{
lean_object* v_reuseFailAlloc_3107_; 
v_reuseFailAlloc_3107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3107_, 0, v___x_3102_);
v___x_3104_ = v_reuseFailAlloc_3107_;
goto v_reusejp_3103_;
}
v_reusejp_3103_:
{
lean_object* v___x_3105_; lean_object* v___x_3106_; 
v___x_3105_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3105_, 0, v___x_3104_);
lean_ctor_set(v___x_3105_, 1, v___x_3087_);
v___x_3106_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3106_, 0, v___x_3105_);
v_a_3068_ = v___x_3106_;
goto v___jp_3067_;
}
}
}
else
{
uint8_t v_tag_3108_; 
lean_del_object(v___x_3085_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
lean_dec(v_mvarId_3051_);
lean_dec_ref(v_config_3050_);
v_tag_3108_ = 1;
struct lean_results_1 _res = {v___y_3099_, v_tag_3108_};
return _res;
}
}
else
{
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_a_3076_ = v___x_3088_;
goto v___jp_3075_;
}
}
else
{
lean_del_object(v___x_3085_);
lean_dec(v_val_3083_);
lean_del_object(v___x_3065_);
lean_dec(v_snd_3063_);
v_a_3076_ = v___x_3088_;
goto v___jp_3075_;
}
}
}
}
}
else
{
lean_del_object(v___x_3065_);
v_a_3076_ = v_snd_3063_;
goto v___jp_3075_;
}
v___jp_3067_:
{
lean_object* v___x_3069_; lean_object* v___x_3071_; 
v___x_3069_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3069_, 0, v_a_3068_);
if (v_isShared_3066_ == 0)
{
lean_ctor_set(v___x_3065_, 0, v___x_3069_);
v___x_3071_ = v___x_3065_;
goto v_reusejp_3070_;
}
else
{
lean_object* v_reuseFailAlloc_3073_; 
v_reuseFailAlloc_3073_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3073_, 0, v___x_3069_);
lean_ctor_set(v_reuseFailAlloc_3073_, 1, v_snd_3063_);
v___x_3071_ = v_reuseFailAlloc_3073_;
goto v_reusejp_3070_;
}
v_reusejp_3070_:
{
uint8_t v_tag_3072_; 
v_tag_3072_ = 0;
struct lean_results_1 _res = {v___x_3071_, v_tag_3072_};
return _res;
}
}
v___jp_3075_:
{
lean_object* v___x_3077_; size_t v___x_3078_; size_t v___x_3079_; 
v___x_3077_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3077_, 0, v___x_3074_);
lean_ctor_set(v___x_3077_, 1, v_a_3076_);
v___x_3078_ = ((size_t)1ULL);
v___x_3079_ = lean_usize_add(v_i_3054_, v___x_3078_);
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7(v_config_3050_, v_mvarId_3051_, v_as_3052_, v_sz_3053_, v___x_3079_, v___x_3077_, v___y_3056_, v___y_3057_, v___y_3058_, v___y_3059_);
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5___boxed(lean_object* v_config_3461_, lean_object* v_mvarId_3462_, lean_object* v_as_3463_, lean_object* v_sz_3464_, lean_object* v_i_3465_, lean_object* v_b_3466_, lean_object* v___y_3467_, lean_object* v___y_3468_, lean_object* v___y_3469_, lean_object* v___y_3470_, lean_object* v___y_3471_){
_start:
{
size_t v_sz_boxed_3472_; size_t v_i_boxed_3473_; lean_object* v_res_3474_; 
v_sz_boxed_3472_ = lean_unbox_usize(v_sz_3464_);
lean_dec(v_sz_3464_);
v_i_boxed_3473_ = lean_unbox_usize(v_i_3465_);
lean_dec(v_i_3465_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5(v_config_3461_, v_mvarId_3462_, v_as_3463_, v_sz_boxed_3472_, v_i_boxed_3473_, v_b_3466_, v___y_3467_, v___y_3468_, v___y_3469_, v___y_3470_);
v_res_3474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3474_, 0, _res.v0);
}
lean_dec(v___y_3470_);
lean_dec_ref(v___y_3469_);
lean_dec(v___y_3468_);
lean_dec_ref(v___y_3467_);
lean_dec_ref(v_as_3463_);
return v_res_3474_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(lean_object* v_init_3475_, lean_object* v_config_3476_, lean_object* v_mvarId_3477_, lean_object* v_n_3478_, lean_object* v_b_3479_, lean_object* v___y_3480_, lean_object* v___y_3481_, lean_object* v___y_3482_, lean_object* v___y_3483_){
_start:
{
if (lean_ptr_tag(v_n_3478_) == 0)
{
lean_object* v_cs_3485_; lean_object* v___x_3486_; lean_object* v___x_3487_; size_t v_sz_3488_; size_t v___x_3489_; lean_object* v___y_3490_; uint8_t v___y_3491_; 
v_cs_3485_ = lean_ctor_get(v_n_3478_, 0);
v___x_3486_ = lean_box(0);
v___x_3487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3487_, 0, v___x_3486_);
lean_ctor_set(v___x_3487_, 1, v_b_3479_);
v_sz_3488_ = lean_array_size(v_cs_3485_);
v___x_3489_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4(v_init_3475_, v_config_3476_, v_mvarId_3477_, v_cs_3485_, v_sz_3488_, v___x_3489_, v___x_3487_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_);
v___y_3490_ = _res.v0;
v___y_3491_ = _res.v1;
}
if (v___y_3491_ == 0)
{
lean_object* v_fst_3492_; 
v_fst_3492_ = lean_ctor_get(v___y_3490_, 0);
if (!lean_is_scalar(v_fst_3492_))
{
lean_object* v_val_3496_; uint8_t v_tag_3497_; 
lean_inc_ref(v_fst_3492_);
lean_dec(v___y_3490_);
v_val_3496_ = lean_ctor_get(v_fst_3492_, 0);
lean_inc(v_val_3496_);
lean_dec_ref_known(v_fst_3492_, 1);
v_tag_3497_ = 0;
struct lean_results_1 _res = {v_val_3496_, v_tag_3497_};
return _res;
}
else
{
lean_object* v_snd_3493_; lean_object* v___x_3494_; uint8_t v_tag_3495_; 
v_snd_3493_ = lean_ctor_get(v___y_3490_, 1);
lean_inc(v_snd_3493_);
lean_dec(v___y_3490_);
v___x_3494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3494_, 0, v_snd_3493_);
v_tag_3495_ = 0;
struct lean_results_1 _res = {v___x_3494_, v_tag_3495_};
return _res;
}
}
else
{
uint8_t v_tag_3498_; 
v_tag_3498_ = 1;
struct lean_results_1 _res = {v___y_3490_, v_tag_3498_};
return _res;
}
}
else
{
lean_object* v_vs_3499_; lean_object* v___x_3500_; lean_object* v___x_3501_; size_t v_sz_3502_; size_t v___x_3503_; lean_object* v___y_3504_; uint8_t v___y_3505_; 
v_vs_3499_ = lean_ctor_get(v_n_3478_, 0);
v___x_3500_ = lean_box(0);
v___x_3501_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3501_, 0, v___x_3500_);
lean_ctor_set(v___x_3501_, 1, v_b_3479_);
v_sz_3502_ = lean_array_size(v_vs_3499_);
v___x_3503_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5(v_config_3476_, v_mvarId_3477_, v_vs_3499_, v_sz_3502_, v___x_3503_, v___x_3501_, v___y_3480_, v___y_3481_, v___y_3482_, v___y_3483_);
v___y_3504_ = _res.v0;
v___y_3505_ = _res.v1;
}
if (v___y_3505_ == 0)
{
lean_object* v_fst_3506_; 
v_fst_3506_ = lean_ctor_get(v___y_3504_, 0);
if (!lean_is_scalar(v_fst_3506_))
{
lean_object* v_val_3510_; uint8_t v_tag_3511_; 
lean_inc_ref(v_fst_3506_);
lean_dec(v___y_3504_);
v_val_3510_ = lean_ctor_get(v_fst_3506_, 0);
lean_inc(v_val_3510_);
lean_dec_ref_known(v_fst_3506_, 1);
v_tag_3511_ = 0;
struct lean_results_1 _res = {v_val_3510_, v_tag_3511_};
return _res;
}
else
{
lean_object* v_snd_3507_; lean_object* v___x_3508_; uint8_t v_tag_3509_; 
v_snd_3507_ = lean_ctor_get(v___y_3504_, 1);
lean_inc(v_snd_3507_);
lean_dec(v___y_3504_);
v___x_3508_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3508_, 0, v_snd_3507_);
v_tag_3509_ = 0;
struct lean_results_1 _res = {v___x_3508_, v_tag_3509_};
return _res;
}
}
else
{
uint8_t v_tag_3512_; 
v_tag_3512_ = 1;
struct lean_results_1 _res = {v___y_3504_, v_tag_3512_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4(lean_object* v_init_3513_, lean_object* v_config_3514_, lean_object* v_mvarId_3515_, lean_object* v_as_3516_, size_t v_sz_3517_, size_t v_i_3518_, lean_object* v_b_3519_, lean_object* v___y_3520_, lean_object* v___y_3521_, lean_object* v___y_3522_, lean_object* v___y_3523_){
_start:
{
uint8_t v___x_3525_; 
v___x_3525_ = lean_usize_dec_lt(v_i_3518_, v_sz_3517_);
if (v___x_3525_ == 0)
{
uint8_t v_tag_3526_; 
lean_dec(v_mvarId_3515_);
lean_dec_ref(v_config_3514_);
v_tag_3526_ = 0;
struct lean_results_1 _res = {v_b_3519_, v_tag_3526_};
return _res;
}
else
{
lean_object* v_snd_3527_; lean_object* v___x_3529_; uint8_t v_isShared_3530_; uint8_t v_isSharedCheck_3549_; 
v_snd_3527_ = lean_ctor_get(v_b_3519_, 1);
v_isSharedCheck_3549_ = !lean_is_exclusive(v_b_3519_);
if (v_isSharedCheck_3549_ == 0)
{
lean_object* v_unused_3550_; 
v_unused_3550_ = lean_ctor_get(v_b_3519_, 0);
lean_dec(v_unused_3550_);
v___x_3529_ = v_b_3519_;
v_isShared_3530_ = v_isSharedCheck_3549_;
goto v_resetjp_3528_;
}
else
{
lean_inc(v_snd_3527_);
lean_dec(v_b_3519_);
v___x_3529_ = lean_box(0);
v_isShared_3530_ = v_isSharedCheck_3549_;
goto v_resetjp_3528_;
}
v_resetjp_3528_:
{
lean_object* v___x_3531_; lean_object* v_a_3532_; lean_object* v___y_3533_; uint8_t v___y_3534_; 
v___x_3531_ = lean_box(0);
v_a_3532_ = lean_array_uget_borrowed(v_as_3516_, v_i_3518_);
lean_inc(v_snd_3527_);
lean_inc(v_mvarId_3515_);
lean_inc_ref(v_config_3514_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(v_init_3513_, v_config_3514_, v_mvarId_3515_, v_a_3532_, v_snd_3527_, v___y_3520_, v___y_3521_, v___y_3522_, v___y_3523_);
v___y_3533_ = _res.v0;
v___y_3534_ = _res.v1;
}
if (v___y_3534_ == 0)
{
if (lean_obj_tag(v___y_3533_) == 0)
{
lean_object* v___x_3535_; lean_object* v___x_3537_; 
lean_dec(v_mvarId_3515_);
lean_dec_ref(v_config_3514_);
v___x_3535_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3535_, 0, v___y_3533_);
if (v_isShared_3530_ == 0)
{
lean_ctor_set(v___x_3529_, 0, v___x_3535_);
v___x_3537_ = v___x_3529_;
goto v_reusejp_3536_;
}
else
{
lean_object* v_reuseFailAlloc_3539_; 
v_reuseFailAlloc_3539_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3539_, 0, v___x_3535_);
lean_ctor_set(v_reuseFailAlloc_3539_, 1, v_snd_3527_);
v___x_3537_ = v_reuseFailAlloc_3539_;
goto v_reusejp_3536_;
}
v_reusejp_3536_:
{
uint8_t v_tag_3538_; 
v_tag_3538_ = 0;
struct lean_results_1 _res = {v___x_3537_, v_tag_3538_};
return _res;
}
}
else
{
lean_object* v_a_3540_; lean_object* v___x_3542_; 
lean_dec(v_snd_3527_);
v_a_3540_ = lean_ctor_get(v___y_3533_, 0);
lean_inc(v_a_3540_);
lean_dec_ref_known(v___y_3533_, 1);
if (v_isShared_3530_ == 0)
{
lean_ctor_set(v___x_3529_, 1, v_a_3540_);
lean_ctor_set(v___x_3529_, 0, v___x_3531_);
v___x_3542_ = v___x_3529_;
goto v_reusejp_3541_;
}
else
{
lean_object* v_reuseFailAlloc_3547_; 
v_reuseFailAlloc_3547_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3547_, 0, v___x_3531_);
lean_ctor_set(v_reuseFailAlloc_3547_, 1, v_a_3540_);
v___x_3542_ = v_reuseFailAlloc_3547_;
goto v_reusejp_3541_;
}
v_reusejp_3541_:
{
size_t v___x_3543_; size_t v___x_3544_; 
v___x_3543_ = ((size_t)1ULL);
v___x_3544_ = lean_usize_add(v_i_3518_, v___x_3543_);
v_i_3518_ = v___x_3544_;
v_b_3519_ = v___x_3542_;
goto _start;
}
}
}
else
{
uint8_t v_tag_3548_; 
lean_del_object(v___x_3529_);
lean_dec(v_snd_3527_);
lean_dec(v_mvarId_3515_);
lean_dec_ref(v_config_3514_);
v_tag_3548_ = 1;
struct lean_results_1 _res = {v___y_3533_, v_tag_3548_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4___boxed(lean_object* v_init_3551_, lean_object* v_config_3552_, lean_object* v_mvarId_3553_, lean_object* v_as_3554_, lean_object* v_sz_3555_, lean_object* v_i_3556_, lean_object* v_b_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_){
_start:
{
size_t v_sz_boxed_3563_; size_t v_i_boxed_3564_; lean_object* v_res_3565_; 
v_sz_boxed_3563_ = lean_unbox_usize(v_sz_3555_);
lean_dec(v_sz_3555_);
v_i_boxed_3564_ = lean_unbox_usize(v_i_3556_);
lean_dec(v_i_3556_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4(v_init_3551_, v_config_3552_, v_mvarId_3553_, v_as_3554_, v_sz_boxed_3563_, v_i_boxed_3564_, v_b_3557_, v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_);
v_res_3565_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3565_, 0, _res.v0);
}
lean_dec(v___y_3561_);
lean_dec_ref(v___y_3560_);
lean_dec(v___y_3559_);
lean_dec_ref(v___y_3558_);
lean_dec_ref(v_as_3554_);
lean_dec_ref(v_init_3551_);
return v_res_3565_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2___boxed(lean_object* v_init_3566_, lean_object* v_config_3567_, lean_object* v_mvarId_3568_, lean_object* v_n_3569_, lean_object* v_b_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_){
_start:
{
lean_object* v_res_3576_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(v_init_3566_, v_config_3567_, v_mvarId_3568_, v_n_3569_, v_b_3570_, v___y_3571_, v___y_3572_, v___y_3573_, v___y_3574_);
v_res_3576_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3576_, 0, _res.v0);
}
lean_dec(v___y_3574_);
lean_dec_ref(v___y_3573_);
lean_dec(v___y_3572_);
lean_dec_ref(v___y_3571_);
lean_dec_ref(v_n_3569_);
lean_dec_ref(v_init_3566_);
return v_res_3576_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1(lean_object* v_config_3577_, lean_object* v_mvarId_3578_, lean_object* v_t_3579_, lean_object* v_init_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_){
_start:
{
lean_object* v_root_3586_; lean_object* v_tail_3587_; lean_object* v___y_3588_; uint8_t v___y_3589_; 
v_root_3586_ = lean_ctor_get(v_t_3579_, 0);
v_tail_3587_ = lean_ctor_get(v_t_3579_, 1);
lean_inc(v_mvarId_3578_);
lean_inc_ref(v_config_3577_);
lean_inc_ref(v_init_3580_);
{
struct lean_results_1 _res = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(v_init_3580_, v_config_3577_, v_mvarId_3578_, v_root_3586_, v_init_3580_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_);
v___y_3588_ = _res.v0;
v___y_3589_ = _res.v1;
}
lean_dec_ref(v_init_3580_);
if (v___y_3589_ == 0)
{
if (lean_obj_tag(v___y_3588_) == 0)
{
lean_object* v_a_3590_; uint8_t v_tag_3591_; 
lean_dec(v_mvarId_3578_);
lean_dec_ref(v_config_3577_);
v_a_3590_ = lean_ctor_get(v___y_3588_, 0);
lean_inc(v_a_3590_);
lean_dec_ref_known(v___y_3588_, 1);
v_tag_3591_ = 0;
struct lean_results_1 _res = {v_a_3590_, v_tag_3591_};
return _res;
}
else
{
lean_object* v_a_3592_; lean_object* v___x_3593_; lean_object* v___x_3594_; size_t v_sz_3595_; size_t v___x_3596_; lean_object* v___y_3597_; uint8_t v___y_3598_; 
v_a_3592_ = lean_ctor_get(v___y_3588_, 0);
lean_inc(v_a_3592_);
lean_dec_ref_known(v___y_3588_, 1);
v___x_3593_ = lean_box(0);
v___x_3594_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3594_, 0, v___x_3593_);
lean_ctor_set(v___x_3594_, 1, v_a_3592_);
v_sz_3595_ = lean_array_size(v_tail_3587_);
v___x_3596_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3(v_config_3577_, v_mvarId_3578_, v_tail_3587_, v_sz_3595_, v___x_3596_, v___x_3594_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_);
v___y_3597_ = _res.v0;
v___y_3598_ = _res.v1;
}
if (v___y_3598_ == 0)
{
lean_object* v_fst_3599_; 
v_fst_3599_ = lean_ctor_get(v___y_3597_, 0);
if (!lean_is_scalar(v_fst_3599_))
{
lean_object* v_val_3602_; uint8_t v_tag_3603_; 
lean_inc_ref(v_fst_3599_);
lean_dec(v___y_3597_);
v_val_3602_ = lean_ctor_get(v_fst_3599_, 0);
lean_inc(v_val_3602_);
lean_dec_ref_known(v_fst_3599_, 1);
v_tag_3603_ = 0;
struct lean_results_1 _res = {v_val_3602_, v_tag_3603_};
return _res;
}
else
{
lean_object* v_snd_3600_; uint8_t v_tag_3601_; 
v_snd_3600_ = lean_ctor_get(v___y_3597_, 1);
lean_inc(v_snd_3600_);
lean_dec(v___y_3597_);
v_tag_3601_ = 0;
struct lean_results_1 _res = {v_snd_3600_, v_tag_3601_};
return _res;
}
}
else
{
uint8_t v_tag_3604_; 
v_tag_3604_ = 1;
struct lean_results_1 _res = {v___y_3597_, v_tag_3604_};
return _res;
}
}
}
else
{
uint8_t v_tag_3605_; 
lean_dec(v_mvarId_3578_);
lean_dec_ref(v_config_3577_);
v_tag_3605_ = 1;
struct lean_results_1 _res = {v___y_3588_, v_tag_3605_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1___boxed(lean_object* v_config_3606_, lean_object* v_mvarId_3607_, lean_object* v_t_3608_, lean_object* v_init_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_){
_start:
{
lean_object* v_res_3615_; 
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1(v_config_3606_, v_mvarId_3607_, v_t_3608_, v_init_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_);
v_res_3615_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3615_, 0, _res.v0);
}
lean_dec(v___y_3613_);
lean_dec_ref(v___y_3612_);
lean_dec(v___y_3611_);
lean_dec_ref(v___y_3610_);
lean_dec_ref(v_t_3608_);
return v_res_3615_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_contradictionCore___lam__0(lean_object* v_mvarId_3616_, lean_object* v___x_3617_, lean_object* v_config_3618_, lean_object* v___y_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_){
_start:
{
lean_object* v___y_3624_; uint8_t v___y_3625_; 
lean_inc(v_mvarId_3616_);
{
struct lean_results_1 _res = l_Lean_MVarId_checkNotAssigned(v_mvarId_3616_, v___x_3617_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_);
v___y_3624_ = _res.v0;
v___y_3625_ = _res.v1;
}
if (v___y_3625_ == 0)
{
lean_object* v___y_3626_; uint8_t v___y_3627_; 
lean_dec(v___y_3624_);
lean_inc(v_mvarId_3616_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim(v_mvarId_3616_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_);
v___y_3626_ = _res.v0;
v___y_3627_ = _res.v1;
}
if (v___y_3627_ == 0)
{
uint8_t v___x_3628_; 
v___x_3628_ = lean_unbox(v___y_3626_);
if (v___x_3628_ == 0)
{
lean_object* v_lctx_3629_; lean_object* v_decls_3630_; lean_object* v___x_3631_; lean_object* v___y_3632_; uint8_t v___y_3633_; 
v_lctx_3629_ = lean_ctor_get(v___y_3619_, 2);
v_decls_3630_ = lean_ctor_get(v_lctx_3629_, 1);
v___x_3631_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0));
{
struct lean_results_1 _res = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1(v_config_3618_, v_mvarId_3616_, v_decls_3630_, v___x_3631_, v___y_3619_, v___y_3620_, v___y_3621_, v___y_3622_);
v___y_3632_ = _res.v0;
v___y_3633_ = _res.v1;
}
if (v___y_3633_ == 0)
{
lean_object* v_fst_3634_; 
v_fst_3634_ = lean_ctor_get(v___y_3632_, 0);
lean_inc(v_fst_3634_);
lean_dec(v___y_3632_);
if (!lean_is_scalar(v_fst_3634_))
{
lean_object* v_val_3636_; uint8_t v_tag_3637_; 
lean_dec(v___y_3626_);
v_val_3636_ = lean_ctor_get(v_fst_3634_, 0);
lean_inc(v_val_3636_);
lean_dec_ref_known(v_fst_3634_, 1);
v_tag_3637_ = 0;
struct lean_results_1 _res = {v_val_3636_, v_tag_3637_};
return _res;
}
else
{
uint8_t v_tag_3635_; 
v_tag_3635_ = 0;
struct lean_results_1 _res = {v___y_3626_, v_tag_3635_};
return _res;
}
}
else
{
uint8_t v_tag_3638_; 
lean_dec(v___y_3626_);
v_tag_3638_ = 1;
struct lean_results_1 _res = {v___y_3632_, v_tag_3638_};
return _res;
}
}
else
{
uint8_t v_tag_3639_; 
lean_dec_ref(v_config_3618_);
lean_dec(v_mvarId_3616_);
v_tag_3639_ = 0;
struct lean_results_1 _res = {v___y_3626_, v_tag_3639_};
return _res;
}
}
else
{
lean_dec_ref(v_config_3618_);
lean_dec(v_mvarId_3616_);
struct lean_results_1 _res = {v___y_3626_, v___y_3627_};
return _res;
}
}
else
{
uint8_t v_tag_3640_; 
lean_dec_ref(v_config_3618_);
lean_dec(v_mvarId_3616_);
v_tag_3640_ = 1;
struct lean_results_1 _res = {v___y_3624_, v_tag_3640_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___lam__0___boxed(lean_object* v_mvarId_3641_, lean_object* v___x_3642_, lean_object* v_config_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_){
_start:
{
lean_object* v_res_3649_; 
{
struct lean_results_1 _res = l_Lean_MVarId_contradictionCore___lam__0(v_mvarId_3641_, v___x_3642_, v_config_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_);
v_res_3649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3649_, 0, _res.v0);
}
lean_dec(v___y_3647_);
lean_dec_ref(v___y_3646_);
lean_dec(v___y_3645_);
lean_dec_ref(v___y_3644_);
return v_res_3649_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_contradictionCore(lean_object* v_mvarId_3652_, lean_object* v_config_3653_, lean_object* v_a_3654_, lean_object* v_a_3655_, lean_object* v_a_3656_, lean_object* v_a_3657_){
_start:
{
lean_object* v___x_3659_; lean_object* v___f_3660_; 
v___x_3659_ = ((lean_object*)(l_Lean_MVarId_contradictionCore___closed__0));
lean_inc(v_mvarId_3652_);
v___f_3660_ = lean_alloc_closure((void*)(l_Lean_MVarId_contradictionCore___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3660_, 0, v_mvarId_3652_);
lean_closure_set(v___f_3660_, 1, v___x_3659_);
lean_closure_set(v___f_3660_, 2, v_config_3653_);
return l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_3652_, v___f_3660_, v_a_3654_, v_a_3655_, v_a_3656_, v_a_3657_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___boxed(lean_object* v_mvarId_3663_, lean_object* v_config_3664_, lean_object* v_a_3665_, lean_object* v_a_3666_, lean_object* v_a_3667_, lean_object* v_a_3668_, lean_object* v_a_3669_){
_start:
{
lean_object* v_res_3670_; 
{
struct lean_results_1 _res = l_Lean_MVarId_contradictionCore(v_mvarId_3663_, v_config_3664_, v_a_3665_, v_a_3666_, v_a_3667_, v_a_3668_);
v_res_3670_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3670_, 0, _res.v0);
}
lean_dec(v_a_3668_);
lean_dec_ref(v_a_3667_);
lean_dec(v_a_3666_);
lean_dec_ref(v_a_3665_);
return v_res_3670_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_3671_, lean_object* v_constName_3672_, lean_object* v___y_3673_, lean_object* v___y_3674_, lean_object* v___y_3675_, lean_object* v___y_3676_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(v_constName_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_3680_, lean_object* v_constName_3681_, lean_object* v___y_3682_, lean_object* v___y_3683_, lean_object* v___y_3684_, lean_object* v___y_3685_, lean_object* v___y_3686_){
_start:
{
lean_object* v_res_3687_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1(v_00_u03b1_3680_, v_constName_3681_, v___y_3682_, v___y_3683_, v___y_3684_, v___y_3685_);
v_res_3687_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3687_, 0, _res.v0);
}
lean_dec(v___y_3685_);
lean_dec_ref(v___y_3684_);
lean_dec(v___y_3683_);
lean_dec_ref(v___y_3682_);
return v_res_3687_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_3688_, lean_object* v_ref_3689_, lean_object* v_constName_3690_, lean_object* v___y_3691_, lean_object* v___y_3692_, lean_object* v___y_3693_, lean_object* v___y_3694_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_3689_, v_constName_3690_, v___y_3691_, v___y_3692_, v___y_3693_, v___y_3694_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_3698_, lean_object* v_ref_3699_, lean_object* v_constName_3700_, lean_object* v___y_3701_, lean_object* v___y_3702_, lean_object* v___y_3703_, lean_object* v___y_3704_, lean_object* v___y_3705_){
_start:
{
lean_object* v_res_3706_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_3698_, v_ref_3699_, v_constName_3700_, v___y_3701_, v___y_3702_, v___y_3703_, v___y_3704_);
v_res_3706_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3706_, 0, _res.v0);
}
lean_dec(v___y_3704_);
lean_dec_ref(v___y_3703_);
lean_dec(v___y_3702_);
lean_dec_ref(v___y_3701_);
lean_dec(v_ref_3699_);
return v_res_3706_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6(lean_object* v_00_u03b1_3707_, lean_object* v_ref_3708_, lean_object* v_msg_3709_, lean_object* v_declHint_3710_, lean_object* v___y_3711_, lean_object* v___y_3712_, lean_object* v___y_3713_, lean_object* v___y_3714_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_3708_, v_msg_3709_, v_declHint_3710_, v___y_3711_, v___y_3712_, v___y_3713_, v___y_3714_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b1_3718_, lean_object* v_ref_3719_, lean_object* v_msg_3720_, lean_object* v_declHint_3721_, lean_object* v___y_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_){
_start:
{
lean_object* v_res_3727_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6(v_00_u03b1_3718_, v_ref_3719_, v_msg_3720_, v_declHint_3721_, v___y_3722_, v___y_3723_, v___y_3724_, v___y_3725_);
v_res_3727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3727_, 0, _res.v0);
}
lean_dec(v___y_3725_);
lean_dec_ref(v___y_3724_);
lean_dec(v___y_3723_);
lean_dec_ref(v___y_3722_);
lean_dec(v_ref_3719_);
return v_res_3727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12(lean_object* v_msg_3728_, lean_object* v_declHint_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_, lean_object* v___y_3733_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(v_msg_3728_, v_declHint_3729_, v___y_3733_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___boxed(lean_object* v_msg_3737_, lean_object* v_declHint_3738_, lean_object* v___y_3739_, lean_object* v___y_3740_, lean_object* v___y_3741_, lean_object* v___y_3742_, lean_object* v___y_3743_){
_start:
{
lean_object* v_res_3744_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12(v_msg_3737_, v_declHint_3738_, v___y_3739_, v___y_3740_, v___y_3741_, v___y_3742_);
v_res_3744_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3744_, 0, _res.v0);
}
lean_dec(v___y_3742_);
lean_dec_ref(v___y_3741_);
lean_dec(v___y_3740_);
lean_dec_ref(v___y_3739_);
return v_res_3744_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11(lean_object* v_00_u03b1_3745_, lean_object* v_ref_3746_, lean_object* v_msg_3747_, lean_object* v___y_3748_, lean_object* v___y_3749_, lean_object* v___y_3750_, lean_object* v___y_3751_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(v_ref_3746_, v_msg_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___boxed(lean_object* v_00_u03b1_3755_, lean_object* v_ref_3756_, lean_object* v_msg_3757_, lean_object* v___y_3758_, lean_object* v___y_3759_, lean_object* v___y_3760_, lean_object* v___y_3761_, lean_object* v___y_3762_){
_start:
{
lean_object* v_res_3763_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11(v_00_u03b1_3755_, v_ref_3756_, v_msg_3757_, v___y_3758_, v___y_3759_, v___y_3760_, v___y_3761_);
v_res_3763_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3763_, 0, _res.v0);
}
lean_dec(v___y_3761_);
lean_dec_ref(v___y_3760_);
lean_dec(v___y_3759_);
lean_dec_ref(v___y_3758_);
lean_dec(v_ref_3756_);
return v_res_3763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14(lean_object* v_00_u03b1_3764_, lean_object* v_msg_3765_, lean_object* v___y_3766_, lean_object* v___y_3767_, lean_object* v___y_3768_, lean_object* v___y_3769_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(v_msg_3765_, v___y_3766_, v___y_3767_, v___y_3768_, v___y_3769_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___boxed(lean_object* v_00_u03b1_3773_, lean_object* v_msg_3774_, lean_object* v___y_3775_, lean_object* v___y_3776_, lean_object* v___y_3777_, lean_object* v___y_3778_, lean_object* v___y_3779_){
_start:
{
lean_object* v_res_3780_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14(v_00_u03b1_3773_, v_msg_3774_, v___y_3775_, v___y_3776_, v___y_3777_, v___y_3778_);
v_res_3780_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3780_, 0, _res.v0);
}
lean_dec(v___y_3778_);
lean_dec_ref(v___y_3777_);
lean_dec(v___y_3776_);
lean_dec_ref(v___y_3775_);
return v_res_3780_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_contradiction(lean_object* v_mvarId_3781_, lean_object* v_config_3782_, lean_object* v_a_3783_, lean_object* v_a_3784_, lean_object* v_a_3785_, lean_object* v_a_3786_){
_start:
{
lean_object* v___y_3788_; uint8_t v___y_3789_; 
lean_inc(v_mvarId_3781_);
{
struct lean_results_1 _res = l_Lean_MVarId_contradictionCore(v_mvarId_3781_, v_config_3782_, v_a_3783_, v_a_3784_, v_a_3785_, v_a_3786_);
v___y_3788_ = _res.v0;
v___y_3789_ = _res.v1;
}
if (v___y_3789_ == 0)
{
uint8_t v___x_3790_; 
v___x_3790_ = lean_unbox(v___y_3788_);
lean_dec(v___y_3788_);
if (v___x_3790_ == 0)
{
lean_object* v___x_3791_; lean_object* v___x_3792_; lean_object* v___x_3793_; 
v___x_3791_ = ((lean_object*)(l_Lean_MVarId_contradictionCore___closed__0));
v___x_3792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3792_, 0, v_mvarId_3781_);
v___x_3793_ = lean_box(0);
return l_Lean_Meta_throwTacticEx___redArg(v___x_3791_, v___x_3792_, v___x_3793_, v_a_3783_, v_a_3784_, v_a_3785_, v_a_3786_);
}
else
{
lean_object* v___x_3796_; uint8_t v_tag_3797_; 
lean_dec(v_mvarId_3781_);
v___x_3796_ = lean_box(0);
v_tag_3797_ = 0;
struct lean_results_1 _res = {v___x_3796_, v_tag_3797_};
return _res;
}
}
else
{
uint8_t v_tag_3798_; 
lean_dec(v_mvarId_3781_);
v_tag_3798_ = 1;
struct lean_results_1 _res = {v___y_3788_, v_tag_3798_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradiction___boxed(lean_object* v_mvarId_3799_, lean_object* v_config_3800_, lean_object* v_a_3801_, lean_object* v_a_3802_, lean_object* v_a_3803_, lean_object* v_a_3804_, lean_object* v_a_3805_){
_start:
{
lean_object* v_res_3806_; 
{
struct lean_results_1 _res = l_Lean_MVarId_contradiction(v_mvarId_3799_, v_config_3800_, v_a_3801_, v_a_3802_, v_a_3803_, v_a_3804_);
v_res_3806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3806_, 0, _res.v0);
}
lean_dec(v_a_3804_);
lean_dec_ref(v_a_3803_);
lean_dec(v_a_3802_);
lean_dec_ref(v_a_3801_);
return v_res_3806_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_3869_; uint8_t v___x_3870_; lean_object* v___x_3871_; 
v___x_3869_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_3870_ = 0;
v___x_3871_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_));
return l_Lean_registerTraceClass(v___x_3869_, v___x_3870_, v___x_3871_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2____boxed(lean_object* v_a_3874_){
_start:
{
lean_object* v_res_3875_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_();
v_res_3875_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3875_, 0, _res.v0);
}
return v_res_3875_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_HasNotBit(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_LitValues(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_HasNotBit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Assumption(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Cases(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
lean_object* initialize_Lean_Meta_HasNotBit(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Simp_Rewrite(uint8_t builtin);
lean_object* initialize_Lean_Meta_LitValues(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Assumption(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Cases(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_HasNotBit(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Simp_Rewrite(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_LitValues(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Contradiction(builtin);
}
#ifdef __cplusplus
}
#endif
