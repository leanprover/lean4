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
lean_object* l_Lean_Meta_matchHEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkHEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_matchEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqRefl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_List_lengthTR___redArg(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_saveState___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Exception_isInterrupt(lean_object*);
uint8_t l_Lean_Exception_isRuntime(lean_object*);
lean_object* l_Lean_Meta_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
lean_object* l_Lean_MVarId_exfalso(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_MVarId_cases(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_FVarSubst_apply(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_MessageData_ofFormat(lean_object*);
lean_object* l_Lean_Exception_toMessageData(lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_toExpr(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Meta_forallMetaTelescope(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_has_loose_bvar(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isEq(lean_object*);
uint8_t l_Lean_Expr_isHEq(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Meta_hasAssignableMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkFalseElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkAbsurd(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasFVar(lean_object*);
lean_object* l_Lean_Meta_mkDecide(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Context_config(lean_object*);
uint8_t l_Lean_Meta_instBEqTransparencyMode_beq(uint8_t, uint8_t);
lean_object* l_Lean_Meta_ConfigWithKey_setTransparency(uint8_t, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_matchConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_refutableHasNotBit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_matchNe_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_matchNot_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_findLocalDeclWithType_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
lean_object* l_Lean_Meta_floatLitValuesEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
lean_object* l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isAppOfArity(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_Lean_MVarId_checkNotAssigned(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_find_expr(lean_object*, lean_object*);
lean_object* l_Lean_registerTraceClass(lean_object*, uint8_t, lean_object*);
lean_object* l_Lean_Meta_saveState___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_throwTacticEx___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__1_value;
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0_value;
static const lean_array_object l_Lean_Meta_ElimEmptyInductive_elim___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__0 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed__const__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*0 + sizeof(size_t)*1, .m_other = 0, .m_tag = 0}, .m_objs = {(lean_object*)(size_t)(0ULL)}};
LEAN_EXPORT const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed__const__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed__const__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_ElimEmptyInductive_elim___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "elimEmptyInductive out-of-fuel"};
static const lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__8 = (const lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__8_value;
static lean_once_cell_t l_Lean_Meta_ElimEmptyInductive_elim___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_ElimEmptyInductive_elim___closed__9;
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "Lean.Meta.Tactic.Contradiction"};
static const lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__0 = (const lean_object*)&l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__0_value;
static const lean_string_object l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Meta.mkGenDiseqFalseProof\?"};
static const lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__1 = (const lean_object*)&l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__1_value;
static const lean_string_object l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "assertion violation: isGenDiseq type\n  "};
static const lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__2 = (const lean_object*)&l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__2_value;
static lean_once_cell_t l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3;
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_processGenDiseq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_processGenDiseq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___closed__0 = (const lean_object*)&l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3;
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_MVarId_contradictionCore___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_ElimEmptyInductive_elim___closed__3_value),LEAN_SCALAR_PTR_LITERAL(177, 42, 230, 185, 74, 16, 247, 90)}};
static const lean_object* l_Lean_MVarId_contradictionCore___closed__0 = (const lean_object*)&l_Lean_MVarId_contradictionCore___closed__0_value;
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_contradiction(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_();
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
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(lean_object* v_mvarId_166_, lean_object* v_val_167_, lean_object* v___y_168_){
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
lean_object* v___x_199_; lean_object* v___x_200_; 
v___x_199_ = lean_st_ref_put(v___y_168_, v___x_198_);
v___x_200_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_200_, 0, v___x_193_);
return v___x_200_;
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
v_res_209_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_205_, v_val_206_, v___y_207_);
lean_dec(v___y_207_);
return v_res_209_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim(lean_object* v_mvarId_211_, lean_object* v_a_212_, lean_object* v_a_213_, lean_object* v_a_214_, lean_object* v_a_215_){
_start:
{
lean_object* v___f_217_; lean_object* v___x_218_; 
v___f_217_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___closed__0));
lean_inc(v_mvarId_211_);
v___x_218_ = l_Lean_MVarId_getType(v_mvarId_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_);
if (lean_ptr_tag(v___x_218_) == 0)
{
lean_object* v_a_219_; lean_object* v___x_221_; uint8_t v_isShared_222_; uint8_t v_isSharedCheck_262_; 
v_a_219_ = lean_ctor_get(v___x_218_, 0);
v_isSharedCheck_262_ = !lean_is_exclusive(v___x_218_);
if (v_isSharedCheck_262_ == 0)
{
v___x_221_ = v___x_218_;
v_isShared_222_ = v_isSharedCheck_262_;
goto v_resetjp_220_;
}
else
{
lean_inc(v_a_219_);
lean_dec(v___x_218_);
v___x_221_ = lean_box(0);
v_isShared_222_ = v_isSharedCheck_262_;
goto v_resetjp_220_;
}
v_resetjp_220_:
{
lean_object* v___x_223_; 
v___x_223_ = lean_find_expr(v___f_217_, v_a_219_);
lean_dec(v_a_219_);
if (lean_obj_tag(v___x_223_) == 1)
{
lean_object* v_val_224_; lean_object* v___x_225_; lean_object* v___x_226_; 
lean_del_object(v___x_221_);
v_val_224_ = lean_ctor_get(v___x_223_, 0);
lean_inc(v_val_224_);
lean_dec_ref_known(v___x_223_, 1);
v___x_225_ = l_Lean_Expr_appArg_x21(v_val_224_);
lean_dec(v_val_224_);
lean_inc(v_mvarId_211_);
v___x_226_ = l_Lean_MVarId_getType(v_mvarId_211_, v_a_212_, v_a_213_, v_a_214_, v_a_215_);
if (lean_ptr_tag(v___x_226_) == 0)
{
lean_object* v_a_227_; lean_object* v___x_228_; 
v_a_227_ = lean_ctor_get(v___x_226_, 0);
lean_inc(v_a_227_);
lean_dec_ref_known(v___x_226_, 1);
v___x_228_ = l_Lean_Meta_mkFalseElim(v_a_227_, v___x_225_, v_a_212_, v_a_213_, v_a_214_, v_a_215_);
if (lean_ptr_tag(v___x_228_) == 0)
{
lean_object* v_a_229_; lean_object* v___x_230_; lean_object* v___x_232_; uint8_t v_isShared_233_; uint8_t v_isSharedCheck_239_; 
v_a_229_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_a_229_);
lean_dec_ref_known(v___x_228_, 1);
v___x_230_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_211_, v_a_229_, v_a_213_);
v_isSharedCheck_239_ = !lean_is_exclusive(v___x_230_);
if (v_isSharedCheck_239_ == 0)
{
lean_object* v_unused_240_; 
v_unused_240_ = lean_ctor_get(v___x_230_, 0);
lean_dec(v_unused_240_);
v___x_232_ = v___x_230_;
v_isShared_233_ = v_isSharedCheck_239_;
goto v_resetjp_231_;
}
else
{
lean_dec(v___x_230_);
v___x_232_ = lean_box(0);
v_isShared_233_ = v_isSharedCheck_239_;
goto v_resetjp_231_;
}
v_resetjp_231_:
{
uint8_t v___x_234_; lean_object* v___x_235_; lean_object* v___x_237_; 
v___x_234_ = 1;
v___x_235_ = lean_box(v___x_234_);
if (v_isShared_233_ == 0)
{
lean_ctor_set(v___x_232_, 0, v___x_235_);
v___x_237_ = v___x_232_;
goto v_reusejp_236_;
}
else
{
lean_object* v_reuseFailAlloc_238_; 
v_reuseFailAlloc_238_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_238_, 0, v___x_235_);
v___x_237_ = v_reuseFailAlloc_238_;
goto v_reusejp_236_;
}
v_reusejp_236_:
{
return v___x_237_;
}
}
}
else
{
lean_object* v_a_241_; lean_object* v___x_243_; uint8_t v_isShared_244_; uint8_t v_isSharedCheck_248_; 
lean_dec(v_mvarId_211_);
v_a_241_ = lean_ctor_get(v___x_228_, 0);
v_isSharedCheck_248_ = !lean_is_exclusive(v___x_228_);
if (v_isSharedCheck_248_ == 0)
{
v___x_243_ = v___x_228_;
v_isShared_244_ = v_isSharedCheck_248_;
goto v_resetjp_242_;
}
else
{
lean_inc(v_a_241_);
lean_dec(v___x_228_);
v___x_243_ = lean_box(0);
v_isShared_244_ = v_isSharedCheck_248_;
goto v_resetjp_242_;
}
v_resetjp_242_:
{
lean_object* v___x_246_; 
if (v_isShared_244_ == 0)
{
v___x_246_ = v___x_243_;
goto v_reusejp_245_;
}
else
{
lean_object* v_reuseFailAlloc_247_; 
v_reuseFailAlloc_247_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_247_, 0, v_a_241_);
v___x_246_ = v_reuseFailAlloc_247_;
goto v_reusejp_245_;
}
v_reusejp_245_:
{
return v___x_246_;
}
}
}
}
else
{
lean_object* v_a_249_; lean_object* v___x_251_; uint8_t v_isShared_252_; uint8_t v_isSharedCheck_256_; 
lean_dec_ref(v___x_225_);
lean_dec(v_mvarId_211_);
v_a_249_ = lean_ctor_get(v___x_226_, 0);
v_isSharedCheck_256_ = !lean_is_exclusive(v___x_226_);
if (v_isSharedCheck_256_ == 0)
{
v___x_251_ = v___x_226_;
v_isShared_252_ = v_isSharedCheck_256_;
goto v_resetjp_250_;
}
else
{
lean_inc(v_a_249_);
lean_dec(v___x_226_);
v___x_251_ = lean_box(0);
v_isShared_252_ = v_isSharedCheck_256_;
goto v_resetjp_250_;
}
v_resetjp_250_:
{
lean_object* v___x_254_; 
if (v_isShared_252_ == 0)
{
v___x_254_ = v___x_251_;
goto v_reusejp_253_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v_a_249_);
v___x_254_ = v_reuseFailAlloc_255_;
goto v_reusejp_253_;
}
v_reusejp_253_:
{
return v___x_254_;
}
}
}
}
else
{
uint8_t v___x_257_; lean_object* v___x_258_; lean_object* v___x_260_; 
lean_dec(v___x_223_);
lean_dec(v_mvarId_211_);
v___x_257_ = 0;
v___x_258_ = lean_box(v___x_257_);
if (v_isShared_222_ == 0)
{
lean_ctor_set(v___x_221_, 0, v___x_258_);
v___x_260_ = v___x_221_;
goto v_reusejp_259_;
}
else
{
lean_object* v_reuseFailAlloc_261_; 
v_reuseFailAlloc_261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_261_, 0, v___x_258_);
v___x_260_ = v_reuseFailAlloc_261_;
goto v_reusejp_259_;
}
v_reusejp_259_:
{
return v___x_260_;
}
}
}
}
else
{
lean_object* v_a_263_; lean_object* v___x_265_; uint8_t v_isShared_266_; uint8_t v_isSharedCheck_270_; 
lean_dec(v_mvarId_211_);
v_a_263_ = lean_ctor_get(v___x_218_, 0);
v_isSharedCheck_270_ = !lean_is_exclusive(v___x_218_);
if (v_isSharedCheck_270_ == 0)
{
v___x_265_ = v___x_218_;
v_isShared_266_ = v_isSharedCheck_270_;
goto v_resetjp_264_;
}
else
{
lean_inc(v_a_263_);
lean_dec(v___x_218_);
v___x_265_ = lean_box(0);
v_isShared_266_ = v_isSharedCheck_270_;
goto v_resetjp_264_;
}
v_resetjp_264_:
{
lean_object* v___x_268_; 
if (v_isShared_266_ == 0)
{
v___x_268_ = v___x_265_;
goto v_reusejp_267_;
}
else
{
lean_object* v_reuseFailAlloc_269_; 
v_reuseFailAlloc_269_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_269_, 0, v_a_263_);
v___x_268_ = v_reuseFailAlloc_269_;
goto v_reusejp_267_;
}
v_reusejp_267_:
{
return v___x_268_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim___boxed(lean_object* v_mvarId_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_){
_start:
{
lean_object* v_res_277_; 
v_res_277_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim(v_mvarId_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_);
lean_dec(v_a_275_);
lean_dec_ref(v_a_274_);
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
return v_res_277_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0(lean_object* v_mvarId_278_, lean_object* v_val_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
lean_object* v___x_285_; 
v___x_285_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_278_, v_val_279_, v___y_281_);
return v___x_285_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___boxed(lean_object* v_mvarId_286_, lean_object* v_val_287_, lean_object* v___y_288_, lean_object* v___y_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_){
_start:
{
lean_object* v_res_293_; 
v_res_293_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0(v_mvarId_286_, v_val_287_, v___y_288_, v___y_289_, v___y_290_, v___y_291_);
lean_dec(v___y_291_);
lean_dec_ref(v___y_290_);
lean_dec(v___y_289_);
lean_dec_ref(v___y_288_);
return v_res_293_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0(lean_object* v_00_u03b2_294_, lean_object* v_x_295_, lean_object* v_x_296_, lean_object* v_x_297_){
_start:
{
lean_object* v___x_298_; 
v___x_298_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0___redArg(v_x_295_, v_x_296_, v_x_297_);
return v___x_298_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_299_, lean_object* v_x_300_, size_t v_x_301_, size_t v_x_302_, lean_object* v_x_303_, lean_object* v_x_304_){
_start:
{
lean_object* v___x_305_; 
v___x_305_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___redArg(v_x_300_, v_x_301_, v_x_302_, v_x_303_, v_x_304_);
return v___x_305_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b2_306_, lean_object* v_x_307_, lean_object* v_x_308_, lean_object* v_x_309_, lean_object* v_x_310_, lean_object* v_x_311_){
_start:
{
size_t v_x_1300__boxed_312_; size_t v_x_1301__boxed_313_; lean_object* v_res_314_; 
v_x_1300__boxed_312_ = lean_unbox_usize(v_x_308_);
lean_dec(v_x_308_);
v_x_1301__boxed_313_ = lean_unbox_usize(v_x_309_);
lean_dec(v_x_309_);
v_res_314_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1(v_00_u03b2_306_, v_x_307_, v_x_1300__boxed_312_, v_x_1301__boxed_313_, v_x_310_, v_x_311_);
return v_res_314_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b2_315_, lean_object* v_n_316_, lean_object* v_k_317_, lean_object* v_v_318_){
_start:
{
lean_object* v___x_319_; 
v___x_319_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2___redArg(v_n_316_, v_k_317_, v_v_318_);
return v___x_319_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b2_320_, size_t v_depth_321_, lean_object* v_keys_322_, lean_object* v_vals_323_, lean_object* v_heq_324_, lean_object* v_i_325_, lean_object* v_entries_326_){
_start:
{
lean_object* v___x_327_; 
v___x_327_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___redArg(v_depth_321_, v_keys_322_, v_vals_323_, v_i_325_, v_entries_326_);
return v___x_327_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b2_328_, lean_object* v_depth_329_, lean_object* v_keys_330_, lean_object* v_vals_331_, lean_object* v_heq_332_, lean_object* v_i_333_, lean_object* v_entries_334_){
_start:
{
size_t v_depth_boxed_335_; lean_object* v_res_336_; 
v_depth_boxed_335_ = lean_unbox_usize(v_depth_329_);
lean_dec(v_depth_329_);
v_res_336_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__3(v_00_u03b2_328_, v_depth_boxed_335_, v_keys_330_, v_vals_331_, v_heq_332_, v_i_333_, v_entries_334_);
lean_dec_ref(v_vals_331_);
lean_dec_ref(v_keys_330_);
return v_res_336_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_337_, lean_object* v_x_338_, lean_object* v_x_339_, lean_object* v_x_340_, lean_object* v_x_341_){
_start:
{
lean_object* v___x_342_; 
v___x_342_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0_spec__0_spec__1_spec__2_spec__3___redArg(v_x_338_, v_x_339_, v_x_340_, v_x_341_);
return v___x_342_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(lean_object* v_fvarId_343_, lean_object* v_a_344_, lean_object* v_a_345_, lean_object* v_a_346_, lean_object* v_a_347_){
_start:
{
lean_object* v___x_353_; 
v___x_353_ = l_Lean_FVarId_getType___redArg(v_fvarId_343_, v_a_344_, v_a_346_, v_a_347_);
if (lean_ptr_tag(v___x_353_) == 0)
{
lean_object* v_a_354_; lean_object* v___x_355_; 
v_a_354_ = lean_ctor_get(v___x_353_, 0);
lean_inc(v_a_354_);
lean_dec_ref_known(v___x_353_, 1);
v___x_355_ = l_Lean_Meta_whnfD(v_a_354_, v_a_344_, v_a_345_, v_a_346_, v_a_347_);
if (lean_ptr_tag(v___x_355_) == 0)
{
lean_object* v_a_356_; lean_object* v___x_358_; uint8_t v_isShared_359_; uint8_t v_isSharedCheck_382_; 
v_a_356_ = lean_ctor_get(v___x_355_, 0);
v_isSharedCheck_382_ = !lean_is_exclusive(v___x_355_);
if (v_isSharedCheck_382_ == 0)
{
v___x_358_ = v___x_355_;
v_isShared_359_ = v_isSharedCheck_382_;
goto v_resetjp_357_;
}
else
{
lean_inc(v_a_356_);
lean_dec(v___x_355_);
v___x_358_ = lean_box(0);
v_isShared_359_ = v_isSharedCheck_382_;
goto v_resetjp_357_;
}
v_resetjp_357_:
{
lean_object* v___x_360_; 
v___x_360_ = l_Lean_Expr_getAppFn(v_a_356_);
lean_dec(v_a_356_);
if (lean_ptr_tag(v___x_360_) == 4)
{
lean_object* v_declName_361_; lean_object* v___x_362_; lean_object* v_env_363_; uint8_t v___x_364_; lean_object* v___x_365_; 
v_declName_361_ = lean_ctor_get(v___x_360_, 0);
lean_inc(v_declName_361_);
lean_dec_ref_known(v___x_360_, 2);
v___x_362_ = lean_st_ref_get(v_a_347_);
v_env_363_ = lean_ctor_get(v___x_362_, 0);
lean_inc_ref(v_env_363_);
lean_dec(v___x_362_);
v___x_364_ = 0;
v___x_365_ = l_Lean_Environment_find_x3f(v_env_363_, v_declName_361_, v___x_364_);
lean_dec(v_declName_361_);
lean_dec_ref(v_env_363_);
if (!lean_is_scalar(v___x_365_))
{
lean_object* v_val_366_; 
v_val_366_ = lean_ctor_get(v___x_365_, 0);
lean_inc(v_val_366_);
lean_dec_ref_known(v___x_365_, 1);
if (lean_obj_tag(v_val_366_) == 5)
{
lean_object* v_val_367_; lean_object* v_numIndices_368_; lean_object* v_ctors_369_; lean_object* v___x_370_; lean_object* v___x_371_; uint8_t v___x_372_; 
v_val_367_ = lean_ctor_get(v_val_366_, 0);
lean_inc_ref(v_val_367_);
lean_dec_ref_known(v_val_366_, 1);
v_numIndices_368_ = lean_ctor_get(v_val_367_, 2);
lean_inc(v_numIndices_368_);
v_ctors_369_ = lean_ctor_get(v_val_367_, 4);
lean_inc(v_ctors_369_);
lean_dec_ref(v_val_367_);
v___x_370_ = l_List_lengthTR___redArg(v_ctors_369_);
lean_dec(v_ctors_369_);
v___x_371_ = lean_unsigned_to_nat(0u);
v___x_372_ = lean_nat_dec_eq(v___x_370_, v___x_371_);
lean_dec(v___x_370_);
if (v___x_372_ == 0)
{
uint8_t v___x_373_; lean_object* v___x_374_; lean_object* v___x_376_; 
v___x_373_ = lean_nat_dec_lt(v___x_371_, v_numIndices_368_);
lean_dec(v_numIndices_368_);
v___x_374_ = lean_box(v___x_373_);
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 0, v___x_374_);
v___x_376_ = v___x_358_;
goto v_reusejp_375_;
}
else
{
lean_object* v_reuseFailAlloc_377_; 
v_reuseFailAlloc_377_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_377_, 0, v___x_374_);
v___x_376_ = v_reuseFailAlloc_377_;
goto v_reusejp_375_;
}
v_reusejp_375_:
{
return v___x_376_;
}
}
else
{
lean_object* v___x_378_; lean_object* v___x_380_; 
lean_dec(v_numIndices_368_);
v___x_378_ = lean_box(v___x_372_);
if (v_isShared_359_ == 0)
{
lean_ctor_set(v___x_358_, 0, v___x_378_);
v___x_380_ = v___x_358_;
goto v_reusejp_379_;
}
else
{
lean_object* v_reuseFailAlloc_381_; 
v_reuseFailAlloc_381_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_381_, 0, v___x_378_);
v___x_380_ = v_reuseFailAlloc_381_;
goto v_reusejp_379_;
}
v_reusejp_379_:
{
return v___x_380_;
}
}
}
else
{
lean_dec(v_val_366_);
lean_del_object(v___x_358_);
goto v___jp_349_;
}
}
else
{
lean_del_object(v___x_358_);
goto v___jp_349_;
}
}
else
{
lean_dec_ref(v___x_360_);
lean_del_object(v___x_358_);
goto v___jp_349_;
}
}
}
else
{
lean_object* v_a_383_; lean_object* v___x_385_; uint8_t v_isShared_386_; uint8_t v_isSharedCheck_390_; 
v_a_383_ = lean_ctor_get(v___x_355_, 0);
v_isSharedCheck_390_ = !lean_is_exclusive(v___x_355_);
if (v_isSharedCheck_390_ == 0)
{
v___x_385_ = v___x_355_;
v_isShared_386_ = v_isSharedCheck_390_;
goto v_resetjp_384_;
}
else
{
lean_inc(v_a_383_);
lean_dec(v___x_355_);
v___x_385_ = lean_box(0);
v_isShared_386_ = v_isSharedCheck_390_;
goto v_resetjp_384_;
}
v_resetjp_384_:
{
lean_object* v___x_388_; 
if (v_isShared_386_ == 0)
{
v___x_388_ = v___x_385_;
goto v_reusejp_387_;
}
else
{
lean_object* v_reuseFailAlloc_389_; 
v_reuseFailAlloc_389_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_389_, 0, v_a_383_);
v___x_388_ = v_reuseFailAlloc_389_;
goto v_reusejp_387_;
}
v_reusejp_387_:
{
return v___x_388_;
}
}
}
}
else
{
lean_object* v_a_391_; lean_object* v___x_393_; uint8_t v_isShared_394_; uint8_t v_isSharedCheck_398_; 
v_a_391_ = lean_ctor_get(v___x_353_, 0);
v_isSharedCheck_398_ = !lean_is_exclusive(v___x_353_);
if (v_isSharedCheck_398_ == 0)
{
v___x_393_ = v___x_353_;
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
else
{
lean_inc(v_a_391_);
lean_dec(v___x_353_);
v___x_393_ = lean_box(0);
v_isShared_394_ = v_isSharedCheck_398_;
goto v_resetjp_392_;
}
v_resetjp_392_:
{
lean_object* v___x_396_; 
if (v_isShared_394_ == 0)
{
v___x_396_ = v___x_393_;
goto v_reusejp_395_;
}
else
{
lean_object* v_reuseFailAlloc_397_; 
v_reuseFailAlloc_397_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_397_, 0, v_a_391_);
v___x_396_ = v_reuseFailAlloc_397_;
goto v_reusejp_395_;
}
v_reusejp_395_:
{
return v___x_396_;
}
}
}
v___jp_349_:
{
uint8_t v___x_350_; lean_object* v___x_351_; lean_object* v___x_352_; 
v___x_350_ = 0;
v___x_351_ = lean_box(v___x_350_);
v___x_352_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_352_, 0, v___x_351_);
return v___x_352_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate___boxed(lean_object* v_fvarId_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v_res_405_; 
v_res_405_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(v_fvarId_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_);
lean_dec(v_a_403_);
lean_dec_ref(v_a_402_);
lean_dec(v_a_401_);
lean_dec_ref(v_a_400_);
return v_res_405_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0(lean_object* v_s_406_, lean_object* v___y_407_, lean_object* v___y_408_, lean_object* v___y_409_, lean_object* v___y_410_, lean_object* v___y_411_){
_start:
{
lean_object* v___x_413_; 
v___x_413_ = l_Lean_Meta_SavedState_restore___redArg(v_s_406_, v___y_409_, v___y_411_);
return v___x_413_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0___boxed(lean_object* v_s_414_, lean_object* v___y_415_, lean_object* v___y_416_, lean_object* v___y_417_, lean_object* v___y_418_, lean_object* v___y_419_, lean_object* v___y_420_){
_start:
{
lean_object* v_res_421_; 
v_res_421_ = l_Lean_Meta_ElimEmptyInductive_instMonadBacktrackSavedStateM___lam__0(v_s_414_, v___y_415_, v___y_416_, v___y_417_, v___y_418_, v___y_419_);
lean_dec(v___y_419_);
lean_dec_ref(v___y_418_);
lean_dec(v___y_417_);
lean_dec_ref(v___y_416_);
lean_dec(v___y_415_);
return v_res_421_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0(lean_object* v_x_430_, lean_object* v___y_431_, lean_object* v___y_432_, lean_object* v___y_433_, lean_object* v___y_434_, lean_object* v___y_435_){
_start:
{
lean_object* v___x_437_; 
lean_inc(v___y_431_);
v___x_437_ = lean_apply_6(v_x_430_, v___y_431_, v___y_432_, v___y_433_, v___y_434_, v___y_435_, lean_box(0));
return v___x_437_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0___boxed(lean_object* v_x_438_, lean_object* v___y_439_, lean_object* v___y_440_, lean_object* v___y_441_, lean_object* v___y_442_, lean_object* v___y_443_, lean_object* v___y_444_){
_start:
{
lean_object* v_res_445_; 
v_res_445_ = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0(v_x_438_, v___y_439_, v___y_440_, v___y_441_, v___y_442_, v___y_443_);
lean_dec(v___y_439_);
return v_res_445_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(lean_object* v_mvarId_446_, lean_object* v_x_447_, lean_object* v___y_448_, lean_object* v___y_449_, lean_object* v___y_450_, lean_object* v___y_451_, lean_object* v___y_452_){
_start:
{
lean_object* v___f_454_; lean_object* v___x_455_; 
lean_inc(v___y_448_);
v___f_454_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___lam__0___boxed), 7, 2);
lean_closure_set(v___f_454_, 0, v_x_447_);
lean_closure_set(v___f_454_, 1, v___y_448_);
v___x_455_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_446_, v___f_454_, v___y_449_, v___y_450_, v___y_451_, v___y_452_);
if (lean_ptr_tag(v___x_455_) == 0)
{
return v___x_455_;
}
else
{
lean_object* v_a_456_; lean_object* v___x_458_; uint8_t v_isShared_459_; uint8_t v_isSharedCheck_463_; 
v_a_456_ = lean_ctor_get(v___x_455_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v___x_455_);
if (v_isSharedCheck_463_ == 0)
{
v___x_458_ = v___x_455_;
v_isShared_459_ = v_isSharedCheck_463_;
goto v_resetjp_457_;
}
else
{
lean_inc(v_a_456_);
lean_dec(v___x_455_);
v___x_458_ = lean_box(0);
v_isShared_459_ = v_isSharedCheck_463_;
goto v_resetjp_457_;
}
v_resetjp_457_:
{
lean_object* v___x_461_; 
if (v_isShared_459_ == 0)
{
v___x_461_ = v___x_458_;
goto v_reusejp_460_;
}
else
{
lean_object* v_reuseFailAlloc_462_; 
v_reuseFailAlloc_462_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_462_, 0, v_a_456_);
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
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg___boxed(lean_object* v_mvarId_464_, lean_object* v_x_465_, lean_object* v___y_466_, lean_object* v___y_467_, lean_object* v___y_468_, lean_object* v___y_469_, lean_object* v___y_470_, lean_object* v___y_471_){
_start:
{
lean_object* v_res_472_; 
v_res_472_ = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(v_mvarId_464_, v_x_465_, v___y_466_, v___y_467_, v___y_468_, v___y_469_, v___y_470_);
lean_dec(v___y_470_);
lean_dec_ref(v___y_469_);
lean_dec(v___y_468_);
lean_dec_ref(v___y_467_);
lean_dec(v___y_466_);
return v_res_472_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1(lean_object* v_00_u03b1_473_, lean_object* v_mvarId_474_, lean_object* v_x_475_, lean_object* v___y_476_, lean_object* v___y_477_, lean_object* v___y_478_, lean_object* v___y_479_, lean_object* v___y_480_){
_start:
{
lean_object* v___x_482_; 
v___x_482_ = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(v_mvarId_474_, v_x_475_, v___y_476_, v___y_477_, v___y_478_, v___y_479_, v___y_480_);
return v___x_482_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___boxed(lean_object* v_00_u03b1_483_, lean_object* v_mvarId_484_, lean_object* v_x_485_, lean_object* v___y_486_, lean_object* v___y_487_, lean_object* v___y_488_, lean_object* v___y_489_, lean_object* v___y_490_, lean_object* v___y_491_){
_start:
{
lean_object* v_res_492_; 
v_res_492_ = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1(v_00_u03b1_483_, v_mvarId_484_, v_x_485_, v___y_486_, v___y_487_, v___y_488_, v___y_489_, v___y_490_);
lean_dec(v___y_490_);
lean_dec_ref(v___y_489_);
lean_dec(v___y_488_);
lean_dec_ref(v___y_487_);
lean_dec(v___y_486_);
return v_res_492_;
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4(lean_object* v_x_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_){
_start:
{
lean_object* v___x_500_; 
v___x_500_ = l_Lean_Meta_saveState___redArg(v___y_496_, v___y_498_);
if (lean_ptr_tag(v___x_500_) == 0)
{
lean_object* v_a_501_; lean_object* v___y_503_; lean_object* v_a_504_; lean_object* v___x_524_; 
v_a_501_ = lean_ctor_get(v___x_500_, 0);
lean_inc(v_a_501_);
lean_dec_ref_known(v___x_500_, 1);
lean_inc(v___y_498_);
lean_inc_ref(v___y_497_);
lean_inc(v___y_496_);
lean_inc_ref(v___y_495_);
lean_inc(v___y_494_);
v___x_524_ = lean_apply_6(v_x_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, lean_box(0));
if (lean_ptr_tag(v___x_524_) == 0)
{
lean_object* v_a_525_; uint8_t v___x_526_; 
v_a_525_ = lean_ctor_get(v___x_524_, 0);
lean_inc(v_a_525_);
v___x_526_ = lean_unbox(v_a_525_);
if (v___x_526_ == 0)
{
lean_object* v___x_527_; 
lean_dec_ref_known(v___x_524_, 1);
lean_inc(v_a_501_);
v___x_527_ = l_Lean_Meta_SavedState_restore___redArg(v_a_501_, v___y_496_, v___y_498_);
if (lean_ptr_tag(v___x_527_) == 0)
{
lean_object* v___x_529_; uint8_t v_isShared_530_; uint8_t v_isSharedCheck_534_; 
lean_dec(v_a_501_);
v_isSharedCheck_534_ = !lean_is_exclusive(v___x_527_);
if (v_isSharedCheck_534_ == 0)
{
lean_object* v_unused_535_; 
v_unused_535_ = lean_ctor_get(v___x_527_, 0);
lean_dec(v_unused_535_);
v___x_529_ = v___x_527_;
v_isShared_530_ = v_isSharedCheck_534_;
goto v_resetjp_528_;
}
else
{
lean_dec(v___x_527_);
v___x_529_ = lean_box(0);
v_isShared_530_ = v_isSharedCheck_534_;
goto v_resetjp_528_;
}
v_resetjp_528_:
{
lean_object* v___x_532_; 
if (v_isShared_530_ == 0)
{
lean_ctor_set(v___x_529_, 0, v_a_525_);
v___x_532_ = v___x_529_;
goto v_reusejp_531_;
}
else
{
lean_object* v_reuseFailAlloc_533_; 
v_reuseFailAlloc_533_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_533_, 0, v_a_525_);
v___x_532_ = v_reuseFailAlloc_533_;
goto v_reusejp_531_;
}
v_reusejp_531_:
{
return v___x_532_;
}
}
}
else
{
lean_object* v_a_536_; lean_object* v___x_538_; uint8_t v_isShared_539_; uint8_t v_isSharedCheck_543_; 
lean_dec(v_a_525_);
v_a_536_ = lean_ctor_get(v___x_527_, 0);
v_isSharedCheck_543_ = !lean_is_exclusive(v___x_527_);
if (v_isSharedCheck_543_ == 0)
{
v___x_538_ = v___x_527_;
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
else
{
lean_inc(v_a_536_);
lean_dec(v___x_527_);
v___x_538_ = lean_box(0);
v_isShared_539_ = v_isSharedCheck_543_;
goto v_resetjp_537_;
}
v_resetjp_537_:
{
lean_object* v___x_541_; 
lean_inc(v_a_536_);
if (v_isShared_539_ == 0)
{
v___x_541_ = v___x_538_;
goto v_reusejp_540_;
}
else
{
lean_object* v_reuseFailAlloc_542_; 
v_reuseFailAlloc_542_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_542_, 0, v_a_536_);
v___x_541_ = v_reuseFailAlloc_542_;
goto v_reusejp_540_;
}
v_reusejp_540_:
{
v___y_503_ = v___x_541_;
v_a_504_ = v_a_536_;
goto v___jp_502_;
}
}
}
}
else
{
lean_dec(v_a_525_);
lean_dec(v_a_501_);
return v___x_524_;
}
}
else
{
lean_object* v_a_544_; 
v_a_544_ = lean_ctor_get(v___x_524_, 0);
lean_inc(v_a_544_);
v___y_503_ = v___x_524_;
v_a_504_ = v_a_544_;
goto v___jp_502_;
}
v___jp_502_:
{
uint8_t v___x_505_; 
v___x_505_ = l_Lean_Exception_isInterrupt(v_a_504_);
if (v___x_505_ == 0)
{
uint8_t v___x_506_; 
lean_inc_ref(v_a_504_);
v___x_506_ = l_Lean_Exception_isRuntime(v_a_504_);
if (v___x_506_ == 0)
{
lean_object* v___x_507_; 
lean_dec_ref(v___y_503_);
v___x_507_ = l_Lean_Meta_SavedState_restore___redArg(v_a_501_, v___y_496_, v___y_498_);
if (lean_ptr_tag(v___x_507_) == 0)
{
lean_object* v___x_509_; uint8_t v_isShared_510_; uint8_t v_isSharedCheck_514_; 
v_isSharedCheck_514_ = !lean_is_exclusive(v___x_507_);
if (v_isSharedCheck_514_ == 0)
{
lean_object* v_unused_515_; 
v_unused_515_ = lean_ctor_get(v___x_507_, 0);
lean_dec(v_unused_515_);
v___x_509_ = v___x_507_;
v_isShared_510_ = v_isSharedCheck_514_;
goto v_resetjp_508_;
}
else
{
lean_dec(v___x_507_);
v___x_509_ = lean_box(0);
v_isShared_510_ = v_isSharedCheck_514_;
goto v_resetjp_508_;
}
v_resetjp_508_:
{
lean_object* v___x_512_; 
if (v_isShared_510_ == 0)
{
lean_ctor_set_tag(v___x_509_, 1);
lean_ctor_set(v___x_509_, 0, v_a_504_);
v___x_512_ = v___x_509_;
goto v_reusejp_511_;
}
else
{
lean_object* v_reuseFailAlloc_513_; 
v_reuseFailAlloc_513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_513_, 0, v_a_504_);
v___x_512_ = v_reuseFailAlloc_513_;
goto v_reusejp_511_;
}
v_reusejp_511_:
{
return v___x_512_;
}
}
}
else
{
lean_object* v_a_516_; lean_object* v___x_518_; uint8_t v_isShared_519_; uint8_t v_isSharedCheck_523_; 
lean_dec_ref(v_a_504_);
v_a_516_ = lean_ctor_get(v___x_507_, 0);
v_isSharedCheck_523_ = !lean_is_exclusive(v___x_507_);
if (v_isSharedCheck_523_ == 0)
{
v___x_518_ = v___x_507_;
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
else
{
lean_inc(v_a_516_);
lean_dec(v___x_507_);
v___x_518_ = lean_box(0);
v_isShared_519_ = v_isSharedCheck_523_;
goto v_resetjp_517_;
}
v_resetjp_517_:
{
lean_object* v___x_521_; 
if (v_isShared_519_ == 0)
{
v___x_521_ = v___x_518_;
goto v_reusejp_520_;
}
else
{
lean_object* v_reuseFailAlloc_522_; 
v_reuseFailAlloc_522_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_522_, 0, v_a_516_);
v___x_521_ = v_reuseFailAlloc_522_;
goto v_reusejp_520_;
}
v_reusejp_520_:
{
return v___x_521_;
}
}
}
}
else
{
lean_dec_ref(v_a_504_);
lean_dec(v_a_501_);
return v___y_503_;
}
}
else
{
lean_dec_ref(v_a_504_);
lean_dec(v_a_501_);
return v___y_503_;
}
}
}
else
{
lean_object* v_a_545_; lean_object* v___x_547_; uint8_t v_isShared_548_; uint8_t v_isSharedCheck_552_; 
lean_dec_ref(v_x_493_);
v_a_545_ = lean_ctor_get(v___x_500_, 0);
v_isSharedCheck_552_ = !lean_is_exclusive(v___x_500_);
if (v_isSharedCheck_552_ == 0)
{
v___x_547_ = v___x_500_;
v_isShared_548_ = v_isSharedCheck_552_;
goto v_resetjp_546_;
}
else
{
lean_inc(v_a_545_);
lean_dec(v___x_500_);
v___x_547_ = lean_box(0);
v_isShared_548_ = v_isSharedCheck_552_;
goto v_resetjp_546_;
}
v_resetjp_546_:
{
lean_object* v___x_550_; 
if (v_isShared_548_ == 0)
{
v___x_550_ = v___x_547_;
goto v_reusejp_549_;
}
else
{
lean_object* v_reuseFailAlloc_551_; 
v_reuseFailAlloc_551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_551_, 0, v_a_545_);
v___x_550_ = v_reuseFailAlloc_551_;
goto v_reusejp_549_;
}
v_reusejp_549_:
{
return v___x_550_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4___boxed(lean_object* v_x_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_){
_start:
{
lean_object* v_res_560_; 
v_res_560_ = l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4(v_x_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_);
lean_dec(v___y_558_);
lean_dec_ref(v___y_557_);
lean_dec(v___y_556_);
lean_dec_ref(v___y_555_);
lean_dec(v___y_554_);
return v_res_560_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(lean_object* v_msgData_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_){
_start:
{
lean_object* v___x_567_; lean_object* v_env_568_; uint8_t v___x_569_; lean_object* v_env_570_; lean_object* v___x_571_; lean_object* v_toCold_572_; lean_object* v_mctx_573_; lean_object* v_lctx_574_; lean_object* v_options_575_; lean_object* v___x_576_; lean_object* v___x_577_; lean_object* v___x_578_; 
v___x_567_ = lean_st_ref_get(v___y_565_);
v_env_568_ = lean_ctor_get(v___x_567_, 0);
lean_inc_ref(v_env_568_);
lean_dec(v___x_567_);
v___x_569_ = 0;
v_env_570_ = l_Lean_Environment_setRecordingDeps(v_env_568_, v___x_569_);
v___x_571_ = lean_st_ref_get(v___y_563_);
v_toCold_572_ = lean_ctor_get(v___y_564_, 0);
v_mctx_573_ = lean_ctor_get(v___x_571_, 0);
lean_inc_ref(v_mctx_573_);
lean_dec(v___x_571_);
v_lctx_574_ = lean_ctor_get(v___y_562_, 2);
v_options_575_ = lean_ctor_get(v_toCold_572_, 2);
lean_inc_ref(v_options_575_);
lean_inc_ref(v_lctx_574_);
v___x_576_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_576_, 0, v_env_570_);
lean_ctor_set(v___x_576_, 1, v_mctx_573_);
lean_ctor_set(v___x_576_, 2, v_lctx_574_);
lean_ctor_set(v___x_576_, 3, v_options_575_);
v___x_577_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_577_, 0, v___x_576_);
lean_ctor_set(v___x_577_, 1, v_msgData_561_);
v___x_578_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_578_, 0, v___x_577_);
return v___x_578_;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3___boxed(lean_object* v_msgData_579_, lean_object* v___y_580_, lean_object* v___y_581_, lean_object* v___y_582_, lean_object* v___y_583_, lean_object* v___y_584_){
_start:
{
lean_object* v_res_585_; 
v_res_585_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(v_msgData_579_, v___y_580_, v___y_581_, v___y_582_, v___y_583_);
lean_dec(v___y_583_);
lean_dec_ref(v___y_582_);
lean_dec(v___y_581_);
lean_dec_ref(v___y_580_);
return v_res_585_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(lean_object* v_cls_589_, lean_object* v_msg_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_){
_start:
{
lean_object* v_ref_596_; lean_object* v___x_597_; lean_object* v_a_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_643_; 
v_ref_596_ = lean_ctor_get(v___y_593_, 2);
v___x_597_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(v_msg_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_);
v_a_598_ = lean_ctor_get(v___x_597_, 0);
v_isSharedCheck_643_ = !lean_is_exclusive(v___x_597_);
if (v_isSharedCheck_643_ == 0)
{
v___x_600_ = v___x_597_;
v_isShared_601_ = v_isSharedCheck_643_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_a_598_);
lean_dec(v___x_597_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_643_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___x_602_; lean_object* v_traceState_603_; lean_object* v_env_604_; lean_object* v_nextMacroScope_605_; lean_object* v_ngen_606_; lean_object* v_auxDeclNGen_607_; lean_object* v_cache_608_; lean_object* v_recordedDeps_609_; lean_object* v_messages_610_; lean_object* v_infoState_611_; lean_object* v_snapshotTasks_612_; lean_object* v___x_614_; uint8_t v_isShared_615_; uint8_t v_isSharedCheck_642_; 
v___x_602_ = lean_st_ref_take(v___y_594_);
v_traceState_603_ = lean_ctor_get(v___x_602_, 4);
v_env_604_ = lean_ctor_get(v___x_602_, 0);
v_nextMacroScope_605_ = lean_ctor_get(v___x_602_, 1);
v_ngen_606_ = lean_ctor_get(v___x_602_, 2);
v_auxDeclNGen_607_ = lean_ctor_get(v___x_602_, 3);
v_cache_608_ = lean_ctor_get(v___x_602_, 5);
v_recordedDeps_609_ = lean_ctor_get(v___x_602_, 6);
v_messages_610_ = lean_ctor_get(v___x_602_, 7);
v_infoState_611_ = lean_ctor_get(v___x_602_, 8);
v_snapshotTasks_612_ = lean_ctor_get(v___x_602_, 9);
v_isSharedCheck_642_ = !lean_is_exclusive(v___x_602_);
if (v_isSharedCheck_642_ == 0)
{
v___x_614_ = v___x_602_;
v_isShared_615_ = v_isSharedCheck_642_;
goto v_resetjp_613_;
}
else
{
lean_inc(v_snapshotTasks_612_);
lean_inc(v_infoState_611_);
lean_inc(v_messages_610_);
lean_inc(v_recordedDeps_609_);
lean_inc(v_cache_608_);
lean_inc(v_traceState_603_);
lean_inc(v_auxDeclNGen_607_);
lean_inc(v_ngen_606_);
lean_inc(v_nextMacroScope_605_);
lean_inc(v_env_604_);
lean_dec(v___x_602_);
v___x_614_ = lean_box(0);
v_isShared_615_ = v_isSharedCheck_642_;
goto v_resetjp_613_;
}
v_resetjp_613_:
{
uint64_t v_tid_616_; lean_object* v_traces_617_; lean_object* v___x_619_; uint8_t v_isShared_620_; uint8_t v_isSharedCheck_641_; 
v_tid_616_ = lean_ctor_get_uint64(v_traceState_603_, sizeof(void*)*1);
v_traces_617_ = lean_ctor_get(v_traceState_603_, 0);
v_isSharedCheck_641_ = !lean_is_exclusive(v_traceState_603_);
if (v_isSharedCheck_641_ == 0)
{
v___x_619_ = v_traceState_603_;
v_isShared_620_ = v_isSharedCheck_641_;
goto v_resetjp_618_;
}
else
{
lean_inc(v_traces_617_);
lean_dec(v_traceState_603_);
v___x_619_ = lean_box(0);
v_isShared_620_ = v_isSharedCheck_641_;
goto v_resetjp_618_;
}
v_resetjp_618_:
{
lean_object* v___x_621_; lean_object* v___x_622_; double v___x_623_; uint8_t v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_632_; 
v___x_621_ = lean_box(0);
v___x_622_ = lean_box(0);
v___x_623_ = lean_float_of_bits(0ULL);
v___x_624_ = 0;
v___x_625_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__0));
v___x_626_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_626_, 0, v_cls_589_);
lean_ctor_set(v___x_626_, 1, v___x_622_);
lean_ctor_set(v___x_626_, 2, v___x_625_);
lean_ctor_set_float(v___x_626_, sizeof(void*)*3, v___x_623_);
lean_ctor_set_float(v___x_626_, sizeof(void*)*3 + 8, v___x_623_);
lean_ctor_set_uint8(v___x_626_, sizeof(void*)*3 + 16, v___x_624_);
v___x_627_ = ((lean_object*)(l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___closed__1));
v___x_628_ = lean_alloc_ctor(9, 3, 0);
lean_ctor_set(v___x_628_, 0, v___x_626_);
lean_ctor_set(v___x_628_, 1, v_a_598_);
lean_ctor_set(v___x_628_, 2, v___x_627_);
lean_inc(v_ref_596_);
v___x_629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_629_, 0, v_ref_596_);
lean_ctor_set(v___x_629_, 1, v___x_628_);
v___x_630_ = l_Lean_PersistentArray_push___redArg(v_traces_617_, v___x_629_);
if (v_isShared_620_ == 0)
{
lean_ctor_set(v___x_619_, 0, v___x_630_);
v___x_632_ = v___x_619_;
goto v_reusejp_631_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_630_);
lean_ctor_set_uint64(v_reuseFailAlloc_640_, sizeof(void*)*1, v_tid_616_);
v___x_632_ = v_reuseFailAlloc_640_;
goto v_reusejp_631_;
}
v_reusejp_631_:
{
lean_object* v___x_634_; 
if (v_isShared_615_ == 0)
{
lean_ctor_set(v___x_614_, 4, v___x_632_);
v___x_634_ = v___x_614_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_639_; 
v_reuseFailAlloc_639_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_639_, 0, v_env_604_);
lean_ctor_set(v_reuseFailAlloc_639_, 1, v_nextMacroScope_605_);
lean_ctor_set(v_reuseFailAlloc_639_, 2, v_ngen_606_);
lean_ctor_set(v_reuseFailAlloc_639_, 3, v_auxDeclNGen_607_);
lean_ctor_set(v_reuseFailAlloc_639_, 4, v___x_632_);
lean_ctor_set(v_reuseFailAlloc_639_, 5, v_cache_608_);
lean_ctor_set(v_reuseFailAlloc_639_, 6, v_recordedDeps_609_);
lean_ctor_set(v_reuseFailAlloc_639_, 7, v_messages_610_);
lean_ctor_set(v_reuseFailAlloc_639_, 8, v_infoState_611_);
lean_ctor_set(v_reuseFailAlloc_639_, 9, v_snapshotTasks_612_);
v___x_634_ = v_reuseFailAlloc_639_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
lean_object* v___x_635_; lean_object* v___x_637_; 
v___x_635_ = lean_st_ref_put(v___y_594_, v___x_634_);
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 0, v___x_621_);
v___x_637_ = v___x_600_;
goto v_reusejp_636_;
}
else
{
lean_object* v_reuseFailAlloc_638_; 
v_reuseFailAlloc_638_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_638_, 0, v___x_621_);
v___x_637_ = v_reuseFailAlloc_638_;
goto v_reusejp_636_;
}
v_reusejp_636_:
{
return v___x_637_;
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg___boxed(lean_object* v_cls_644_, lean_object* v_msg_645_, lean_object* v___y_646_, lean_object* v___y_647_, lean_object* v___y_648_, lean_object* v___y_649_, lean_object* v___y_650_){
_start:
{
lean_object* v_res_651_; 
v_res_651_ = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v_cls_644_, v_msg_645_, v___y_646_, v___y_647_, v___y_648_, v___y_649_);
lean_dec(v___y_649_);
lean_dec_ref(v___y_648_);
lean_dec(v___y_647_);
lean_dec_ref(v___y_646_);
return v_res_651_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0___boxed(lean_object* v_toInductionSubgoal_659_, lean_object* v_mvarId_660_, lean_object* v_fields_661_, lean_object* v_sz_662_, lean_object* v___x_663_, lean_object* v___x_664_, lean_object* v___x_665_, lean_object* v___y_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_){
_start:
{
size_t v_sz_boxed_672_; size_t v___x_13441__boxed_673_; uint8_t v___x_13443__boxed_674_; lean_object* v_res_675_; 
v_sz_boxed_672_ = lean_unbox_usize(v_sz_662_);
lean_dec(v_sz_662_);
v___x_13441__boxed_673_ = lean_unbox_usize(v___x_663_);
lean_dec(v___x_663_);
v___x_13443__boxed_674_ = lean_unbox(v___x_665_);
v_res_675_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0(v_toInductionSubgoal_659_, v_mvarId_660_, v_fields_661_, v_sz_boxed_672_, v___x_13441__boxed_673_, v___x_664_, v___x_13443__boxed_674_, v___y_666_, v___y_667_, v___y_668_, v___y_669_, v___y_670_);
lean_dec(v___y_670_);
lean_dec_ref(v___y_669_);
lean_dec(v___y_668_);
lean_dec_ref(v___y_667_);
lean_dec(v___y_666_);
lean_dec_ref(v_fields_661_);
return v_res_675_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2(lean_object* v_val_676_, lean_object* v_as_677_, size_t v_sz_678_, size_t v_i_679_, lean_object* v_b_680_, lean_object* v___y_681_, lean_object* v___y_682_, lean_object* v___y_683_, lean_object* v___y_684_, lean_object* v___y_685_){
_start:
{
uint8_t v___x_687_; 
v___x_687_ = lean_usize_dec_lt(v_i_679_, v_sz_678_);
if (v___x_687_ == 0)
{
lean_object* v___x_688_; 
v___x_688_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_688_, 0, v_b_680_);
return v___x_688_;
}
else
{
lean_object* v_a_689_; lean_object* v_toInductionSubgoal_690_; lean_object* v___x_692_; uint8_t v_isShared_693_; uint8_t v_isSharedCheck_731_; 
lean_dec_ref(v_b_680_);
v_a_689_ = lean_array_uget(v_as_677_, v_i_679_);
v_toInductionSubgoal_690_ = lean_ctor_get(v_a_689_, 0);
v_isSharedCheck_731_ = !lean_is_exclusive(v_a_689_);
if (v_isSharedCheck_731_ == 0)
{
lean_object* v_unused_732_; 
v_unused_732_ = lean_ctor_get(v_a_689_, 1);
lean_dec(v_unused_732_);
v___x_692_ = v_a_689_;
v_isShared_693_ = v_isSharedCheck_731_;
goto v_resetjp_691_;
}
else
{
lean_inc(v_toInductionSubgoal_690_);
lean_dec(v_a_689_);
v___x_692_ = lean_box(0);
v_isShared_693_ = v_isSharedCheck_731_;
goto v_resetjp_691_;
}
v_resetjp_691_:
{
lean_object* v_mvarId_694_; lean_object* v_fields_695_; lean_object* v___x_696_; lean_object* v___x_697_; lean_object* v___x_698_; uint8_t v___x_699_; size_t v_sz_700_; lean_object* v___x_701_; lean_object* v___x_702_; lean_object* v___x_703_; lean_object* v___f_704_; lean_object* v___x_705_; 
v_mvarId_694_ = lean_ctor_get(v_toInductionSubgoal_690_, 0);
lean_inc_n(v_mvarId_694_, 2);
v_fields_695_ = lean_ctor_get(v_toInductionSubgoal_690_, 1);
lean_inc_ref(v_fields_695_);
v___x_696_ = lean_box(0);
v___x_697_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0));
v___x_698_ = lean_unsigned_to_nat(0u);
v___x_699_ = lean_nat_dec_eq(v_val_676_, v___x_698_);
v_sz_700_ = lean_array_size(v_fields_695_);
v___x_701_ = lean_box_usize(v_sz_700_);
v___x_702_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed__const__1));
v___x_703_ = lean_box(v___x_699_);
v___f_704_ = lean_alloc_closure((void*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0___boxed), 13, 7);
lean_closure_set(v___f_704_, 0, v_toInductionSubgoal_690_);
lean_closure_set(v___f_704_, 1, v_mvarId_694_);
lean_closure_set(v___f_704_, 2, v_fields_695_);
lean_closure_set(v___f_704_, 3, v___x_701_);
lean_closure_set(v___f_704_, 4, v___x_702_);
lean_closure_set(v___f_704_, 5, v___x_697_);
lean_closure_set(v___f_704_, 6, v___x_703_);
v___x_705_ = l_Lean_MVarId_withContext___at___00Lean_Meta_ElimEmptyInductive_elim_spec__1___redArg(v_mvarId_694_, v___f_704_, v___y_681_, v___y_682_, v___y_683_, v___y_684_, v___y_685_);
if (lean_ptr_tag(v___x_705_) == 0)
{
lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_722_; 
v_a_706_ = lean_ctor_get(v___x_705_, 0);
v_isSharedCheck_722_ = !lean_is_exclusive(v___x_705_);
if (v_isSharedCheck_722_ == 0)
{
v___x_708_ = v___x_705_;
v_isShared_709_ = v_isSharedCheck_722_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_a_706_);
lean_dec(v___x_705_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_722_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
uint8_t v___x_710_; 
v___x_710_ = lean_unbox(v_a_706_);
lean_dec(v_a_706_);
if (v___x_710_ == 0)
{
lean_object* v___x_711_; lean_object* v___x_712_; lean_object* v___x_714_; 
v___x_711_ = lean_box(v___x_699_);
v___x_712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_712_, 0, v___x_711_);
if (v_isShared_693_ == 0)
{
lean_ctor_set(v___x_692_, 1, v___x_696_);
lean_ctor_set(v___x_692_, 0, v___x_712_);
v___x_714_ = v___x_692_;
goto v_reusejp_713_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v___x_712_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v___x_696_);
v___x_714_ = v_reuseFailAlloc_718_;
goto v_reusejp_713_;
}
v_reusejp_713_:
{
lean_object* v___x_716_; 
if (v_isShared_709_ == 0)
{
lean_ctor_set(v___x_708_, 0, v___x_714_);
v___x_716_ = v___x_708_;
goto v_reusejp_715_;
}
else
{
lean_object* v_reuseFailAlloc_717_; 
v_reuseFailAlloc_717_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_717_, 0, v___x_714_);
v___x_716_ = v_reuseFailAlloc_717_;
goto v_reusejp_715_;
}
v_reusejp_715_:
{
return v___x_716_;
}
}
}
else
{
size_t v___x_719_; size_t v___x_720_; 
lean_del_object(v___x_708_);
lean_del_object(v___x_692_);
v___x_719_ = ((size_t)1ULL);
v___x_720_ = lean_usize_add(v_i_679_, v___x_719_);
v_i_679_ = v___x_720_;
v_b_680_ = v___x_697_;
goto _start;
}
}
}
else
{
lean_object* v_a_723_; lean_object* v___x_725_; uint8_t v_isShared_726_; uint8_t v_isSharedCheck_730_; 
lean_del_object(v___x_692_);
v_a_723_ = lean_ctor_get(v___x_705_, 0);
v_isSharedCheck_730_ = !lean_is_exclusive(v___x_705_);
if (v_isSharedCheck_730_ == 0)
{
v___x_725_ = v___x_705_;
v_isShared_726_ = v_isSharedCheck_730_;
goto v_resetjp_724_;
}
else
{
lean_inc(v_a_723_);
lean_dec(v___x_705_);
v___x_725_ = lean_box(0);
v_isShared_726_ = v_isSharedCheck_730_;
goto v_resetjp_724_;
}
v_resetjp_724_:
{
lean_object* v___x_728_; 
if (v_isShared_726_ == 0)
{
v___x_728_ = v___x_725_;
goto v_reusejp_727_;
}
else
{
lean_object* v_reuseFailAlloc_729_; 
v_reuseFailAlloc_729_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_729_, 0, v_a_723_);
v___x_728_ = v_reuseFailAlloc_729_;
goto v_reusejp_727_;
}
v_reusejp_727_:
{
return v___x_728_;
}
}
}
}
}
}
}
static lean_object* _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__7(void){
_start:
{
lean_object* v___x_743_; lean_object* v___x_744_; lean_object* v___x_745_; 
v___x_743_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_744_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__6));
v___x_745_ = l_Lean_Name_append(v___x_744_, v___x_743_);
return v___x_745_;
}
}
static lean_object* _init_l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1(void){
_start:
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__0));
v___x_748_ = l_Lean_stringToMessageData(v___x_747_);
return v___x_748_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___lam__0(lean_object* v_mvarId_749_, lean_object* v_fvarId_750_, lean_object* v___x_751_, uint8_t v___x_752_, lean_object* v___x_753_, lean_object* v_val_754_, uint8_t v___x_755_, lean_object* v___y_756_, lean_object* v___y_757_, lean_object* v___y_758_, lean_object* v___y_759_, lean_object* v___y_760_){
_start:
{
lean_object* v___x_762_; 
v___x_762_ = l_Lean_MVarId_cases(v_mvarId_749_, v_fvarId_750_, v___x_751_, v___x_752_, v___x_753_, v___x_752_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
if (lean_ptr_tag(v___x_762_) == 0)
{
lean_object* v_a_763_; lean_object* v___y_765_; lean_object* v___y_766_; lean_object* v___y_767_; lean_object* v___y_768_; lean_object* v___y_769_; lean_object* v_toCold_796_; lean_object* v_options_797_; uint8_t v_hasTrace_798_; 
v_a_763_ = lean_ctor_get(v___x_762_, 0);
lean_inc(v_a_763_);
lean_dec_ref_known(v___x_762_, 1);
v_toCold_796_ = lean_ctor_get(v___y_759_, 0);
v_options_797_ = lean_ctor_get(v_toCold_796_, 2);
v_hasTrace_798_ = lean_ctor_get_uint8(v_options_797_, sizeof(void*)*1);
if (v_hasTrace_798_ == 0)
{
v___y_765_ = v___y_756_;
v___y_766_ = v___y_757_;
v___y_767_ = v___y_758_;
v___y_768_ = v___y_759_;
v___y_769_ = v___y_760_;
goto v___jp_764_;
}
else
{
lean_object* v_inheritedTraceOptions_799_; lean_object* v___x_800_; lean_object* v___x_801_; uint8_t v___x_802_; 
v_inheritedTraceOptions_799_ = lean_ctor_get(v_toCold_796_, 11);
v___x_800_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_801_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___closed__7, &l_Lean_Meta_ElimEmptyInductive_elim___closed__7_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__7);
v___x_802_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_799_, v_options_797_, v___x_801_);
if (v___x_802_ == 0)
{
v___y_765_ = v___y_756_;
v___y_766_ = v___y_757_;
v___y_767_ = v___y_758_;
v___y_768_ = v___y_759_;
v___y_769_ = v___y_760_;
goto v___jp_764_;
}
else
{
lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v___x_805_; lean_object* v___x_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_803_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1, &l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___lam__0___closed__1);
v___x_804_ = lean_array_get_size(v_a_763_);
v___x_805_ = l_Nat_reprFast(v___x_804_);
v___x_806_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_806_, 0, v___x_805_);
v___x_807_ = l_Lean_MessageData_ofFormat(v___x_806_);
v___x_808_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_808_, 0, v___x_803_);
lean_ctor_set(v___x_808_, 1, v___x_807_);
v___x_809_ = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v___x_800_, v___x_808_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
if (lean_ptr_tag(v___x_809_) == 0)
{
lean_dec_ref_known(v___x_809_, 1);
v___y_765_ = v___y_756_;
v___y_766_ = v___y_757_;
v___y_767_ = v___y_758_;
v___y_768_ = v___y_759_;
v___y_769_ = v___y_760_;
goto v___jp_764_;
}
else
{
lean_object* v_a_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_817_; 
lean_dec(v_a_763_);
v_a_810_ = lean_ctor_get(v___x_809_, 0);
v_isSharedCheck_817_ = !lean_is_exclusive(v___x_809_);
if (v_isSharedCheck_817_ == 0)
{
v___x_812_ = v___x_809_;
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_a_810_);
lean_dec(v___x_809_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_815_; 
if (v_isShared_813_ == 0)
{
v___x_815_ = v___x_812_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v_a_810_);
v___x_815_ = v_reuseFailAlloc_816_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
return v___x_815_;
}
}
}
}
}
v___jp_764_:
{
lean_object* v___x_770_; size_t v_sz_771_; size_t v___x_772_; lean_object* v___x_773_; 
v___x_770_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0));
v_sz_771_ = lean_array_size(v_a_763_);
v___x_772_ = ((size_t)0ULL);
v___x_773_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2(v_val_754_, v_a_763_, v_sz_771_, v___x_772_, v___x_770_, v___y_765_, v___y_766_, v___y_767_, v___y_768_, v___y_769_);
lean_dec(v_a_763_);
if (lean_ptr_tag(v___x_773_) == 0)
{
lean_object* v_a_774_; lean_object* v___x_776_; uint8_t v_isShared_777_; uint8_t v_isSharedCheck_787_; 
v_a_774_ = lean_ctor_get(v___x_773_, 0);
v_isSharedCheck_787_ = !lean_is_exclusive(v___x_773_);
if (v_isSharedCheck_787_ == 0)
{
v___x_776_ = v___x_773_;
v_isShared_777_ = v_isSharedCheck_787_;
goto v_resetjp_775_;
}
else
{
lean_inc(v_a_774_);
lean_dec(v___x_773_);
v___x_776_ = lean_box(0);
v_isShared_777_ = v_isSharedCheck_787_;
goto v_resetjp_775_;
}
v_resetjp_775_:
{
lean_object* v_fst_778_; 
v_fst_778_ = lean_ctor_get(v_a_774_, 0);
lean_inc(v_fst_778_);
lean_dec(v_a_774_);
if (!lean_is_scalar(v_fst_778_))
{
lean_object* v_val_783_; lean_object* v___x_785_; 
v_val_783_ = lean_ctor_get(v_fst_778_, 0);
lean_inc(v_val_783_);
lean_dec_ref_known(v_fst_778_, 1);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 0, v_val_783_);
v___x_785_ = v___x_776_;
goto v_reusejp_784_;
}
else
{
lean_object* v_reuseFailAlloc_786_; 
v_reuseFailAlloc_786_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_786_, 0, v_val_783_);
v___x_785_ = v_reuseFailAlloc_786_;
goto v_reusejp_784_;
}
v_reusejp_784_:
{
return v___x_785_;
}
}
else
{
lean_object* v___x_779_; lean_object* v___x_781_; 
v___x_779_ = lean_box(v___x_755_);
if (v_isShared_777_ == 0)
{
lean_ctor_set(v___x_776_, 0, v___x_779_);
v___x_781_ = v___x_776_;
goto v_reusejp_780_;
}
else
{
lean_object* v_reuseFailAlloc_782_; 
v_reuseFailAlloc_782_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_782_, 0, v___x_779_);
v___x_781_ = v_reuseFailAlloc_782_;
goto v_reusejp_780_;
}
v_reusejp_780_:
{
return v___x_781_;
}
}
}
}
else
{
lean_object* v_a_788_; lean_object* v___x_790_; uint8_t v_isShared_791_; uint8_t v_isSharedCheck_795_; 
v_a_788_ = lean_ctor_get(v___x_773_, 0);
v_isSharedCheck_795_ = !lean_is_exclusive(v___x_773_);
if (v_isSharedCheck_795_ == 0)
{
v___x_790_ = v___x_773_;
v_isShared_791_ = v_isSharedCheck_795_;
goto v_resetjp_789_;
}
else
{
lean_inc(v_a_788_);
lean_dec(v___x_773_);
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
}
}
else
{
lean_object* v_a_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_864_; 
v_a_818_ = lean_ctor_get(v___x_762_, 0);
v_isSharedCheck_864_ = !lean_is_exclusive(v___x_762_);
if (v_isSharedCheck_864_ == 0)
{
v___x_820_ = v___x_762_;
v_isShared_821_ = v_isSharedCheck_864_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_a_818_);
lean_dec(v___x_762_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_864_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
uint8_t v___x_822_; 
v___x_822_ = l_Lean_Exception_isInterrupt(v_a_818_);
if (v___x_822_ == 0)
{
uint8_t v___x_823_; 
lean_inc(v_a_818_);
v___x_823_ = l_Lean_Exception_isRuntime(v_a_818_);
if (v___x_823_ == 0)
{
lean_object* v_toCold_824_; lean_object* v_options_825_; uint8_t v_hasTrace_826_; 
v_toCold_824_ = lean_ctor_get(v___y_759_, 0);
v_options_825_ = lean_ctor_get(v_toCold_824_, 2);
v_hasTrace_826_ = lean_ctor_get_uint8(v_options_825_, sizeof(void*)*1);
if (v_hasTrace_826_ == 0)
{
lean_object* v___x_827_; lean_object* v___x_829_; 
lean_dec(v_a_818_);
v___x_827_ = lean_box(v___x_752_);
if (v_isShared_821_ == 0)
{
lean_ctor_set_tag(v___x_820_, 0);
lean_ctor_set(v___x_820_, 0, v___x_827_);
v___x_829_ = v___x_820_;
goto v_reusejp_828_;
}
else
{
lean_object* v_reuseFailAlloc_830_; 
v_reuseFailAlloc_830_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_830_, 0, v___x_827_);
v___x_829_ = v_reuseFailAlloc_830_;
goto v_reusejp_828_;
}
v_reusejp_828_:
{
return v___x_829_;
}
}
else
{
lean_object* v_inheritedTraceOptions_831_; lean_object* v___x_832_; lean_object* v___x_833_; uint8_t v___x_834_; 
v_inheritedTraceOptions_831_ = lean_ctor_get(v_toCold_824_, 11);
v___x_832_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_833_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___closed__7, &l_Lean_Meta_ElimEmptyInductive_elim___closed__7_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__7);
v___x_834_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_831_, v_options_825_, v___x_833_);
if (v___x_834_ == 0)
{
lean_object* v___x_835_; lean_object* v___x_837_; 
lean_dec(v_a_818_);
v___x_835_ = lean_box(v___x_752_);
if (v_isShared_821_ == 0)
{
lean_ctor_set_tag(v___x_820_, 0);
lean_ctor_set(v___x_820_, 0, v___x_835_);
v___x_837_ = v___x_820_;
goto v_reusejp_836_;
}
else
{
lean_object* v_reuseFailAlloc_838_; 
v_reuseFailAlloc_838_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_838_, 0, v___x_835_);
v___x_837_ = v_reuseFailAlloc_838_;
goto v_reusejp_836_;
}
v_reusejp_836_:
{
return v___x_837_;
}
}
else
{
lean_object* v___x_839_; lean_object* v___x_840_; 
lean_del_object(v___x_820_);
v___x_839_ = l_Lean_Exception_toMessageData(v_a_818_);
lean_dec(v_a_818_);
v___x_840_ = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v___x_832_, v___x_839_, v___y_757_, v___y_758_, v___y_759_, v___y_760_);
if (lean_ptr_tag(v___x_840_) == 0)
{
lean_object* v___x_842_; uint8_t v_isShared_843_; uint8_t v_isSharedCheck_848_; 
v_isSharedCheck_848_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_848_ == 0)
{
lean_object* v_unused_849_; 
v_unused_849_ = lean_ctor_get(v___x_840_, 0);
lean_dec(v_unused_849_);
v___x_842_ = v___x_840_;
v_isShared_843_ = v_isSharedCheck_848_;
goto v_resetjp_841_;
}
else
{
lean_dec(v___x_840_);
v___x_842_ = lean_box(0);
v_isShared_843_ = v_isSharedCheck_848_;
goto v_resetjp_841_;
}
v_resetjp_841_:
{
lean_object* v___x_844_; lean_object* v___x_846_; 
v___x_844_ = lean_box(v___x_752_);
if (v_isShared_843_ == 0)
{
lean_ctor_set(v___x_842_, 0, v___x_844_);
v___x_846_ = v___x_842_;
goto v_reusejp_845_;
}
else
{
lean_object* v_reuseFailAlloc_847_; 
v_reuseFailAlloc_847_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_847_, 0, v___x_844_);
v___x_846_ = v_reuseFailAlloc_847_;
goto v_reusejp_845_;
}
v_reusejp_845_:
{
return v___x_846_;
}
}
}
else
{
lean_object* v_a_850_; lean_object* v___x_852_; uint8_t v_isShared_853_; uint8_t v_isSharedCheck_857_; 
v_a_850_ = lean_ctor_get(v___x_840_, 0);
v_isSharedCheck_857_ = !lean_is_exclusive(v___x_840_);
if (v_isSharedCheck_857_ == 0)
{
v___x_852_ = v___x_840_;
v_isShared_853_ = v_isSharedCheck_857_;
goto v_resetjp_851_;
}
else
{
lean_inc(v_a_850_);
lean_dec(v___x_840_);
v___x_852_ = lean_box(0);
v_isShared_853_ = v_isSharedCheck_857_;
goto v_resetjp_851_;
}
v_resetjp_851_:
{
lean_object* v___x_855_; 
if (v_isShared_853_ == 0)
{
v___x_855_ = v___x_852_;
goto v_reusejp_854_;
}
else
{
lean_object* v_reuseFailAlloc_856_; 
v_reuseFailAlloc_856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_856_, 0, v_a_850_);
v___x_855_ = v_reuseFailAlloc_856_;
goto v_reusejp_854_;
}
v_reusejp_854_:
{
return v___x_855_;
}
}
}
}
}
}
else
{
lean_object* v___x_859_; 
if (v_isShared_821_ == 0)
{
v___x_859_ = v___x_820_;
goto v_reusejp_858_;
}
else
{
lean_object* v_reuseFailAlloc_860_; 
v_reuseFailAlloc_860_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_860_, 0, v_a_818_);
v___x_859_ = v_reuseFailAlloc_860_;
goto v_reusejp_858_;
}
v_reusejp_858_:
{
return v___x_859_;
}
}
}
else
{
lean_object* v___x_862_; 
if (v_isShared_821_ == 0)
{
v___x_862_ = v___x_820_;
goto v_reusejp_861_;
}
else
{
lean_object* v_reuseFailAlloc_863_; 
v_reuseFailAlloc_863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_863_, 0, v_a_818_);
v___x_862_ = v_reuseFailAlloc_863_;
goto v_reusejp_861_;
}
v_reusejp_861_:
{
return v___x_862_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___lam__0___boxed(lean_object* v_mvarId_865_, lean_object* v_fvarId_866_, lean_object* v___x_867_, lean_object* v___x_868_, lean_object* v___x_869_, lean_object* v_val_870_, lean_object* v___x_871_, lean_object* v___y_872_, lean_object* v___y_873_, lean_object* v___y_874_, lean_object* v___y_875_, lean_object* v___y_876_, lean_object* v___y_877_){
_start:
{
uint8_t v___x_13563__boxed_878_; uint8_t v___x_13566__boxed_879_; lean_object* v_res_880_; 
v___x_13563__boxed_878_ = lean_unbox(v___x_868_);
v___x_13566__boxed_879_ = lean_unbox(v___x_871_);
v_res_880_ = l_Lean_Meta_ElimEmptyInductive_elim___lam__0(v_mvarId_865_, v_fvarId_866_, v___x_867_, v___x_13563__boxed_878_, v___x_869_, v_val_870_, v___x_13566__boxed_879_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_);
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
lean_dec(v_val_870_);
return v_res_880_;
}
}
static lean_object* _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__9(void){
_start:
{
lean_object* v___x_882_; lean_object* v___x_883_; 
v___x_882_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__8));
v___x_883_ = l_Lean_stringToMessageData(v___x_882_);
return v___x_883_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim(lean_object* v_mvarId_884_, lean_object* v_fvarId_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_){
_start:
{
lean_object* v___x_896_; lean_object* v___x_897_; uint8_t v___x_898_; 
v___x_896_ = lean_st_ref_get(v_a_886_);
v___x_897_ = lean_unsigned_to_nat(0u);
v___x_898_ = lean_nat_dec_eq(v___x_896_, v___x_897_);
if (v___x_898_ == 0)
{
uint8_t v___x_899_; lean_object* v___x_900_; lean_object* v___x_901_; lean_object* v___x_902_; lean_object* v___x_903_; lean_object* v___x_904_; lean_object* v___x_905_; lean_object* v___x_906_; lean_object* v___x_907_; lean_object* v___f_908_; lean_object* v___x_909_; 
v___x_899_ = 1;
v___x_900_ = lean_st_ref_take(v_a_886_);
v___x_901_ = lean_unsigned_to_nat(1u);
v___x_902_ = lean_nat_sub(v___x_900_, v___x_901_);
lean_dec(v___x_900_);
v___x_903_ = lean_st_ref_put(v_a_886_, v___x_902_);
v___x_904_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__0));
v___x_905_ = lean_box(0);
v___x_906_ = lean_box(v___x_898_);
v___x_907_ = lean_box(v___x_899_);
v___f_908_ = lean_alloc_closure((void*)(l_Lean_Meta_ElimEmptyInductive_elim___lam__0___boxed), 13, 7);
lean_closure_set(v___f_908_, 0, v_mvarId_884_);
lean_closure_set(v___f_908_, 1, v_fvarId_885_);
lean_closure_set(v___f_908_, 2, v___x_904_);
lean_closure_set(v___f_908_, 3, v___x_906_);
lean_closure_set(v___f_908_, 4, v___x_905_);
lean_closure_set(v___f_908_, 5, v___x_896_);
lean_closure_set(v___f_908_, 6, v___x_907_);
v___x_909_ = l_Lean_commitWhen___at___00Lean_Meta_ElimEmptyInductive_elim_spec__4(v___f_908_, v_a_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_);
return v___x_909_;
}
else
{
lean_object* v_toCold_910_; lean_object* v_options_911_; uint8_t v_hasTrace_912_; 
lean_dec(v___x_896_);
lean_dec(v_fvarId_885_);
lean_dec(v_mvarId_884_);
v_toCold_910_ = lean_ctor_get(v_a_889_, 0);
v_options_911_ = lean_ctor_get(v_toCold_910_, 2);
v_hasTrace_912_ = lean_ctor_get_uint8(v_options_911_, sizeof(void*)*1);
if (v_hasTrace_912_ == 0)
{
goto v___jp_892_;
}
else
{
lean_object* v_inheritedTraceOptions_913_; lean_object* v___x_914_; lean_object* v___x_915_; uint8_t v___x_916_; 
v_inheritedTraceOptions_913_ = lean_ctor_get(v_toCold_910_, 11);
v___x_914_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_915_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___closed__7, &l_Lean_Meta_ElimEmptyInductive_elim___closed__7_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__7);
v___x_916_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_913_, v_options_911_, v___x_915_);
if (v___x_916_ == 0)
{
goto v___jp_892_;
}
else
{
lean_object* v___x_917_; lean_object* v___x_918_; 
v___x_917_ = lean_obj_once(&l_Lean_Meta_ElimEmptyInductive_elim___closed__9, &l_Lean_Meta_ElimEmptyInductive_elim___closed__9_once, _init_l_Lean_Meta_ElimEmptyInductive_elim___closed__9);
v___x_918_ = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v___x_914_, v___x_917_, v_a_887_, v_a_888_, v_a_889_, v_a_890_);
if (lean_ptr_tag(v___x_918_) == 0)
{
lean_dec_ref_known(v___x_918_, 1);
goto v___jp_892_;
}
else
{
lean_object* v_a_919_; lean_object* v___x_921_; uint8_t v_isShared_922_; uint8_t v_isSharedCheck_926_; 
v_a_919_ = lean_ctor_get(v___x_918_, 0);
v_isSharedCheck_926_ = !lean_is_exclusive(v___x_918_);
if (v_isSharedCheck_926_ == 0)
{
v___x_921_ = v___x_918_;
v_isShared_922_ = v_isSharedCheck_926_;
goto v_resetjp_920_;
}
else
{
lean_inc(v_a_919_);
lean_dec(v___x_918_);
v___x_921_ = lean_box(0);
v_isShared_922_ = v_isSharedCheck_926_;
goto v_resetjp_920_;
}
v_resetjp_920_:
{
lean_object* v___x_924_; 
if (v_isShared_922_ == 0)
{
v___x_924_ = v___x_921_;
goto v_reusejp_923_;
}
else
{
lean_object* v_reuseFailAlloc_925_; 
v_reuseFailAlloc_925_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_925_, 0, v_a_919_);
v___x_924_ = v_reuseFailAlloc_925_;
goto v_reusejp_923_;
}
v_reusejp_923_:
{
return v___x_924_;
}
}
}
}
}
}
v___jp_892_:
{
uint8_t v___x_893_; lean_object* v___x_894_; lean_object* v___x_895_; 
v___x_893_ = 0;
v___x_894_ = lean_box(v___x_893_);
v___x_895_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_895_, 0, v___x_894_);
return v___x_895_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0(lean_object* v___x_927_, lean_object* v___x_928_, lean_object* v_as_929_, size_t v_sz_930_, size_t v_i_931_, lean_object* v_b_932_, lean_object* v___y_933_, lean_object* v___y_934_, lean_object* v___y_935_, lean_object* v___y_936_, lean_object* v___y_937_){
_start:
{
lean_object* v_a_940_; uint8_t v___x_944_; 
v___x_944_ = lean_usize_dec_lt(v_i_931_, v_sz_930_);
if (v___x_944_ == 0)
{
lean_object* v___x_945_; 
lean_dec(v___x_928_);
lean_dec_ref(v___x_927_);
v___x_945_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_945_, 0, v_b_932_);
return v___x_945_;
}
else
{
lean_object* v_subst_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v_a_949_; lean_object* v___x_950_; uint8_t v___x_951_; 
lean_dec_ref(v_b_932_);
v_subst_946_ = lean_ctor_get(v___x_927_, 2);
v___x_947_ = lean_box(0);
v___x_948_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0));
v_a_949_ = lean_array_uget_borrowed(v_as_929_, v_i_931_);
lean_inc(v_subst_946_);
v___x_950_ = l_Lean_Meta_FVarSubst_apply(v_subst_946_, v_a_949_);
v___x_951_ = l_Lean_Expr_isFVar(v___x_950_);
if (v___x_951_ == 0)
{
lean_dec_ref(v___x_950_);
v_a_940_ = v___x_948_;
goto v___jp_939_;
}
else
{
lean_object* v___x_952_; lean_object* v___x_953_; 
v___x_952_ = l_Lean_Expr_fvarId_x21(v___x_950_);
lean_dec_ref(v___x_950_);
lean_inc(v___x_952_);
v___x_953_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(v___x_952_, v___y_934_, v___y_935_, v___y_936_, v___y_937_);
if (lean_ptr_tag(v___x_953_) == 0)
{
lean_object* v_a_954_; uint8_t v___x_955_; 
v_a_954_ = lean_ctor_get(v___x_953_, 0);
lean_inc(v_a_954_);
lean_dec_ref_known(v___x_953_, 1);
v___x_955_ = lean_unbox(v_a_954_);
lean_dec(v_a_954_);
if (v___x_955_ == 0)
{
lean_dec(v___x_952_);
v_a_940_ = v___x_948_;
goto v___jp_939_;
}
else
{
lean_object* v___x_956_; 
lean_inc(v___x_928_);
v___x_956_ = l_Lean_Meta_ElimEmptyInductive_elim(v___x_928_, v___x_952_, v___y_933_, v___y_934_, v___y_935_, v___y_936_, v___y_937_);
if (lean_ptr_tag(v___x_956_) == 0)
{
lean_object* v_a_957_; lean_object* v___x_959_; uint8_t v_isShared_960_; uint8_t v_isSharedCheck_968_; 
v_a_957_ = lean_ctor_get(v___x_956_, 0);
v_isSharedCheck_968_ = !lean_is_exclusive(v___x_956_);
if (v_isSharedCheck_968_ == 0)
{
v___x_959_ = v___x_956_;
v_isShared_960_ = v_isSharedCheck_968_;
goto v_resetjp_958_;
}
else
{
lean_inc(v_a_957_);
lean_dec(v___x_956_);
v___x_959_ = lean_box(0);
v_isShared_960_ = v_isSharedCheck_968_;
goto v_resetjp_958_;
}
v_resetjp_958_:
{
uint8_t v___x_961_; 
v___x_961_ = lean_unbox(v_a_957_);
lean_dec(v_a_957_);
if (v___x_961_ == 0)
{
lean_del_object(v___x_959_);
v_a_940_ = v___x_948_;
goto v___jp_939_;
}
else
{
lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_966_; 
lean_dec(v___x_928_);
lean_dec_ref(v___x_927_);
v___x_962_ = lean_box(v___x_951_);
v___x_963_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_963_, 0, v___x_962_);
v___x_964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_964_, 0, v___x_963_);
lean_ctor_set(v___x_964_, 1, v___x_947_);
if (v_isShared_960_ == 0)
{
lean_ctor_set(v___x_959_, 0, v___x_964_);
v___x_966_ = v___x_959_;
goto v_reusejp_965_;
}
else
{
lean_object* v_reuseFailAlloc_967_; 
v_reuseFailAlloc_967_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_967_, 0, v___x_964_);
v___x_966_ = v_reuseFailAlloc_967_;
goto v_reusejp_965_;
}
v_reusejp_965_:
{
return v___x_966_;
}
}
}
}
else
{
lean_object* v_a_969_; lean_object* v___x_971_; uint8_t v_isShared_972_; uint8_t v_isSharedCheck_976_; 
lean_dec(v___x_928_);
lean_dec_ref(v___x_927_);
v_a_969_ = lean_ctor_get(v___x_956_, 0);
v_isSharedCheck_976_ = !lean_is_exclusive(v___x_956_);
if (v_isSharedCheck_976_ == 0)
{
v___x_971_ = v___x_956_;
v_isShared_972_ = v_isSharedCheck_976_;
goto v_resetjp_970_;
}
else
{
lean_inc(v_a_969_);
lean_dec(v___x_956_);
v___x_971_ = lean_box(0);
v_isShared_972_ = v_isSharedCheck_976_;
goto v_resetjp_970_;
}
v_resetjp_970_:
{
lean_object* v___x_974_; 
if (v_isShared_972_ == 0)
{
v___x_974_ = v___x_971_;
goto v_reusejp_973_;
}
else
{
lean_object* v_reuseFailAlloc_975_; 
v_reuseFailAlloc_975_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_975_, 0, v_a_969_);
v___x_974_ = v_reuseFailAlloc_975_;
goto v_reusejp_973_;
}
v_reusejp_973_:
{
return v___x_974_;
}
}
}
}
}
else
{
lean_object* v_a_977_; lean_object* v___x_979_; uint8_t v_isShared_980_; uint8_t v_isSharedCheck_984_; 
lean_dec(v___x_952_);
lean_dec(v___x_928_);
lean_dec_ref(v___x_927_);
v_a_977_ = lean_ctor_get(v___x_953_, 0);
v_isSharedCheck_984_ = !lean_is_exclusive(v___x_953_);
if (v_isSharedCheck_984_ == 0)
{
v___x_979_ = v___x_953_;
v_isShared_980_ = v_isSharedCheck_984_;
goto v_resetjp_978_;
}
else
{
lean_inc(v_a_977_);
lean_dec(v___x_953_);
v___x_979_ = lean_box(0);
v_isShared_980_ = v_isSharedCheck_984_;
goto v_resetjp_978_;
}
v_resetjp_978_:
{
lean_object* v___x_982_; 
if (v_isShared_980_ == 0)
{
v___x_982_ = v___x_979_;
goto v_reusejp_981_;
}
else
{
lean_object* v_reuseFailAlloc_983_; 
v_reuseFailAlloc_983_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_983_, 0, v_a_977_);
v___x_982_ = v_reuseFailAlloc_983_;
goto v_reusejp_981_;
}
v_reusejp_981_:
{
return v___x_982_;
}
}
}
}
}
v___jp_939_:
{
size_t v___x_941_; size_t v___x_942_; 
v___x_941_ = ((size_t)1ULL);
v___x_942_ = lean_usize_add(v_i_931_, v___x_941_);
lean_inc_ref(v_a_940_);
v_i_931_ = v___x_942_;
v_b_932_ = v_a_940_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___lam__0(lean_object* v_toInductionSubgoal_985_, lean_object* v_mvarId_986_, lean_object* v_fields_987_, size_t v_sz_988_, size_t v___x_989_, lean_object* v___x_990_, uint8_t v___x_991_, lean_object* v___y_992_, lean_object* v___y_993_, lean_object* v___y_994_, lean_object* v___y_995_, lean_object* v___y_996_){
_start:
{
lean_object* v___x_998_; 
v___x_998_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0(v_toInductionSubgoal_985_, v_mvarId_986_, v_fields_987_, v_sz_988_, v___x_989_, v___x_990_, v___y_992_, v___y_993_, v___y_994_, v___y_995_, v___y_996_);
if (lean_ptr_tag(v___x_998_) == 0)
{
lean_object* v_a_999_; lean_object* v___x_1001_; uint8_t v_isShared_1002_; uint8_t v_isSharedCheck_1012_; 
v_a_999_ = lean_ctor_get(v___x_998_, 0);
v_isSharedCheck_1012_ = !lean_is_exclusive(v___x_998_);
if (v_isSharedCheck_1012_ == 0)
{
v___x_1001_ = v___x_998_;
v_isShared_1002_ = v_isSharedCheck_1012_;
goto v_resetjp_1000_;
}
else
{
lean_inc(v_a_999_);
lean_dec(v___x_998_);
v___x_1001_ = lean_box(0);
v_isShared_1002_ = v_isSharedCheck_1012_;
goto v_resetjp_1000_;
}
v_resetjp_1000_:
{
lean_object* v_fst_1003_; 
v_fst_1003_ = lean_ctor_get(v_a_999_, 0);
lean_inc(v_fst_1003_);
lean_dec(v_a_999_);
if (!lean_is_scalar(v_fst_1003_))
{
lean_object* v_val_1008_; lean_object* v___x_1010_; 
v_val_1008_ = lean_ctor_get(v_fst_1003_, 0);
lean_inc(v_val_1008_);
lean_dec_ref_known(v_fst_1003_, 1);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 0, v_val_1008_);
v___x_1010_ = v___x_1001_;
goto v_reusejp_1009_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_val_1008_);
v___x_1010_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1009_;
}
v_reusejp_1009_:
{
return v___x_1010_;
}
}
else
{
lean_object* v___x_1004_; lean_object* v___x_1006_; 
v___x_1004_ = lean_box(v___x_991_);
if (v_isShared_1002_ == 0)
{
lean_ctor_set(v___x_1001_, 0, v___x_1004_);
v___x_1006_ = v___x_1001_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1007_; 
v_reuseFailAlloc_1007_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1007_, 0, v___x_1004_);
v___x_1006_ = v_reuseFailAlloc_1007_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
return v___x_1006_;
}
}
}
}
else
{
lean_object* v_a_1013_; lean_object* v___x_1015_; uint8_t v_isShared_1016_; uint8_t v_isSharedCheck_1020_; 
v_a_1013_ = lean_ctor_get(v___x_998_, 0);
v_isSharedCheck_1020_ = !lean_is_exclusive(v___x_998_);
if (v_isSharedCheck_1020_ == 0)
{
v___x_1015_ = v___x_998_;
v_isShared_1016_ = v_isSharedCheck_1020_;
goto v_resetjp_1014_;
}
else
{
lean_inc(v_a_1013_);
lean_dec(v___x_998_);
v___x_1015_ = lean_box(0);
v_isShared_1016_ = v_isSharedCheck_1020_;
goto v_resetjp_1014_;
}
v_resetjp_1014_:
{
lean_object* v___x_1018_; 
if (v_isShared_1016_ == 0)
{
v___x_1018_ = v___x_1015_;
goto v_reusejp_1017_;
}
else
{
lean_object* v_reuseFailAlloc_1019_; 
v_reuseFailAlloc_1019_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1019_, 0, v_a_1013_);
v___x_1018_ = v_reuseFailAlloc_1019_;
goto v_reusejp_1017_;
}
v_reusejp_1017_:
{
return v___x_1018_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___boxed(lean_object* v_val_1021_, lean_object* v_as_1022_, lean_object* v_sz_1023_, lean_object* v_i_1024_, lean_object* v_b_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_, lean_object* v___y_1030_, lean_object* v___y_1031_){
_start:
{
size_t v_sz_boxed_1032_; size_t v_i_boxed_1033_; lean_object* v_res_1034_; 
v_sz_boxed_1032_ = lean_unbox_usize(v_sz_1023_);
lean_dec(v_sz_1023_);
v_i_boxed_1033_ = lean_unbox_usize(v_i_1024_);
lean_dec(v_i_1024_);
v_res_1034_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2(v_val_1021_, v_as_1022_, v_sz_boxed_1032_, v_i_boxed_1033_, v_b_1025_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
lean_dec(v___y_1030_);
lean_dec_ref(v___y_1029_);
lean_dec(v___y_1028_);
lean_dec_ref(v___y_1027_);
lean_dec(v___y_1026_);
lean_dec_ref(v_as_1022_);
lean_dec(v_val_1021_);
return v_res_1034_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0___boxed(lean_object* v___x_1035_, lean_object* v___x_1036_, lean_object* v_as_1037_, lean_object* v_sz_1038_, lean_object* v_i_1039_, lean_object* v_b_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_){
_start:
{
size_t v_sz_boxed_1047_; size_t v_i_boxed_1048_; lean_object* v_res_1049_; 
v_sz_boxed_1047_ = lean_unbox_usize(v_sz_1038_);
lean_dec(v_sz_1038_);
v_i_boxed_1048_ = lean_unbox_usize(v_i_1039_);
lean_dec(v_i_1039_);
v_res_1049_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__0(v___x_1035_, v___x_1036_, v_as_1037_, v_sz_boxed_1047_, v_i_boxed_1048_, v_b_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_);
lean_dec(v___y_1045_);
lean_dec_ref(v___y_1044_);
lean_dec(v___y_1043_);
lean_dec_ref(v___y_1042_);
lean_dec(v___y_1041_);
lean_dec_ref(v_as_1037_);
return v_res_1049_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_ElimEmptyInductive_elim___boxed(lean_object* v_mvarId_1050_, lean_object* v_fvarId_1051_, lean_object* v_a_1052_, lean_object* v_a_1053_, lean_object* v_a_1054_, lean_object* v_a_1055_, lean_object* v_a_1056_, lean_object* v_a_1057_){
_start:
{
lean_object* v_res_1058_; 
v_res_1058_ = l_Lean_Meta_ElimEmptyInductive_elim(v_mvarId_1050_, v_fvarId_1051_, v_a_1052_, v_a_1053_, v_a_1054_, v_a_1055_, v_a_1056_);
lean_dec(v_a_1056_);
lean_dec_ref(v_a_1055_);
lean_dec(v_a_1054_);
lean_dec_ref(v_a_1053_);
lean_dec(v_a_1052_);
return v_res_1058_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3(lean_object* v_cls_1059_, lean_object* v_msg_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_){
_start:
{
lean_object* v___x_1067_; 
v___x_1067_ = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___redArg(v_cls_1059_, v_msg_1060_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_);
return v___x_1067_;
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3___boxed(lean_object* v_cls_1068_, lean_object* v_msg_1069_, lean_object* v___y_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_){
_start:
{
lean_object* v_res_1076_; 
v_res_1076_ = l_Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3(v_cls_1068_, v_msg_1069_, v___y_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_);
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v___y_1070_);
return v_res_1076_;
}
}
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0(lean_object* v_x_1077_, lean_object* v___y_1078_, lean_object* v___y_1079_, lean_object* v___y_1080_, lean_object* v___y_1081_){
_start:
{
lean_object* v___x_1083_; 
v___x_1083_ = l_Lean_Meta_saveState___redArg(v___y_1079_, v___y_1081_);
if (lean_ptr_tag(v___x_1083_) == 0)
{
lean_object* v_a_1084_; lean_object* v___y_1086_; lean_object* v_a_1087_; lean_object* v___x_1107_; 
v_a_1084_ = lean_ctor_get(v___x_1083_, 0);
lean_inc(v_a_1084_);
lean_dec_ref_known(v___x_1083_, 1);
lean_inc(v___y_1081_);
lean_inc_ref(v___y_1080_);
lean_inc(v___y_1079_);
lean_inc_ref(v___y_1078_);
v___x_1107_ = lean_apply_5(v_x_1077_, v___y_1078_, v___y_1079_, v___y_1080_, v___y_1081_, lean_box(0));
if (lean_ptr_tag(v___x_1107_) == 0)
{
lean_object* v_a_1108_; uint8_t v___x_1109_; 
v_a_1108_ = lean_ctor_get(v___x_1107_, 0);
lean_inc(v_a_1108_);
v___x_1109_ = lean_unbox(v_a_1108_);
if (v___x_1109_ == 0)
{
lean_object* v___x_1110_; 
lean_dec_ref_known(v___x_1107_, 1);
lean_inc(v_a_1084_);
v___x_1110_ = l_Lean_Meta_SavedState_restore___redArg(v_a_1084_, v___y_1079_, v___y_1081_);
if (lean_ptr_tag(v___x_1110_) == 0)
{
lean_object* v___x_1112_; uint8_t v_isShared_1113_; uint8_t v_isSharedCheck_1117_; 
lean_dec(v_a_1084_);
v_isSharedCheck_1117_ = !lean_is_exclusive(v___x_1110_);
if (v_isSharedCheck_1117_ == 0)
{
lean_object* v_unused_1118_; 
v_unused_1118_ = lean_ctor_get(v___x_1110_, 0);
lean_dec(v_unused_1118_);
v___x_1112_ = v___x_1110_;
v_isShared_1113_ = v_isSharedCheck_1117_;
goto v_resetjp_1111_;
}
else
{
lean_dec(v___x_1110_);
v___x_1112_ = lean_box(0);
v_isShared_1113_ = v_isSharedCheck_1117_;
goto v_resetjp_1111_;
}
v_resetjp_1111_:
{
lean_object* v___x_1115_; 
if (v_isShared_1113_ == 0)
{
lean_ctor_set(v___x_1112_, 0, v_a_1108_);
v___x_1115_ = v___x_1112_;
goto v_reusejp_1114_;
}
else
{
lean_object* v_reuseFailAlloc_1116_; 
v_reuseFailAlloc_1116_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1116_, 0, v_a_1108_);
v___x_1115_ = v_reuseFailAlloc_1116_;
goto v_reusejp_1114_;
}
v_reusejp_1114_:
{
return v___x_1115_;
}
}
}
else
{
lean_object* v_a_1119_; lean_object* v___x_1121_; uint8_t v_isShared_1122_; uint8_t v_isSharedCheck_1126_; 
lean_dec(v_a_1108_);
v_a_1119_ = lean_ctor_get(v___x_1110_, 0);
v_isSharedCheck_1126_ = !lean_is_exclusive(v___x_1110_);
if (v_isSharedCheck_1126_ == 0)
{
v___x_1121_ = v___x_1110_;
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
else
{
lean_inc(v_a_1119_);
lean_dec(v___x_1110_);
v___x_1121_ = lean_box(0);
v_isShared_1122_ = v_isSharedCheck_1126_;
goto v_resetjp_1120_;
}
v_resetjp_1120_:
{
lean_object* v___x_1124_; 
lean_inc(v_a_1119_);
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
v___y_1086_ = v___x_1124_;
v_a_1087_ = v_a_1119_;
goto v___jp_1085_;
}
}
}
}
else
{
lean_dec(v_a_1108_);
lean_dec(v_a_1084_);
return v___x_1107_;
}
}
else
{
lean_object* v_a_1127_; 
v_a_1127_ = lean_ctor_get(v___x_1107_, 0);
lean_inc(v_a_1127_);
v___y_1086_ = v___x_1107_;
v_a_1087_ = v_a_1127_;
goto v___jp_1085_;
}
v___jp_1085_:
{
uint8_t v___x_1088_; 
v___x_1088_ = l_Lean_Exception_isInterrupt(v_a_1087_);
if (v___x_1088_ == 0)
{
uint8_t v___x_1089_; 
lean_inc_ref(v_a_1087_);
v___x_1089_ = l_Lean_Exception_isRuntime(v_a_1087_);
if (v___x_1089_ == 0)
{
lean_object* v___x_1090_; 
lean_dec_ref(v___y_1086_);
v___x_1090_ = l_Lean_Meta_SavedState_restore___redArg(v_a_1084_, v___y_1079_, v___y_1081_);
if (lean_ptr_tag(v___x_1090_) == 0)
{
lean_object* v___x_1092_; uint8_t v_isShared_1093_; uint8_t v_isSharedCheck_1097_; 
v_isSharedCheck_1097_ = !lean_is_exclusive(v___x_1090_);
if (v_isSharedCheck_1097_ == 0)
{
lean_object* v_unused_1098_; 
v_unused_1098_ = lean_ctor_get(v___x_1090_, 0);
lean_dec(v_unused_1098_);
v___x_1092_ = v___x_1090_;
v_isShared_1093_ = v_isSharedCheck_1097_;
goto v_resetjp_1091_;
}
else
{
lean_dec(v___x_1090_);
v___x_1092_ = lean_box(0);
v_isShared_1093_ = v_isSharedCheck_1097_;
goto v_resetjp_1091_;
}
v_resetjp_1091_:
{
lean_object* v___x_1095_; 
if (v_isShared_1093_ == 0)
{
lean_ctor_set_tag(v___x_1092_, 1);
lean_ctor_set(v___x_1092_, 0, v_a_1087_);
v___x_1095_ = v___x_1092_;
goto v_reusejp_1094_;
}
else
{
lean_object* v_reuseFailAlloc_1096_; 
v_reuseFailAlloc_1096_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1096_, 0, v_a_1087_);
v___x_1095_ = v_reuseFailAlloc_1096_;
goto v_reusejp_1094_;
}
v_reusejp_1094_:
{
return v___x_1095_;
}
}
}
else
{
lean_object* v_a_1099_; lean_object* v___x_1101_; uint8_t v_isShared_1102_; uint8_t v_isSharedCheck_1106_; 
lean_dec_ref(v_a_1087_);
v_a_1099_ = lean_ctor_get(v___x_1090_, 0);
v_isSharedCheck_1106_ = !lean_is_exclusive(v___x_1090_);
if (v_isSharedCheck_1106_ == 0)
{
v___x_1101_ = v___x_1090_;
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
else
{
lean_inc(v_a_1099_);
lean_dec(v___x_1090_);
v___x_1101_ = lean_box(0);
v_isShared_1102_ = v_isSharedCheck_1106_;
goto v_resetjp_1100_;
}
v_resetjp_1100_:
{
lean_object* v___x_1104_; 
if (v_isShared_1102_ == 0)
{
v___x_1104_ = v___x_1101_;
goto v_reusejp_1103_;
}
else
{
lean_object* v_reuseFailAlloc_1105_; 
v_reuseFailAlloc_1105_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1105_, 0, v_a_1099_);
v___x_1104_ = v_reuseFailAlloc_1105_;
goto v_reusejp_1103_;
}
v_reusejp_1103_:
{
return v___x_1104_;
}
}
}
}
else
{
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1084_);
return v___y_1086_;
}
}
else
{
lean_dec_ref(v_a_1087_);
lean_dec(v_a_1084_);
return v___y_1086_;
}
}
}
else
{
lean_object* v_a_1128_; lean_object* v___x_1130_; uint8_t v_isShared_1131_; uint8_t v_isSharedCheck_1135_; 
lean_dec_ref(v_x_1077_);
v_a_1128_ = lean_ctor_get(v___x_1083_, 0);
v_isSharedCheck_1135_ = !lean_is_exclusive(v___x_1083_);
if (v_isSharedCheck_1135_ == 0)
{
v___x_1130_ = v___x_1083_;
v_isShared_1131_ = v_isSharedCheck_1135_;
goto v_resetjp_1129_;
}
else
{
lean_inc(v_a_1128_);
lean_dec(v___x_1083_);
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
LEAN_EXPORT lean_object* l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0___boxed(lean_object* v_x_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_){
_start:
{
lean_object* v_res_1142_; 
v_res_1142_ = l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0(v_x_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_);
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
return v_res_1142_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(lean_object* v_mvarId_1143_, lean_object* v_x_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_){
_start:
{
lean_object* v___x_1150_; 
v___x_1150_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1143_, v_x_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_);
if (lean_ptr_tag(v___x_1150_) == 0)
{
lean_object* v_a_1151_; lean_object* v___x_1153_; uint8_t v_isShared_1154_; uint8_t v_isSharedCheck_1158_; 
v_a_1151_ = lean_ctor_get(v___x_1150_, 0);
v_isSharedCheck_1158_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1158_ == 0)
{
v___x_1153_ = v___x_1150_;
v_isShared_1154_ = v_isSharedCheck_1158_;
goto v_resetjp_1152_;
}
else
{
lean_inc(v_a_1151_);
lean_dec(v___x_1150_);
v___x_1153_ = lean_box(0);
v_isShared_1154_ = v_isSharedCheck_1158_;
goto v_resetjp_1152_;
}
v_resetjp_1152_:
{
lean_object* v___x_1156_; 
if (v_isShared_1154_ == 0)
{
v___x_1156_ = v___x_1153_;
goto v_reusejp_1155_;
}
else
{
lean_object* v_reuseFailAlloc_1157_; 
v_reuseFailAlloc_1157_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1157_, 0, v_a_1151_);
v___x_1156_ = v_reuseFailAlloc_1157_;
goto v_reusejp_1155_;
}
v_reusejp_1155_:
{
return v___x_1156_;
}
}
}
else
{
lean_object* v_a_1159_; lean_object* v___x_1161_; uint8_t v_isShared_1162_; uint8_t v_isSharedCheck_1166_; 
v_a_1159_ = lean_ctor_get(v___x_1150_, 0);
v_isSharedCheck_1166_ = !lean_is_exclusive(v___x_1150_);
if (v_isSharedCheck_1166_ == 0)
{
v___x_1161_ = v___x_1150_;
v_isShared_1162_ = v_isSharedCheck_1166_;
goto v_resetjp_1160_;
}
else
{
lean_inc(v_a_1159_);
lean_dec(v___x_1150_);
v___x_1161_ = lean_box(0);
v_isShared_1162_ = v_isSharedCheck_1166_;
goto v_resetjp_1160_;
}
v_resetjp_1160_:
{
lean_object* v___x_1164_; 
if (v_isShared_1162_ == 0)
{
v___x_1164_ = v___x_1161_;
goto v_reusejp_1163_;
}
else
{
lean_object* v_reuseFailAlloc_1165_; 
v_reuseFailAlloc_1165_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1165_, 0, v_a_1159_);
v___x_1164_ = v_reuseFailAlloc_1165_;
goto v_reusejp_1163_;
}
v_reusejp_1163_:
{
return v___x_1164_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg___boxed(lean_object* v_mvarId_1167_, lean_object* v_x_1168_, lean_object* v___y_1169_, lean_object* v___y_1170_, lean_object* v___y_1171_, lean_object* v___y_1172_, lean_object* v___y_1173_){
_start:
{
lean_object* v_res_1174_; 
v_res_1174_ = l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_1167_, v_x_1168_, v___y_1169_, v___y_1170_, v___y_1171_, v___y_1172_);
lean_dec(v___y_1172_);
lean_dec_ref(v___y_1171_);
lean_dec(v___y_1170_);
lean_dec_ref(v___y_1169_);
return v_res_1174_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1(lean_object* v_00_u03b1_1175_, lean_object* v_mvarId_1176_, lean_object* v_x_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_){
_start:
{
lean_object* v___x_1183_; 
v___x_1183_ = l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_1176_, v_x_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_);
return v___x_1183_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___boxed(lean_object* v_00_u03b1_1184_, lean_object* v_mvarId_1185_, lean_object* v_x_1186_, lean_object* v___y_1187_, lean_object* v___y_1188_, lean_object* v___y_1189_, lean_object* v___y_1190_, lean_object* v___y_1191_){
_start:
{
lean_object* v_res_1192_; 
v_res_1192_ = l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1(v_00_u03b1_1184_, v_mvarId_1185_, v_x_1186_, v___y_1187_, v___y_1188_, v___y_1189_, v___y_1190_);
lean_dec(v___y_1190_);
lean_dec_ref(v___y_1189_);
lean_dec(v___y_1188_);
lean_dec_ref(v___y_1187_);
return v_res_1192_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__0(lean_object* v_mvarId_1193_, lean_object* v_fuel_1194_, lean_object* v_fvarId_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_){
_start:
{
lean_object* v___x_1201_; 
v___x_1201_ = l_Lean_MVarId_exfalso(v_mvarId_1193_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
if (lean_ptr_tag(v___x_1201_) == 0)
{
lean_object* v_a_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; 
v_a_1202_ = lean_ctor_get(v___x_1201_, 0);
lean_inc(v_a_1202_);
lean_dec_ref_known(v___x_1201_, 1);
v___x_1203_ = lean_st_mk_ref(v_fuel_1194_);
v___x_1204_ = l_Lean_Meta_ElimEmptyInductive_elim(v_a_1202_, v_fvarId_1195_, v___x_1203_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_);
if (lean_ptr_tag(v___x_1204_) == 0)
{
lean_object* v_a_1205_; lean_object* v___x_1207_; uint8_t v_isShared_1208_; uint8_t v_isSharedCheck_1213_; 
v_a_1205_ = lean_ctor_get(v___x_1204_, 0);
v_isSharedCheck_1213_ = !lean_is_exclusive(v___x_1204_);
if (v_isSharedCheck_1213_ == 0)
{
v___x_1207_ = v___x_1204_;
v_isShared_1208_ = v_isSharedCheck_1213_;
goto v_resetjp_1206_;
}
else
{
lean_inc(v_a_1205_);
lean_dec(v___x_1204_);
v___x_1207_ = lean_box(0);
v_isShared_1208_ = v_isSharedCheck_1213_;
goto v_resetjp_1206_;
}
v_resetjp_1206_:
{
lean_object* v___x_1209_; lean_object* v___x_1211_; 
v___x_1209_ = lean_st_ref_get(v___x_1203_);
lean_dec(v___x_1203_);
lean_dec(v___x_1209_);
if (v_isShared_1208_ == 0)
{
v___x_1211_ = v___x_1207_;
goto v_reusejp_1210_;
}
else
{
lean_object* v_reuseFailAlloc_1212_; 
v_reuseFailAlloc_1212_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1212_, 0, v_a_1205_);
v___x_1211_ = v_reuseFailAlloc_1212_;
goto v_reusejp_1210_;
}
v_reusejp_1210_:
{
return v___x_1211_;
}
}
}
else
{
lean_dec(v___x_1203_);
return v___x_1204_;
}
}
else
{
lean_object* v_a_1214_; lean_object* v___x_1216_; uint8_t v_isShared_1217_; uint8_t v_isSharedCheck_1221_; 
lean_dec(v_fvarId_1195_);
lean_dec(v_fuel_1194_);
v_a_1214_ = lean_ctor_get(v___x_1201_, 0);
v_isSharedCheck_1221_ = !lean_is_exclusive(v___x_1201_);
if (v_isSharedCheck_1221_ == 0)
{
v___x_1216_ = v___x_1201_;
v_isShared_1217_ = v_isSharedCheck_1221_;
goto v_resetjp_1215_;
}
else
{
lean_inc(v_a_1214_);
lean_dec(v___x_1201_);
v___x_1216_ = lean_box(0);
v_isShared_1217_ = v_isSharedCheck_1221_;
goto v_resetjp_1215_;
}
v_resetjp_1215_:
{
lean_object* v___x_1219_; 
if (v_isShared_1217_ == 0)
{
v___x_1219_ = v___x_1216_;
goto v_reusejp_1218_;
}
else
{
lean_object* v_reuseFailAlloc_1220_; 
v_reuseFailAlloc_1220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1220_, 0, v_a_1214_);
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
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__0___boxed(lean_object* v_mvarId_1222_, lean_object* v_fuel_1223_, lean_object* v_fvarId_1224_, lean_object* v___y_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_){
_start:
{
lean_object* v_res_1230_; 
v_res_1230_ = l_Lean_Meta_elimEmptyInductive___lam__0(v_mvarId_1222_, v_fuel_1223_, v_fvarId_1224_, v___y_1225_, v___y_1226_, v___y_1227_, v___y_1228_);
lean_dec(v___y_1228_);
lean_dec_ref(v___y_1227_);
lean_dec(v___y_1226_);
lean_dec_ref(v___y_1225_);
return v_res_1230_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__1(lean_object* v_fvarId_1231_, lean_object* v___f_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_){
_start:
{
lean_object* v___x_1238_; 
v___x_1238_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isElimEmptyInductiveCandidate(v_fvarId_1231_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_);
if (lean_ptr_tag(v___x_1238_) == 0)
{
lean_object* v_a_1239_; uint8_t v___x_1240_; 
v_a_1239_ = lean_ctor_get(v___x_1238_, 0);
v___x_1240_ = lean_unbox(v_a_1239_);
if (v___x_1240_ == 0)
{
lean_dec_ref(v___f_1232_);
return v___x_1238_;
}
else
{
lean_object* v___x_1241_; 
lean_dec_ref_known(v___x_1238_, 1);
v___x_1241_ = l_Lean_commitWhen___at___00Lean_Meta_elimEmptyInductive_spec__0(v___f_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_);
return v___x_1241_;
}
}
else
{
lean_dec_ref(v___f_1232_);
return v___x_1238_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___lam__1___boxed(lean_object* v_fvarId_1242_, lean_object* v___f_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_){
_start:
{
lean_object* v_res_1249_; 
v_res_1249_ = l_Lean_Meta_elimEmptyInductive___lam__1(v_fvarId_1242_, v___f_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_);
lean_dec(v___y_1247_);
lean_dec_ref(v___y_1246_);
lean_dec(v___y_1245_);
lean_dec_ref(v___y_1244_);
return v_res_1249_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive(lean_object* v_mvarId_1250_, lean_object* v_fvarId_1251_, lean_object* v_fuel_1252_, lean_object* v_a_1253_, lean_object* v_a_1254_, lean_object* v_a_1255_, lean_object* v_a_1256_){
_start:
{
lean_object* v___f_1258_; lean_object* v___f_1259_; lean_object* v___x_1260_; 
lean_inc(v_fvarId_1251_);
lean_inc(v_mvarId_1250_);
v___f_1258_ = lean_alloc_closure((void*)(l_Lean_Meta_elimEmptyInductive___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1258_, 0, v_mvarId_1250_);
lean_closure_set(v___f_1258_, 1, v_fuel_1252_);
lean_closure_set(v___f_1258_, 2, v_fvarId_1251_);
v___f_1259_ = lean_alloc_closure((void*)(l_Lean_Meta_elimEmptyInductive___lam__1___boxed), 7, 2);
lean_closure_set(v___f_1259_, 0, v_fvarId_1251_);
lean_closure_set(v___f_1259_, 1, v___f_1258_);
v___x_1260_ = l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_1250_, v___f_1259_, v_a_1253_, v_a_1254_, v_a_1255_, v_a_1256_);
return v___x_1260_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_elimEmptyInductive___boxed(lean_object* v_mvarId_1261_, lean_object* v_fvarId_1262_, lean_object* v_fuel_1263_, lean_object* v_a_1264_, lean_object* v_a_1265_, lean_object* v_a_1266_, lean_object* v_a_1267_, lean_object* v_a_1268_){
_start:
{
lean_object* v_res_1269_; 
v_res_1269_ = l_Lean_Meta_elimEmptyInductive(v_mvarId_1261_, v_fvarId_1262_, v_fuel_1263_, v_a_1264_, v_a_1265_, v_a_1266_, v_a_1267_);
lean_dec(v_a_1267_);
lean_dec_ref(v_a_1266_);
lean_dec(v_a_1265_);
lean_dec_ref(v_a_1264_);
return v_res_1269_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isGenDiseq(lean_object* v_e_1270_){
_start:
{
uint8_t v___x_1271_; 
v___x_1271_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_e_1270_);
return v___x_1271_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isGenDiseq___boxed(lean_object* v_e_1272_){
_start:
{
uint8_t v_res_1273_; lean_object* v_r_1274_; 
v_res_1273_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_isGenDiseq(v_e_1272_);
lean_dec_ref(v_e_1272_);
v_r_1274_ = lean_box(v_res_1273_);
return v_r_1274_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go(lean_object* v_e_1275_, lean_object* v_acc_1276_){
_start:
{
if (lean_ptr_tag(v_e_1275_) == 7)
{
lean_object* v_binderType_1277_; lean_object* v_body_1278_; uint8_t v___y_1280_; lean_object* v___x_1284_; uint8_t v___x_1285_; 
v_binderType_1277_ = lean_ctor_get(v_e_1275_, 1);
v_body_1278_ = lean_ctor_get(v_e_1275_, 2);
v___x_1284_ = lean_unsigned_to_nat(0u);
v___x_1285_ = lean_expr_has_loose_bvar(v_body_1278_, v___x_1284_);
if (v___x_1285_ == 0)
{
uint8_t v___x_1286_; 
v___x_1286_ = l_Lean_Expr_isEq(v_binderType_1277_);
if (v___x_1286_ == 0)
{
uint8_t v___x_1287_; 
v___x_1287_ = l_Lean_Expr_isHEq(v_binderType_1277_);
v___y_1280_ = v___x_1287_;
goto v___jp_1279_;
}
else
{
v___y_1280_ = v___x_1286_;
goto v___jp_1279_;
}
}
else
{
uint8_t v___x_1288_; 
v___x_1288_ = 0;
v___y_1280_ = v___x_1288_;
goto v___jp_1279_;
}
v___jp_1279_:
{
lean_object* v___x_1281_; lean_object* v___x_1282_; 
v___x_1281_ = lean_box(v___y_1280_);
v___x_1282_ = lean_array_push(v_acc_1276_, v___x_1281_);
v_e_1275_ = v_body_1278_;
v_acc_1276_ = v___x_1282_;
goto _start;
}
}
else
{
return v_acc_1276_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go___boxed(lean_object* v_e_1289_, lean_object* v_acc_1290_){
_start:
{
lean_object* v_res_1291_; 
v_res_1291_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go(v_e_1289_, v_acc_1290_);
lean_dec_ref(v_e_1289_);
return v_res_1291_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqMask(lean_object* v_e_1294_){
_start:
{
lean_object* v___x_1295_; lean_object* v___x_1296_; 
v___x_1295_ = ((lean_object*)(l_Lean_Meta_mkGenDiseqMask___closed__0));
v___x_1296_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_mkGenDiseqMask_go(v_e_1294_, v___x_1295_);
return v___x_1296_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqMask___boxed(lean_object* v_e_1297_){
_start:
{
lean_object* v_res_1298_; 
v_res_1298_ = l_Lean_Meta_mkGenDiseqMask(v_e_1297_);
lean_dec_ref(v_e_1297_);
return v_res_1298_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0(lean_object* v_msg_1300_, lean_object* v___y_1301_, lean_object* v___y_1302_, lean_object* v___y_1303_, lean_object* v___y_1304_){
_start:
{
lean_object* v___f_1306_; lean_object* v___x_3073__overap_1307_; lean_object* v___x_1308_; 
v___f_1306_ = ((lean_object*)(l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___closed__0));
v___x_3073__overap_1307_ = lean_panic_fn_borrowed(v___f_1306_, v_msg_1300_);
lean_inc(v___y_1304_);
lean_inc_ref(v___y_1303_);
lean_inc(v___y_1302_);
lean_inc_ref(v___y_1301_);
v___x_1308_ = lean_apply_5(v___x_3073__overap_1307_, v___y_1301_, v___y_1302_, v___y_1303_, v___y_1304_, lean_box(0));
return v___x_1308_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0___boxed(lean_object* v_msg_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_){
_start:
{
lean_object* v_res_1315_; 
v_res_1315_ = l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0(v_msg_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_);
lean_dec(v___y_1313_);
lean_dec_ref(v___y_1312_);
lean_dec(v___y_1311_);
lean_dec_ref(v___y_1310_);
return v_res_1315_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(lean_object* v_e_1316_, lean_object* v___y_1317_){
_start:
{
uint8_t v___x_1319_; 
v___x_1319_ = l_Lean_Expr_hasMVar(v_e_1316_);
if (v___x_1319_ == 0)
{
lean_object* v___x_1320_; 
v___x_1320_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1320_, 0, v_e_1316_);
return v___x_1320_;
}
else
{
lean_object* v___x_1321_; lean_object* v_mctx_1322_; lean_object* v___x_1323_; lean_object* v_fst_1324_; lean_object* v_snd_1325_; lean_object* v___x_1326_; lean_object* v_cache_1327_; lean_object* v_zetaDeltaFVarIds_1328_; lean_object* v_postponed_1329_; lean_object* v_diag_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1339_; 
v___x_1321_ = lean_st_ref_get(v___y_1317_);
v_mctx_1322_ = lean_ctor_get(v___x_1321_, 0);
lean_inc_ref(v_mctx_1322_);
lean_dec(v___x_1321_);
v___x_1323_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_1316_, v_mctx_1322_);
v_fst_1324_ = lean_ctor_get(v___x_1323_, 0);
lean_inc(v_fst_1324_);
v_snd_1325_ = lean_ctor_get(v___x_1323_, 1);
lean_inc(v_snd_1325_);
lean_dec_ref(v___x_1323_);
v___x_1326_ = lean_st_ref_take(v___y_1317_);
v_cache_1327_ = lean_ctor_get(v___x_1326_, 1);
v_zetaDeltaFVarIds_1328_ = lean_ctor_get(v___x_1326_, 2);
v_postponed_1329_ = lean_ctor_get(v___x_1326_, 3);
v_diag_1330_ = lean_ctor_get(v___x_1326_, 4);
v_isSharedCheck_1339_ = !lean_is_exclusive(v___x_1326_);
if (v_isSharedCheck_1339_ == 0)
{
lean_object* v_unused_1340_; 
v_unused_1340_ = lean_ctor_get(v___x_1326_, 0);
lean_dec(v_unused_1340_);
v___x_1332_ = v___x_1326_;
v_isShared_1333_ = v_isSharedCheck_1339_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_diag_1330_);
lean_inc(v_postponed_1329_);
lean_inc(v_zetaDeltaFVarIds_1328_);
lean_inc(v_cache_1327_);
lean_dec(v___x_1326_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1339_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1335_; 
if (v_isShared_1333_ == 0)
{
lean_ctor_set(v___x_1332_, 0, v_snd_1325_);
v___x_1335_ = v___x_1332_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1338_; 
v_reuseFailAlloc_1338_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1338_, 0, v_snd_1325_);
lean_ctor_set(v_reuseFailAlloc_1338_, 1, v_cache_1327_);
lean_ctor_set(v_reuseFailAlloc_1338_, 2, v_zetaDeltaFVarIds_1328_);
lean_ctor_set(v_reuseFailAlloc_1338_, 3, v_postponed_1329_);
lean_ctor_set(v_reuseFailAlloc_1338_, 4, v_diag_1330_);
v___x_1335_ = v_reuseFailAlloc_1338_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
lean_object* v___x_1336_; lean_object* v___x_1337_; 
v___x_1336_ = lean_st_ref_put(v___y_1317_, v___x_1335_);
v___x_1337_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1337_, 0, v_fst_1324_);
return v___x_1337_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg___boxed(lean_object* v_e_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_){
_start:
{
lean_object* v_res_1344_; 
v_res_1344_ = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v_e_1341_, v___y_1342_);
lean_dec(v___y_1342_);
return v_res_1344_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2(lean_object* v_e_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_){
_start:
{
lean_object* v___x_1351_; 
v___x_1351_ = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v_e_1345_, v___y_1347_);
return v___x_1351_;
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___boxed(lean_object* v_e_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_, lean_object* v___y_1357_){
_start:
{
lean_object* v_res_1358_; 
v_res_1358_ = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2(v_e_1352_, v___y_1353_, v___y_1354_, v___y_1355_, v___y_1356_);
lean_dec(v___y_1356_);
lean_dec_ref(v___y_1355_);
lean_dec(v___y_1354_);
lean_dec_ref(v___y_1353_);
return v_res_1358_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(lean_object* v_k_1359_, uint8_t v_allowLevelAssignments_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_){
_start:
{
lean_object* v___x_1366_; 
v___x_1366_ = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_1360_, v_k_1359_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
if (lean_ptr_tag(v___x_1366_) == 0)
{
lean_object* v_a_1367_; lean_object* v___x_1369_; uint8_t v_isShared_1370_; uint8_t v_isSharedCheck_1374_; 
v_a_1367_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1374_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1374_ == 0)
{
v___x_1369_ = v___x_1366_;
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
else
{
lean_inc(v_a_1367_);
lean_dec(v___x_1366_);
v___x_1369_ = lean_box(0);
v_isShared_1370_ = v_isSharedCheck_1374_;
goto v_resetjp_1368_;
}
v_resetjp_1368_:
{
lean_object* v___x_1372_; 
if (v_isShared_1370_ == 0)
{
v___x_1372_ = v___x_1369_;
goto v_reusejp_1371_;
}
else
{
lean_object* v_reuseFailAlloc_1373_; 
v_reuseFailAlloc_1373_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1373_, 0, v_a_1367_);
v___x_1372_ = v_reuseFailAlloc_1373_;
goto v_reusejp_1371_;
}
v_reusejp_1371_:
{
return v___x_1372_;
}
}
}
else
{
lean_object* v_a_1375_; lean_object* v___x_1377_; uint8_t v_isShared_1378_; uint8_t v_isSharedCheck_1382_; 
v_a_1375_ = lean_ctor_get(v___x_1366_, 0);
v_isSharedCheck_1382_ = !lean_is_exclusive(v___x_1366_);
if (v_isSharedCheck_1382_ == 0)
{
v___x_1377_ = v___x_1366_;
v_isShared_1378_ = v_isSharedCheck_1382_;
goto v_resetjp_1376_;
}
else
{
lean_inc(v_a_1375_);
lean_dec(v___x_1366_);
v___x_1377_ = lean_box(0);
v_isShared_1378_ = v_isSharedCheck_1382_;
goto v_resetjp_1376_;
}
v_resetjp_1376_:
{
lean_object* v___x_1380_; 
if (v_isShared_1378_ == 0)
{
v___x_1380_ = v___x_1377_;
goto v_reusejp_1379_;
}
else
{
lean_object* v_reuseFailAlloc_1381_; 
v_reuseFailAlloc_1381_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1381_, 0, v_a_1375_);
v___x_1380_ = v_reuseFailAlloc_1381_;
goto v_reusejp_1379_;
}
v_reusejp_1379_:
{
return v___x_1380_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg___boxed(lean_object* v_k_1383_, lean_object* v_allowLevelAssignments_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1390_; lean_object* v_res_1391_; 
v_allowLevelAssignments_boxed_1390_ = lean_unbox(v_allowLevelAssignments_1384_);
v_res_1391_ = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(v_k_1383_, v_allowLevelAssignments_boxed_1390_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
return v_res_1391_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3(lean_object* v_00_u03b1_1392_, lean_object* v_k_1393_, uint8_t v_allowLevelAssignments_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_){
_start:
{
lean_object* v___x_1400_; 
v___x_1400_ = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(v_k_1393_, v_allowLevelAssignments_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
return v___x_1400_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___boxed(lean_object* v_00_u03b1_1401_, lean_object* v_k_1402_, lean_object* v_allowLevelAssignments_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_1409_; lean_object* v_res_1410_; 
v_allowLevelAssignments_boxed_1409_ = lean_unbox(v_allowLevelAssignments_1403_);
v_res_1410_ = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3(v_00_u03b1_1401_, v_k_1402_, v_allowLevelAssignments_boxed_1409_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_);
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec_ref(v___y_1404_);
return v_res_1410_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1(lean_object* v_as_1413_, size_t v_sz_1414_, size_t v_i_1415_, lean_object* v_b_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_){
_start:
{
lean_object* v_a_1423_; uint8_t v___x_1427_; 
v___x_1427_ = lean_usize_dec_lt(v_i_1415_, v_sz_1414_);
if (v___x_1427_ == 0)
{
lean_object* v___x_1428_; 
v___x_1428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1428_, 0, v_b_1416_);
return v___x_1428_;
}
else
{
lean_object* v_snd_1429_; lean_object* v___x_1431_; uint8_t v_isShared_1432_; uint8_t v_isSharedCheck_1591_; 
v_snd_1429_ = lean_ctor_get(v_b_1416_, 1);
v_isSharedCheck_1591_ = !lean_is_exclusive(v_b_1416_);
if (v_isSharedCheck_1591_ == 0)
{
lean_object* v_unused_1592_; 
v_unused_1592_ = lean_ctor_get(v_b_1416_, 0);
lean_dec(v_unused_1592_);
v___x_1431_ = v_b_1416_;
v_isShared_1432_ = v_isSharedCheck_1591_;
goto v_resetjp_1430_;
}
else
{
lean_inc(v_snd_1429_);
lean_dec(v_b_1416_);
v___x_1431_ = lean_box(0);
v_isShared_1432_ = v_isSharedCheck_1591_;
goto v_resetjp_1430_;
}
v_resetjp_1430_:
{
lean_object* v_array_1433_; lean_object* v_start_1434_; lean_object* v_stop_1435_; lean_object* v___x_1436_; uint8_t v___x_1437_; 
v_array_1433_ = lean_ctor_get(v_snd_1429_, 0);
v_start_1434_ = lean_ctor_get(v_snd_1429_, 1);
v_stop_1435_ = lean_ctor_get(v_snd_1429_, 2);
v___x_1436_ = lean_box(0);
v___x_1437_ = lean_nat_dec_lt(v_start_1434_, v_stop_1435_);
if (v___x_1437_ == 0)
{
lean_object* v___x_1439_; 
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 0, v___x_1436_);
v___x_1439_ = v___x_1431_;
goto v_reusejp_1438_;
}
else
{
lean_object* v_reuseFailAlloc_1441_; 
v_reuseFailAlloc_1441_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1441_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1441_, 1, v_snd_1429_);
v___x_1439_ = v_reuseFailAlloc_1441_;
goto v_reusejp_1438_;
}
v_reusejp_1438_:
{
lean_object* v___x_1440_; 
v___x_1440_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1440_, 0, v___x_1439_);
return v___x_1440_;
}
}
else
{
lean_object* v___x_1443_; uint8_t v_isShared_1444_; uint8_t v_isSharedCheck_1587_; 
lean_inc(v_stop_1435_);
lean_inc(v_start_1434_);
lean_inc_ref(v_array_1433_);
v_isSharedCheck_1587_ = !lean_is_exclusive(v_snd_1429_);
if (v_isSharedCheck_1587_ == 0)
{
lean_object* v_unused_1588_; lean_object* v_unused_1589_; lean_object* v_unused_1590_; 
v_unused_1588_ = lean_ctor_get(v_snd_1429_, 2);
lean_dec(v_unused_1588_);
v_unused_1589_ = lean_ctor_get(v_snd_1429_, 1);
lean_dec(v_unused_1589_);
v_unused_1590_ = lean_ctor_get(v_snd_1429_, 0);
lean_dec(v_unused_1590_);
v___x_1443_ = v_snd_1429_;
v_isShared_1444_ = v_isSharedCheck_1587_;
goto v_resetjp_1442_;
}
else
{
lean_dec(v_snd_1429_);
v___x_1443_ = lean_box(0);
v_isShared_1444_ = v_isSharedCheck_1587_;
goto v_resetjp_1442_;
}
v_resetjp_1442_:
{
lean_object* v___x_1445_; lean_object* v___x_1446_; lean_object* v___x_1447_; lean_object* v___x_1449_; 
v___x_1445_ = lean_array_fget(v_array_1433_, v_start_1434_);
v___x_1446_ = lean_unsigned_to_nat(1u);
v___x_1447_ = lean_nat_add(v_start_1434_, v___x_1446_);
lean_dec(v_start_1434_);
if (v_isShared_1444_ == 0)
{
lean_ctor_set(v___x_1443_, 1, v___x_1447_);
v___x_1449_ = v___x_1443_;
goto v_reusejp_1448_;
}
else
{
lean_object* v_reuseFailAlloc_1586_; 
v_reuseFailAlloc_1586_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_1586_, 0, v_array_1433_);
lean_ctor_set(v_reuseFailAlloc_1586_, 1, v___x_1447_);
lean_ctor_set(v_reuseFailAlloc_1586_, 2, v_stop_1435_);
v___x_1449_ = v_reuseFailAlloc_1586_;
goto v_reusejp_1448_;
}
v_reusejp_1448_:
{
uint8_t v___x_1450_; 
v___x_1450_ = lean_unbox(v___x_1445_);
lean_dec(v___x_1445_);
if (v___x_1450_ == 0)
{
lean_object* v___x_1452_; 
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 1, v___x_1449_);
lean_ctor_set(v___x_1431_, 0, v___x_1436_);
v___x_1452_ = v___x_1431_;
goto v_reusejp_1451_;
}
else
{
lean_object* v_reuseFailAlloc_1453_; 
v_reuseFailAlloc_1453_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1453_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1453_, 1, v___x_1449_);
v___x_1452_ = v_reuseFailAlloc_1453_;
goto v_reusejp_1451_;
}
v_reusejp_1451_:
{
v_a_1423_ = v___x_1452_;
goto v___jp_1422_;
}
}
else
{
lean_object* v_a_1454_; lean_object* v___y_1456_; lean_object* v___y_1457_; lean_object* v___y_1458_; lean_object* v___y_1459_; lean_object* v___x_1526_; 
v_a_1454_ = lean_array_uget_borrowed(v_as_1413_, v_i_1415_);
lean_inc(v_a_1454_);
v___x_1526_ = lean_infer_type(v_a_1454_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
if (lean_ptr_tag(v___x_1526_) == 0)
{
lean_object* v_a_1527_; lean_object* v___x_1528_; 
v_a_1527_ = lean_ctor_get(v___x_1526_, 0);
lean_inc(v_a_1527_);
lean_dec_ref_known(v___x_1526_, 1);
v___x_1528_ = l_Lean_Meta_matchEq_x3f(v_a_1527_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
if (lean_ptr_tag(v___x_1528_) == 0)
{
lean_object* v_a_1529_; 
v_a_1529_ = lean_ctor_get(v___x_1528_, 0);
lean_inc(v_a_1529_);
lean_dec_ref_known(v___x_1528_, 1);
if (lean_obj_tag(v_a_1529_) == 1)
{
lean_object* v_val_1530_; lean_object* v_snd_1531_; lean_object* v_fst_1532_; lean_object* v___x_1534_; uint8_t v_isShared_1535_; uint8_t v_isSharedCheck_1568_; 
v_val_1530_ = lean_ctor_get(v_a_1529_, 0);
lean_inc(v_val_1530_);
lean_dec_ref_known(v_a_1529_, 1);
v_snd_1531_ = lean_ctor_get(v_val_1530_, 1);
lean_inc(v_snd_1531_);
lean_dec(v_val_1530_);
v_fst_1532_ = lean_ctor_get(v_snd_1531_, 0);
v_isSharedCheck_1568_ = !lean_is_exclusive(v_snd_1531_);
if (v_isSharedCheck_1568_ == 0)
{
lean_object* v_unused_1569_; 
v_unused_1569_ = lean_ctor_get(v_snd_1531_, 1);
lean_dec(v_unused_1569_);
v___x_1534_ = v_snd_1531_;
v_isShared_1535_ = v_isSharedCheck_1568_;
goto v_resetjp_1533_;
}
else
{
lean_inc(v_fst_1532_);
lean_dec(v_snd_1531_);
v___x_1534_ = lean_box(0);
v_isShared_1535_ = v_isSharedCheck_1568_;
goto v_resetjp_1533_;
}
v_resetjp_1533_:
{
lean_object* v___x_1536_; 
v___x_1536_ = l_Lean_Meta_mkEqRefl(v_fst_1532_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
if (lean_ptr_tag(v___x_1536_) == 0)
{
lean_object* v_a_1537_; lean_object* v___x_1538_; 
v_a_1537_ = lean_ctor_get(v___x_1536_, 0);
lean_inc(v_a_1537_);
lean_dec_ref_known(v___x_1536_, 1);
lean_inc(v_a_1454_);
v___x_1538_ = l_Lean_Meta_isExprDefEq(v_a_1454_, v_a_1537_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_);
if (lean_ptr_tag(v___x_1538_) == 0)
{
lean_object* v_a_1539_; lean_object* v___x_1541_; uint8_t v_isShared_1542_; uint8_t v_isSharedCheck_1551_; 
v_a_1539_ = lean_ctor_get(v___x_1538_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1541_ = v___x_1538_;
v_isShared_1542_ = v_isSharedCheck_1551_;
goto v_resetjp_1540_;
}
else
{
lean_inc(v_a_1539_);
lean_dec(v___x_1538_);
v___x_1541_ = lean_box(0);
v_isShared_1542_ = v_isSharedCheck_1551_;
goto v_resetjp_1540_;
}
v_resetjp_1540_:
{
uint8_t v___x_1543_; 
v___x_1543_ = lean_unbox(v_a_1539_);
lean_dec(v_a_1539_);
if (v___x_1543_ == 0)
{
lean_object* v___x_1544_; lean_object* v___x_1546_; 
lean_del_object(v___x_1431_);
v___x_1544_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0));
if (v_isShared_1535_ == 0)
{
lean_ctor_set(v___x_1534_, 1, v___x_1449_);
lean_ctor_set(v___x_1534_, 0, v___x_1544_);
v___x_1546_ = v___x_1534_;
goto v_reusejp_1545_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v___x_1544_);
lean_ctor_set(v_reuseFailAlloc_1550_, 1, v___x_1449_);
v___x_1546_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1545_;
}
v_reusejp_1545_:
{
lean_object* v___x_1548_; 
if (v_isShared_1542_ == 0)
{
lean_ctor_set(v___x_1541_, 0, v___x_1546_);
v___x_1548_ = v___x_1541_;
goto v_reusejp_1547_;
}
else
{
lean_object* v_reuseFailAlloc_1549_; 
v_reuseFailAlloc_1549_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1549_, 0, v___x_1546_);
v___x_1548_ = v_reuseFailAlloc_1549_;
goto v_reusejp_1547_;
}
v_reusejp_1547_:
{
return v___x_1548_;
}
}
}
else
{
lean_del_object(v___x_1541_);
lean_del_object(v___x_1534_);
v___y_1456_ = v___y_1417_;
v___y_1457_ = v___y_1418_;
v___y_1458_ = v___y_1419_;
v___y_1459_ = v___y_1420_;
goto v___jp_1455_;
}
}
}
else
{
lean_object* v_a_1552_; lean_object* v___x_1554_; uint8_t v_isShared_1555_; uint8_t v_isSharedCheck_1559_; 
lean_del_object(v___x_1534_);
lean_dec_ref(v___x_1449_);
lean_del_object(v___x_1431_);
v_a_1552_ = lean_ctor_get(v___x_1538_, 0);
v_isSharedCheck_1559_ = !lean_is_exclusive(v___x_1538_);
if (v_isSharedCheck_1559_ == 0)
{
v___x_1554_ = v___x_1538_;
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
else
{
lean_inc(v_a_1552_);
lean_dec(v___x_1538_);
v___x_1554_ = lean_box(0);
v_isShared_1555_ = v_isSharedCheck_1559_;
goto v_resetjp_1553_;
}
v_resetjp_1553_:
{
lean_object* v___x_1557_; 
if (v_isShared_1555_ == 0)
{
v___x_1557_ = v___x_1554_;
goto v_reusejp_1556_;
}
else
{
lean_object* v_reuseFailAlloc_1558_; 
v_reuseFailAlloc_1558_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1558_, 0, v_a_1552_);
v___x_1557_ = v_reuseFailAlloc_1558_;
goto v_reusejp_1556_;
}
v_reusejp_1556_:
{
return v___x_1557_;
}
}
}
}
else
{
lean_object* v_a_1560_; lean_object* v___x_1562_; uint8_t v_isShared_1563_; uint8_t v_isSharedCheck_1567_; 
lean_del_object(v___x_1534_);
lean_dec_ref(v___x_1449_);
lean_del_object(v___x_1431_);
v_a_1560_ = lean_ctor_get(v___x_1536_, 0);
v_isSharedCheck_1567_ = !lean_is_exclusive(v___x_1536_);
if (v_isSharedCheck_1567_ == 0)
{
v___x_1562_ = v___x_1536_;
v_isShared_1563_ = v_isSharedCheck_1567_;
goto v_resetjp_1561_;
}
else
{
lean_inc(v_a_1560_);
lean_dec(v___x_1536_);
v___x_1562_ = lean_box(0);
v_isShared_1563_ = v_isSharedCheck_1567_;
goto v_resetjp_1561_;
}
v_resetjp_1561_:
{
lean_object* v___x_1565_; 
if (v_isShared_1563_ == 0)
{
v___x_1565_ = v___x_1562_;
goto v_reusejp_1564_;
}
else
{
lean_object* v_reuseFailAlloc_1566_; 
v_reuseFailAlloc_1566_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1566_, 0, v_a_1560_);
v___x_1565_ = v_reuseFailAlloc_1566_;
goto v_reusejp_1564_;
}
v_reusejp_1564_:
{
return v___x_1565_;
}
}
}
}
}
else
{
lean_dec(v_a_1529_);
v___y_1456_ = v___y_1417_;
v___y_1457_ = v___y_1418_;
v___y_1458_ = v___y_1419_;
v___y_1459_ = v___y_1420_;
goto v___jp_1455_;
}
}
else
{
lean_object* v_a_1570_; lean_object* v___x_1572_; uint8_t v_isShared_1573_; uint8_t v_isSharedCheck_1577_; 
lean_dec_ref(v___x_1449_);
lean_del_object(v___x_1431_);
v_a_1570_ = lean_ctor_get(v___x_1528_, 0);
v_isSharedCheck_1577_ = !lean_is_exclusive(v___x_1528_);
if (v_isSharedCheck_1577_ == 0)
{
v___x_1572_ = v___x_1528_;
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
else
{
lean_inc(v_a_1570_);
lean_dec(v___x_1528_);
v___x_1572_ = lean_box(0);
v_isShared_1573_ = v_isSharedCheck_1577_;
goto v_resetjp_1571_;
}
v_resetjp_1571_:
{
lean_object* v___x_1575_; 
if (v_isShared_1573_ == 0)
{
v___x_1575_ = v___x_1572_;
goto v_reusejp_1574_;
}
else
{
lean_object* v_reuseFailAlloc_1576_; 
v_reuseFailAlloc_1576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1576_, 0, v_a_1570_);
v___x_1575_ = v_reuseFailAlloc_1576_;
goto v_reusejp_1574_;
}
v_reusejp_1574_:
{
return v___x_1575_;
}
}
}
}
else
{
lean_object* v_a_1578_; lean_object* v___x_1580_; uint8_t v_isShared_1581_; uint8_t v_isSharedCheck_1585_; 
lean_dec_ref(v___x_1449_);
lean_del_object(v___x_1431_);
v_a_1578_ = lean_ctor_get(v___x_1526_, 0);
v_isSharedCheck_1585_ = !lean_is_exclusive(v___x_1526_);
if (v_isSharedCheck_1585_ == 0)
{
v___x_1580_ = v___x_1526_;
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
else
{
lean_inc(v_a_1578_);
lean_dec(v___x_1526_);
v___x_1580_ = lean_box(0);
v_isShared_1581_ = v_isSharedCheck_1585_;
goto v_resetjp_1579_;
}
v_resetjp_1579_:
{
lean_object* v___x_1583_; 
if (v_isShared_1581_ == 0)
{
v___x_1583_ = v___x_1580_;
goto v_reusejp_1582_;
}
else
{
lean_object* v_reuseFailAlloc_1584_; 
v_reuseFailAlloc_1584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1584_, 0, v_a_1578_);
v___x_1583_ = v_reuseFailAlloc_1584_;
goto v_reusejp_1582_;
}
v_reusejp_1582_:
{
return v___x_1583_;
}
}
}
v___jp_1455_:
{
lean_object* v___x_1460_; 
lean_inc(v_a_1454_);
v___x_1460_ = lean_infer_type(v_a_1454_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_);
if (lean_ptr_tag(v___x_1460_) == 0)
{
lean_object* v_a_1461_; lean_object* v___x_1462_; 
v_a_1461_ = lean_ctor_get(v___x_1460_, 0);
lean_inc(v_a_1461_);
lean_dec_ref_known(v___x_1460_, 1);
v___x_1462_ = l_Lean_Meta_matchHEq_x3f(v_a_1461_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_);
if (lean_ptr_tag(v___x_1462_) == 0)
{
lean_object* v_a_1463_; 
v_a_1463_ = lean_ctor_get(v___x_1462_, 0);
lean_inc(v_a_1463_);
lean_dec_ref_known(v___x_1462_, 1);
if (lean_obj_tag(v_a_1463_) == 1)
{
lean_object* v_val_1464_; lean_object* v_snd_1465_; lean_object* v_fst_1466_; lean_object* v___x_1468_; uint8_t v_isShared_1469_; uint8_t v_isSharedCheck_1505_; 
lean_del_object(v___x_1431_);
v_val_1464_ = lean_ctor_get(v_a_1463_, 0);
lean_inc(v_val_1464_);
lean_dec_ref_known(v_a_1463_, 1);
v_snd_1465_ = lean_ctor_get(v_val_1464_, 1);
lean_inc(v_snd_1465_);
lean_dec(v_val_1464_);
v_fst_1466_ = lean_ctor_get(v_snd_1465_, 0);
v_isSharedCheck_1505_ = !lean_is_exclusive(v_snd_1465_);
if (v_isSharedCheck_1505_ == 0)
{
lean_object* v_unused_1506_; 
v_unused_1506_ = lean_ctor_get(v_snd_1465_, 1);
lean_dec(v_unused_1506_);
v___x_1468_ = v_snd_1465_;
v_isShared_1469_ = v_isSharedCheck_1505_;
goto v_resetjp_1467_;
}
else
{
lean_inc(v_fst_1466_);
lean_dec(v_snd_1465_);
v___x_1468_ = lean_box(0);
v_isShared_1469_ = v_isSharedCheck_1505_;
goto v_resetjp_1467_;
}
v_resetjp_1467_:
{
lean_object* v___x_1470_; 
v___x_1470_ = l_Lean_Meta_mkHEqRefl(v_fst_1466_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_);
if (lean_ptr_tag(v___x_1470_) == 0)
{
lean_object* v_a_1471_; lean_object* v___x_1472_; 
v_a_1471_ = lean_ctor_get(v___x_1470_, 0);
lean_inc(v_a_1471_);
lean_dec_ref_known(v___x_1470_, 1);
lean_inc(v_a_1454_);
v___x_1472_ = l_Lean_Meta_isExprDefEq(v_a_1454_, v_a_1471_, v___y_1456_, v___y_1457_, v___y_1458_, v___y_1459_);
if (lean_ptr_tag(v___x_1472_) == 0)
{
lean_object* v_a_1473_; lean_object* v___x_1475_; uint8_t v_isShared_1476_; uint8_t v_isSharedCheck_1488_; 
v_a_1473_ = lean_ctor_get(v___x_1472_, 0);
v_isSharedCheck_1488_ = !lean_is_exclusive(v___x_1472_);
if (v_isSharedCheck_1488_ == 0)
{
v___x_1475_ = v___x_1472_;
v_isShared_1476_ = v_isSharedCheck_1488_;
goto v_resetjp_1474_;
}
else
{
lean_inc(v_a_1473_);
lean_dec(v___x_1472_);
v___x_1475_ = lean_box(0);
v_isShared_1476_ = v_isSharedCheck_1488_;
goto v_resetjp_1474_;
}
v_resetjp_1474_:
{
uint8_t v___x_1477_; 
v___x_1477_ = lean_unbox(v_a_1473_);
lean_dec(v_a_1473_);
if (v___x_1477_ == 0)
{
lean_object* v___x_1478_; lean_object* v___x_1480_; 
v___x_1478_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___closed__0));
if (v_isShared_1469_ == 0)
{
lean_ctor_set(v___x_1468_, 1, v___x_1449_);
lean_ctor_set(v___x_1468_, 0, v___x_1478_);
v___x_1480_ = v___x_1468_;
goto v_reusejp_1479_;
}
else
{
lean_object* v_reuseFailAlloc_1484_; 
v_reuseFailAlloc_1484_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1484_, 0, v___x_1478_);
lean_ctor_set(v_reuseFailAlloc_1484_, 1, v___x_1449_);
v___x_1480_ = v_reuseFailAlloc_1484_;
goto v_reusejp_1479_;
}
v_reusejp_1479_:
{
lean_object* v___x_1482_; 
if (v_isShared_1476_ == 0)
{
lean_ctor_set(v___x_1475_, 0, v___x_1480_);
v___x_1482_ = v___x_1475_;
goto v_reusejp_1481_;
}
else
{
lean_object* v_reuseFailAlloc_1483_; 
v_reuseFailAlloc_1483_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1483_, 0, v___x_1480_);
v___x_1482_ = v_reuseFailAlloc_1483_;
goto v_reusejp_1481_;
}
v_reusejp_1481_:
{
return v___x_1482_;
}
}
}
else
{
lean_object* v___x_1486_; 
lean_del_object(v___x_1475_);
if (v_isShared_1469_ == 0)
{
lean_ctor_set(v___x_1468_, 1, v___x_1449_);
lean_ctor_set(v___x_1468_, 0, v___x_1436_);
v___x_1486_ = v___x_1468_;
goto v_reusejp_1485_;
}
else
{
lean_object* v_reuseFailAlloc_1487_; 
v_reuseFailAlloc_1487_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1487_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1487_, 1, v___x_1449_);
v___x_1486_ = v_reuseFailAlloc_1487_;
goto v_reusejp_1485_;
}
v_reusejp_1485_:
{
v_a_1423_ = v___x_1486_;
goto v___jp_1422_;
}
}
}
}
else
{
lean_object* v_a_1489_; lean_object* v___x_1491_; uint8_t v_isShared_1492_; uint8_t v_isSharedCheck_1496_; 
lean_del_object(v___x_1468_);
lean_dec_ref(v___x_1449_);
v_a_1489_ = lean_ctor_get(v___x_1472_, 0);
v_isSharedCheck_1496_ = !lean_is_exclusive(v___x_1472_);
if (v_isSharedCheck_1496_ == 0)
{
v___x_1491_ = v___x_1472_;
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
else
{
lean_inc(v_a_1489_);
lean_dec(v___x_1472_);
v___x_1491_ = lean_box(0);
v_isShared_1492_ = v_isSharedCheck_1496_;
goto v_resetjp_1490_;
}
v_resetjp_1490_:
{
lean_object* v___x_1494_; 
if (v_isShared_1492_ == 0)
{
v___x_1494_ = v___x_1491_;
goto v_reusejp_1493_;
}
else
{
lean_object* v_reuseFailAlloc_1495_; 
v_reuseFailAlloc_1495_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1495_, 0, v_a_1489_);
v___x_1494_ = v_reuseFailAlloc_1495_;
goto v_reusejp_1493_;
}
v_reusejp_1493_:
{
return v___x_1494_;
}
}
}
}
else
{
lean_object* v_a_1497_; lean_object* v___x_1499_; uint8_t v_isShared_1500_; uint8_t v_isSharedCheck_1504_; 
lean_del_object(v___x_1468_);
lean_dec_ref(v___x_1449_);
v_a_1497_ = lean_ctor_get(v___x_1470_, 0);
v_isSharedCheck_1504_ = !lean_is_exclusive(v___x_1470_);
if (v_isSharedCheck_1504_ == 0)
{
v___x_1499_ = v___x_1470_;
v_isShared_1500_ = v_isSharedCheck_1504_;
goto v_resetjp_1498_;
}
else
{
lean_inc(v_a_1497_);
lean_dec(v___x_1470_);
v___x_1499_ = lean_box(0);
v_isShared_1500_ = v_isSharedCheck_1504_;
goto v_resetjp_1498_;
}
v_resetjp_1498_:
{
lean_object* v___x_1502_; 
if (v_isShared_1500_ == 0)
{
v___x_1502_ = v___x_1499_;
goto v_reusejp_1501_;
}
else
{
lean_object* v_reuseFailAlloc_1503_; 
v_reuseFailAlloc_1503_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1503_, 0, v_a_1497_);
v___x_1502_ = v_reuseFailAlloc_1503_;
goto v_reusejp_1501_;
}
v_reusejp_1501_:
{
return v___x_1502_;
}
}
}
}
}
else
{
lean_object* v___x_1508_; 
lean_dec(v_a_1463_);
if (v_isShared_1432_ == 0)
{
lean_ctor_set(v___x_1431_, 1, v___x_1449_);
lean_ctor_set(v___x_1431_, 0, v___x_1436_);
v___x_1508_ = v___x_1431_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1509_; 
v_reuseFailAlloc_1509_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1509_, 0, v___x_1436_);
lean_ctor_set(v_reuseFailAlloc_1509_, 1, v___x_1449_);
v___x_1508_ = v_reuseFailAlloc_1509_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
v_a_1423_ = v___x_1508_;
goto v___jp_1422_;
}
}
}
else
{
lean_object* v_a_1510_; lean_object* v___x_1512_; uint8_t v_isShared_1513_; uint8_t v_isSharedCheck_1517_; 
lean_dec_ref(v___x_1449_);
lean_del_object(v___x_1431_);
v_a_1510_ = lean_ctor_get(v___x_1462_, 0);
v_isSharedCheck_1517_ = !lean_is_exclusive(v___x_1462_);
if (v_isSharedCheck_1517_ == 0)
{
v___x_1512_ = v___x_1462_;
v_isShared_1513_ = v_isSharedCheck_1517_;
goto v_resetjp_1511_;
}
else
{
lean_inc(v_a_1510_);
lean_dec(v___x_1462_);
v___x_1512_ = lean_box(0);
v_isShared_1513_ = v_isSharedCheck_1517_;
goto v_resetjp_1511_;
}
v_resetjp_1511_:
{
lean_object* v___x_1515_; 
if (v_isShared_1513_ == 0)
{
v___x_1515_ = v___x_1512_;
goto v_reusejp_1514_;
}
else
{
lean_object* v_reuseFailAlloc_1516_; 
v_reuseFailAlloc_1516_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1516_, 0, v_a_1510_);
v___x_1515_ = v_reuseFailAlloc_1516_;
goto v_reusejp_1514_;
}
v_reusejp_1514_:
{
return v___x_1515_;
}
}
}
}
else
{
lean_object* v_a_1518_; lean_object* v___x_1520_; uint8_t v_isShared_1521_; uint8_t v_isSharedCheck_1525_; 
lean_dec_ref(v___x_1449_);
lean_del_object(v___x_1431_);
v_a_1518_ = lean_ctor_get(v___x_1460_, 0);
v_isSharedCheck_1525_ = !lean_is_exclusive(v___x_1460_);
if (v_isSharedCheck_1525_ == 0)
{
v___x_1520_ = v___x_1460_;
v_isShared_1521_ = v_isSharedCheck_1525_;
goto v_resetjp_1519_;
}
else
{
lean_inc(v_a_1518_);
lean_dec(v___x_1460_);
v___x_1520_ = lean_box(0);
v_isShared_1521_ = v_isSharedCheck_1525_;
goto v_resetjp_1519_;
}
v_resetjp_1519_:
{
lean_object* v___x_1523_; 
if (v_isShared_1521_ == 0)
{
v___x_1523_ = v___x_1520_;
goto v_reusejp_1522_;
}
else
{
lean_object* v_reuseFailAlloc_1524_; 
v_reuseFailAlloc_1524_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1524_, 0, v_a_1518_);
v___x_1523_ = v_reuseFailAlloc_1524_;
goto v_reusejp_1522_;
}
v_reusejp_1522_:
{
return v___x_1523_;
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
v___jp_1422_:
{
size_t v___x_1424_; size_t v___x_1425_; 
v___x_1424_ = ((size_t)1ULL);
v___x_1425_ = lean_usize_add(v_i_1415_, v___x_1424_);
v_i_1415_ = v___x_1425_;
v_b_1416_ = v_a_1423_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1___boxed(lean_object* v_as_1593_, lean_object* v_sz_1594_, lean_object* v_i_1595_, lean_object* v_b_1596_, lean_object* v___y_1597_, lean_object* v___y_1598_, lean_object* v___y_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_){
_start:
{
size_t v_sz_boxed_1602_; size_t v_i_boxed_1603_; lean_object* v_res_1604_; 
v_sz_boxed_1602_ = lean_unbox_usize(v_sz_1594_);
lean_dec(v_sz_1594_);
v_i_boxed_1603_ = lean_unbox_usize(v_i_1595_);
lean_dec(v_i_1595_);
v_res_1604_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1(v_as_1593_, v_sz_boxed_1602_, v_i_boxed_1603_, v_b_1596_, v___y_1597_, v___y_1598_, v___y_1599_, v___y_1600_);
lean_dec(v___y_1600_);
lean_dec_ref(v___y_1599_);
lean_dec(v___y_1598_);
lean_dec_ref(v___y_1597_);
lean_dec_ref(v_as_1593_);
return v_res_1604_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0(lean_object* v_type_1605_, uint8_t v___x_1606_, lean_object* v_h_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_){
_start:
{
lean_object* v___x_1613_; 
lean_inc_ref(v_type_1605_);
v___x_1613_ = l_Lean_Meta_forallMetaTelescope(v_type_1605_, v___x_1606_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
if (lean_ptr_tag(v___x_1613_) == 0)
{
lean_object* v_a_1614_; lean_object* v_fst_1615_; lean_object* v___x_1617_; uint8_t v_isShared_1618_; uint8_t v_isSharedCheck_1679_; 
v_a_1614_ = lean_ctor_get(v___x_1613_, 0);
lean_inc(v_a_1614_);
lean_dec_ref_known(v___x_1613_, 1);
v_fst_1615_ = lean_ctor_get(v_a_1614_, 0);
v_isSharedCheck_1679_ = !lean_is_exclusive(v_a_1614_);
if (v_isSharedCheck_1679_ == 0)
{
lean_object* v_unused_1680_; 
v_unused_1680_ = lean_ctor_get(v_a_1614_, 1);
lean_dec(v_unused_1680_);
v___x_1617_ = v_a_1614_;
v_isShared_1618_ = v_isSharedCheck_1679_;
goto v_resetjp_1616_;
}
else
{
lean_inc(v_fst_1615_);
lean_dec(v_a_1614_);
v___x_1617_ = lean_box(0);
v_isShared_1618_ = v_isSharedCheck_1679_;
goto v_resetjp_1616_;
}
v_resetjp_1616_:
{
lean_object* v___x_1619_; lean_object* v___x_1620_; lean_object* v___x_1621_; lean_object* v___x_1622_; lean_object* v___x_1623_; lean_object* v___x_1625_; 
v___x_1619_ = l_Lean_Meta_mkGenDiseqMask(v_type_1605_);
lean_dec_ref(v_type_1605_);
v___x_1620_ = lean_unsigned_to_nat(0u);
v___x_1621_ = lean_array_get_size(v___x_1619_);
v___x_1622_ = l_Array_toSubarray___redArg(v___x_1619_, v___x_1620_, v___x_1621_);
v___x_1623_ = lean_box(0);
if (v_isShared_1618_ == 0)
{
lean_ctor_set(v___x_1617_, 1, v___x_1622_);
lean_ctor_set(v___x_1617_, 0, v___x_1623_);
v___x_1625_ = v___x_1617_;
goto v_reusejp_1624_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v___x_1623_);
lean_ctor_set(v_reuseFailAlloc_1678_, 1, v___x_1622_);
v___x_1625_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1624_;
}
v_reusejp_1624_:
{
size_t v_sz_1626_; size_t v___x_1627_; lean_object* v___x_1628_; 
v_sz_1626_ = lean_array_size(v_fst_1615_);
v___x_1627_ = ((size_t)0ULL);
v___x_1628_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__1(v_fst_1615_, v_sz_1626_, v___x_1627_, v___x_1625_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
if (lean_ptr_tag(v___x_1628_) == 0)
{
lean_object* v_a_1629_; lean_object* v___x_1631_; uint8_t v_isShared_1632_; uint8_t v_isSharedCheck_1669_; 
v_a_1629_ = lean_ctor_get(v___x_1628_, 0);
v_isSharedCheck_1669_ = !lean_is_exclusive(v___x_1628_);
if (v_isSharedCheck_1669_ == 0)
{
v___x_1631_ = v___x_1628_;
v_isShared_1632_ = v_isSharedCheck_1669_;
goto v_resetjp_1630_;
}
else
{
lean_inc(v_a_1629_);
lean_dec(v___x_1628_);
v___x_1631_ = lean_box(0);
v_isShared_1632_ = v_isSharedCheck_1669_;
goto v_resetjp_1630_;
}
v_resetjp_1630_:
{
lean_object* v_fst_1633_; 
v_fst_1633_ = lean_ctor_get(v_a_1629_, 0);
lean_inc(v_fst_1633_);
lean_dec(v_a_1629_);
if (!lean_is_scalar(v_fst_1633_))
{
lean_object* v_val_1665_; lean_object* v___x_1667_; 
lean_dec(v_fst_1615_);
lean_dec_ref(v_h_1607_);
v_val_1665_ = lean_ctor_get(v_fst_1633_, 0);
lean_inc(v_val_1665_);
lean_dec_ref_known(v_fst_1633_, 1);
if (v_isShared_1632_ == 0)
{
lean_ctor_set(v___x_1631_, 0, v_val_1665_);
v___x_1667_ = v___x_1631_;
goto v_reusejp_1666_;
}
else
{
lean_object* v_reuseFailAlloc_1668_; 
v_reuseFailAlloc_1668_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1668_, 0, v_val_1665_);
v___x_1667_ = v_reuseFailAlloc_1668_;
goto v_reusejp_1666_;
}
v_reusejp_1666_:
{
return v___x_1667_;
}
}
else
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v_a_1636_; lean_object* v___x_1638_; uint8_t v_isShared_1639_; uint8_t v_isSharedCheck_1664_; 
lean_del_object(v___x_1631_);
v___x_1634_ = l_Lean_mkAppN(v_h_1607_, v_fst_1615_);
lean_dec(v_fst_1615_);
v___x_1635_ = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_1634_, v___y_1609_);
v_a_1636_ = lean_ctor_get(v___x_1635_, 0);
v_isSharedCheck_1664_ = !lean_is_exclusive(v___x_1635_);
if (v_isSharedCheck_1664_ == 0)
{
v___x_1638_ = v___x_1635_;
v_isShared_1639_ = v_isSharedCheck_1664_;
goto v_resetjp_1637_;
}
else
{
lean_inc(v_a_1636_);
lean_dec(v___x_1635_);
v___x_1638_ = lean_box(0);
v_isShared_1639_ = v_isSharedCheck_1664_;
goto v_resetjp_1637_;
}
v_resetjp_1637_:
{
lean_object* v___x_1640_; 
lean_inc(v_a_1636_);
v___x_1640_ = l_Lean_Meta_hasAssignableMVar(v_a_1636_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
if (lean_ptr_tag(v___x_1640_) == 0)
{
lean_object* v_a_1641_; lean_object* v___x_1643_; uint8_t v_isShared_1644_; uint8_t v_isSharedCheck_1655_; 
v_a_1641_ = lean_ctor_get(v___x_1640_, 0);
v_isSharedCheck_1655_ = !lean_is_exclusive(v___x_1640_);
if (v_isSharedCheck_1655_ == 0)
{
v___x_1643_ = v___x_1640_;
v_isShared_1644_ = v_isSharedCheck_1655_;
goto v_resetjp_1642_;
}
else
{
lean_inc(v_a_1641_);
lean_dec(v___x_1640_);
v___x_1643_ = lean_box(0);
v_isShared_1644_ = v_isSharedCheck_1655_;
goto v_resetjp_1642_;
}
v_resetjp_1642_:
{
uint8_t v___x_1645_; 
v___x_1645_ = lean_unbox(v_a_1641_);
lean_dec(v_a_1641_);
if (v___x_1645_ == 0)
{
lean_object* v___x_1647_; 
if (v_isShared_1639_ == 0)
{
lean_ctor_set_tag(v___x_1638_, 1);
v___x_1647_ = v___x_1638_;
goto v_reusejp_1646_;
}
else
{
lean_object* v_reuseFailAlloc_1651_; 
v_reuseFailAlloc_1651_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1651_, 0, v_a_1636_);
v___x_1647_ = v_reuseFailAlloc_1651_;
goto v_reusejp_1646_;
}
v_reusejp_1646_:
{
lean_object* v___x_1649_; 
if (v_isShared_1644_ == 0)
{
lean_ctor_set(v___x_1643_, 0, v___x_1647_);
v___x_1649_ = v___x_1643_;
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
else
{
lean_object* v___x_1653_; 
lean_del_object(v___x_1638_);
lean_dec(v_a_1636_);
if (v_isShared_1644_ == 0)
{
lean_ctor_set(v___x_1643_, 0, v___x_1623_);
v___x_1653_ = v___x_1643_;
goto v_reusejp_1652_;
}
else
{
lean_object* v_reuseFailAlloc_1654_; 
v_reuseFailAlloc_1654_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1654_, 0, v___x_1623_);
v___x_1653_ = v_reuseFailAlloc_1654_;
goto v_reusejp_1652_;
}
v_reusejp_1652_:
{
return v___x_1653_;
}
}
}
}
else
{
lean_object* v_a_1656_; lean_object* v___x_1658_; uint8_t v_isShared_1659_; uint8_t v_isSharedCheck_1663_; 
lean_del_object(v___x_1638_);
lean_dec(v_a_1636_);
v_a_1656_ = lean_ctor_get(v___x_1640_, 0);
v_isSharedCheck_1663_ = !lean_is_exclusive(v___x_1640_);
if (v_isSharedCheck_1663_ == 0)
{
v___x_1658_ = v___x_1640_;
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
else
{
lean_inc(v_a_1656_);
lean_dec(v___x_1640_);
v___x_1658_ = lean_box(0);
v_isShared_1659_ = v_isSharedCheck_1663_;
goto v_resetjp_1657_;
}
v_resetjp_1657_:
{
lean_object* v___x_1661_; 
if (v_isShared_1659_ == 0)
{
v___x_1661_ = v___x_1658_;
goto v_reusejp_1660_;
}
else
{
lean_object* v_reuseFailAlloc_1662_; 
v_reuseFailAlloc_1662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1662_, 0, v_a_1656_);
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
lean_object* v_a_1670_; lean_object* v___x_1672_; uint8_t v_isShared_1673_; uint8_t v_isSharedCheck_1677_; 
lean_dec(v_fst_1615_);
lean_dec_ref(v_h_1607_);
v_a_1670_ = lean_ctor_get(v___x_1628_, 0);
v_isSharedCheck_1677_ = !lean_is_exclusive(v___x_1628_);
if (v_isSharedCheck_1677_ == 0)
{
v___x_1672_ = v___x_1628_;
v_isShared_1673_ = v_isSharedCheck_1677_;
goto v_resetjp_1671_;
}
else
{
lean_inc(v_a_1670_);
lean_dec(v___x_1628_);
v___x_1672_ = lean_box(0);
v_isShared_1673_ = v_isSharedCheck_1677_;
goto v_resetjp_1671_;
}
v_resetjp_1671_:
{
lean_object* v___x_1675_; 
if (v_isShared_1673_ == 0)
{
v___x_1675_ = v___x_1672_;
goto v_reusejp_1674_;
}
else
{
lean_object* v_reuseFailAlloc_1676_; 
v_reuseFailAlloc_1676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1676_, 0, v_a_1670_);
v___x_1675_ = v_reuseFailAlloc_1676_;
goto v_reusejp_1674_;
}
v_reusejp_1674_:
{
return v___x_1675_;
}
}
}
}
}
}
else
{
lean_object* v_a_1681_; lean_object* v___x_1683_; uint8_t v_isShared_1684_; uint8_t v_isSharedCheck_1688_; 
lean_dec_ref(v_h_1607_);
lean_dec_ref(v_type_1605_);
v_a_1681_ = lean_ctor_get(v___x_1613_, 0);
v_isSharedCheck_1688_ = !lean_is_exclusive(v___x_1613_);
if (v_isSharedCheck_1688_ == 0)
{
v___x_1683_ = v___x_1613_;
v_isShared_1684_ = v_isSharedCheck_1688_;
goto v_resetjp_1682_;
}
else
{
lean_inc(v_a_1681_);
lean_dec(v___x_1613_);
v___x_1683_ = lean_box(0);
v_isShared_1684_ = v_isSharedCheck_1688_;
goto v_resetjp_1682_;
}
v_resetjp_1682_:
{
lean_object* v___x_1686_; 
if (v_isShared_1684_ == 0)
{
v___x_1686_ = v___x_1683_;
goto v_reusejp_1685_;
}
else
{
lean_object* v_reuseFailAlloc_1687_; 
v_reuseFailAlloc_1687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1687_, 0, v_a_1681_);
v___x_1686_ = v_reuseFailAlloc_1687_;
goto v_reusejp_1685_;
}
v_reusejp_1685_:
{
return v___x_1686_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0___boxed(lean_object* v_type_1689_, lean_object* v___x_1690_, lean_object* v_h_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_){
_start:
{
uint8_t v___x_4524__boxed_1697_; lean_object* v_res_1698_; 
v___x_4524__boxed_1697_ = lean_unbox(v___x_1690_);
v_res_1698_ = l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0(v_type_1689_, v___x_4524__boxed_1697_, v_h_1691_, v___y_1692_, v___y_1693_, v___y_1694_, v___y_1695_);
lean_dec(v___y_1695_);
lean_dec_ref(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec_ref(v___y_1692_);
return v_res_1698_;
}
}
static lean_object* _init_l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3(void){
_start:
{
lean_object* v___x_1702_; lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v___x_1707_; 
v___x_1702_ = ((lean_object*)(l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__2));
v___x_1703_ = lean_unsigned_to_nat(2u);
v___x_1704_ = lean_unsigned_to_nat(122u);
v___x_1705_ = ((lean_object*)(l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__1));
v___x_1706_ = ((lean_object*)(l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__0));
v___x_1707_ = l_mkPanicMessageWithDecl(v___x_1706_, v___x_1705_, v___x_1704_, v___x_1703_, v___x_1702_);
return v___x_1707_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f(lean_object* v_h_1708_, lean_object* v_type_1709_, lean_object* v_a_1710_, lean_object* v_a_1711_, lean_object* v_a_1712_, lean_object* v_a_1713_){
_start:
{
uint8_t v___x_1715_; 
v___x_1715_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v_type_1709_);
if (v___x_1715_ == 0)
{
lean_object* v___x_1716_; lean_object* v___x_1717_; 
lean_dec_ref(v_type_1709_);
lean_dec_ref(v_h_1708_);
v___x_1716_ = lean_obj_once(&l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3, &l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3_once, _init_l_Lean_Meta_mkGenDiseqFalseProof_x3f___closed__3);
v___x_1717_ = l_panic___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__0(v___x_1716_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_);
return v___x_1717_;
}
else
{
uint8_t v___x_1718_; lean_object* v___x_1719_; lean_object* v___f_1720_; uint8_t v___x_1721_; lean_object* v___x_1722_; 
v___x_1718_ = 0;
v___x_1719_ = lean_box(v___x_1718_);
v___f_1720_ = lean_alloc_closure((void*)(l_Lean_Meta_mkGenDiseqFalseProof_x3f___lam__0___boxed), 8, 3);
lean_closure_set(v___f_1720_, 0, v_type_1709_);
lean_closure_set(v___f_1720_, 1, v___x_1719_);
lean_closure_set(v___f_1720_, 2, v_h_1708_);
v___x_1721_ = 0;
v___x_1722_ = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__3___redArg(v___f_1720_, v___x_1721_, v_a_1710_, v_a_1711_, v_a_1712_, v_a_1713_);
return v___x_1722_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_mkGenDiseqFalseProof_x3f___boxed(lean_object* v_h_1723_, lean_object* v_type_1724_, lean_object* v_a_1725_, lean_object* v_a_1726_, lean_object* v_a_1727_, lean_object* v_a_1728_, lean_object* v_a_1729_){
_start:
{
lean_object* v_res_1730_; 
v_res_1730_ = l_Lean_Meta_mkGenDiseqFalseProof_x3f(v_h_1723_, v_type_1724_, v_a_1725_, v_a_1726_, v_a_1727_, v_a_1728_);
lean_dec(v_a_1728_);
lean_dec_ref(v_a_1727_);
lean_dec(v_a_1726_);
lean_dec_ref(v_a_1725_);
return v_res_1730_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_processGenDiseq(lean_object* v_mvarId_1731_, lean_object* v_localDecl_1732_, lean_object* v_a_1733_, lean_object* v_a_1734_, lean_object* v_a_1735_, lean_object* v_a_1736_){
_start:
{
lean_object* v___x_1738_; lean_object* v___x_1739_; lean_object* v___x_1740_; 
lean_inc_ref(v_localDecl_1732_);
v___x_1738_ = l_Lean_LocalDecl_toExpr(v_localDecl_1732_);
v___x_1739_ = l_Lean_LocalDecl_type(v_localDecl_1732_);
lean_dec_ref(v_localDecl_1732_);
v___x_1740_ = l_Lean_Meta_mkGenDiseqFalseProof_x3f(v___x_1738_, v___x_1739_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_);
if (lean_ptr_tag(v___x_1740_) == 0)
{
lean_object* v_a_1741_; lean_object* v___x_1743_; uint8_t v_isShared_1744_; uint8_t v_isSharedCheck_1782_; 
v_a_1741_ = lean_ctor_get(v___x_1740_, 0);
v_isSharedCheck_1782_ = !lean_is_exclusive(v___x_1740_);
if (v_isSharedCheck_1782_ == 0)
{
v___x_1743_ = v___x_1740_;
v_isShared_1744_ = v_isSharedCheck_1782_;
goto v_resetjp_1742_;
}
else
{
lean_inc(v_a_1741_);
lean_dec(v___x_1740_);
v___x_1743_ = lean_box(0);
v_isShared_1744_ = v_isSharedCheck_1782_;
goto v_resetjp_1742_;
}
v_resetjp_1742_:
{
if (lean_obj_tag(v_a_1741_) == 1)
{
lean_object* v_val_1745_; lean_object* v___x_1746_; 
lean_del_object(v___x_1743_);
v_val_1745_ = lean_ctor_get(v_a_1741_, 0);
lean_inc(v_val_1745_);
lean_dec_ref_known(v_a_1741_, 1);
lean_inc(v_mvarId_1731_);
v___x_1746_ = l_Lean_MVarId_getType(v_mvarId_1731_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_);
if (lean_ptr_tag(v___x_1746_) == 0)
{
lean_object* v_a_1747_; lean_object* v___x_1748_; 
v_a_1747_ = lean_ctor_get(v___x_1746_, 0);
lean_inc(v_a_1747_);
lean_dec_ref_known(v___x_1746_, 1);
v___x_1748_ = l_Lean_Meta_mkFalseElim(v_a_1747_, v_val_1745_, v_a_1733_, v_a_1734_, v_a_1735_, v_a_1736_);
if (lean_ptr_tag(v___x_1748_) == 0)
{
lean_object* v_a_1749_; lean_object* v___x_1750_; lean_object* v___x_1752_; uint8_t v_isShared_1753_; uint8_t v_isSharedCheck_1759_; 
v_a_1749_ = lean_ctor_get(v___x_1748_, 0);
lean_inc(v_a_1749_);
lean_dec_ref_known(v___x_1748_, 1);
v___x_1750_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1731_, v_a_1749_, v_a_1734_);
v_isSharedCheck_1759_ = !lean_is_exclusive(v___x_1750_);
if (v_isSharedCheck_1759_ == 0)
{
lean_object* v_unused_1760_; 
v_unused_1760_ = lean_ctor_get(v___x_1750_, 0);
lean_dec(v_unused_1760_);
v___x_1752_ = v___x_1750_;
v_isShared_1753_ = v_isSharedCheck_1759_;
goto v_resetjp_1751_;
}
else
{
lean_dec(v___x_1750_);
v___x_1752_ = lean_box(0);
v_isShared_1753_ = v_isSharedCheck_1759_;
goto v_resetjp_1751_;
}
v_resetjp_1751_:
{
uint8_t v___x_1754_; lean_object* v___x_1755_; lean_object* v___x_1757_; 
v___x_1754_ = 1;
v___x_1755_ = lean_box(v___x_1754_);
if (v_isShared_1753_ == 0)
{
lean_ctor_set(v___x_1752_, 0, v___x_1755_);
v___x_1757_ = v___x_1752_;
goto v_reusejp_1756_;
}
else
{
lean_object* v_reuseFailAlloc_1758_; 
v_reuseFailAlloc_1758_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1758_, 0, v___x_1755_);
v___x_1757_ = v_reuseFailAlloc_1758_;
goto v_reusejp_1756_;
}
v_reusejp_1756_:
{
return v___x_1757_;
}
}
}
else
{
lean_object* v_a_1761_; lean_object* v___x_1763_; uint8_t v_isShared_1764_; uint8_t v_isSharedCheck_1768_; 
lean_dec(v_mvarId_1731_);
v_a_1761_ = lean_ctor_get(v___x_1748_, 0);
v_isSharedCheck_1768_ = !lean_is_exclusive(v___x_1748_);
if (v_isSharedCheck_1768_ == 0)
{
v___x_1763_ = v___x_1748_;
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
else
{
lean_inc(v_a_1761_);
lean_dec(v___x_1748_);
v___x_1763_ = lean_box(0);
v_isShared_1764_ = v_isSharedCheck_1768_;
goto v_resetjp_1762_;
}
v_resetjp_1762_:
{
lean_object* v___x_1766_; 
if (v_isShared_1764_ == 0)
{
v___x_1766_ = v___x_1763_;
goto v_reusejp_1765_;
}
else
{
lean_object* v_reuseFailAlloc_1767_; 
v_reuseFailAlloc_1767_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1767_, 0, v_a_1761_);
v___x_1766_ = v_reuseFailAlloc_1767_;
goto v_reusejp_1765_;
}
v_reusejp_1765_:
{
return v___x_1766_;
}
}
}
}
else
{
lean_object* v_a_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1776_; 
lean_dec(v_val_1745_);
lean_dec(v_mvarId_1731_);
v_a_1769_ = lean_ctor_get(v___x_1746_, 0);
v_isSharedCheck_1776_ = !lean_is_exclusive(v___x_1746_);
if (v_isSharedCheck_1776_ == 0)
{
v___x_1771_ = v___x_1746_;
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_a_1769_);
lean_dec(v___x_1746_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1776_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v___x_1774_; 
if (v_isShared_1772_ == 0)
{
v___x_1774_ = v___x_1771_;
goto v_reusejp_1773_;
}
else
{
lean_object* v_reuseFailAlloc_1775_; 
v_reuseFailAlloc_1775_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1775_, 0, v_a_1769_);
v___x_1774_ = v_reuseFailAlloc_1775_;
goto v_reusejp_1773_;
}
v_reusejp_1773_:
{
return v___x_1774_;
}
}
}
}
else
{
uint8_t v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1780_; 
lean_dec(v_a_1741_);
lean_dec(v_mvarId_1731_);
v___x_1777_ = 0;
v___x_1778_ = lean_box(v___x_1777_);
if (v_isShared_1744_ == 0)
{
lean_ctor_set(v___x_1743_, 0, v___x_1778_);
v___x_1780_ = v___x_1743_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1781_; 
v_reuseFailAlloc_1781_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1781_, 0, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1781_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
return v___x_1780_;
}
}
}
}
else
{
lean_object* v_a_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1790_; 
lean_dec(v_mvarId_1731_);
v_a_1783_ = lean_ctor_get(v___x_1740_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1740_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1785_ = v___x_1740_;
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_a_1783_);
lean_dec(v___x_1740_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v___x_1788_; 
if (v_isShared_1786_ == 0)
{
v___x_1788_ = v___x_1785_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_a_1783_);
v___x_1788_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
return v___x_1788_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_processGenDiseq___boxed(lean_object* v_mvarId_1791_, lean_object* v_localDecl_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_, lean_object* v_a_1795_, lean_object* v_a_1796_, lean_object* v_a_1797_){
_start:
{
lean_object* v_res_1798_; 
v_res_1798_ = l_Lean_Meta_processGenDiseq(v_mvarId_1791_, v_localDecl_1792_, v_a_1793_, v_a_1794_, v_a_1795_, v_a_1796_);
lean_dec(v_a_1796_);
lean_dec_ref(v_a_1795_);
lean_dec(v_a_1794_);
lean_dec_ref(v_a_1793_);
return v_res_1798_;
}
}
LEAN_EXPORT uint8_t l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0(lean_object* v_x_1799_, lean_object* v_x_1800_){
_start:
{
if (!lean_is_scalar(v_x_1799_))
{
if (!lean_is_scalar(v_x_1800_))
{
lean_object* v_val_1804_; uint8_t v___x_1805_; 
v_val_1804_ = lean_ctor_get(v_x_1800_, 0);
v___x_1805_ = lean_unbox(v_val_1804_);
if (v___x_1805_ == 0)
{
lean_object* v_val_1806_; uint8_t v___x_1807_; 
v_val_1806_ = lean_ctor_get(v_x_1799_, 0);
v___x_1807_ = lean_unbox(v_val_1806_);
if (v___x_1807_ == 0)
{
uint8_t v___x_1808_; 
v___x_1808_ = 1;
return v___x_1808_;
}
else
{
uint8_t v___x_1809_; 
v___x_1809_ = lean_unbox(v_val_1804_);
return v___x_1809_;
}
}
else
{
lean_object* v_val_1810_; uint8_t v___x_1811_; 
v_val_1810_ = lean_ctor_get(v_x_1799_, 0);
v___x_1811_ = lean_unbox(v_val_1810_);
return v___x_1811_;
}
}
else
{
uint8_t v___x_1803_; 
v___x_1803_ = 0;
return v___x_1803_;
}
}
else
{
if (!lean_is_scalar(v_x_1800_))
{
uint8_t v___x_1802_; 
v___x_1802_ = 0;
return v___x_1802_;
}
else
{
uint8_t v___x_1801_; 
v___x_1801_ = 1;
return v___x_1801_;
}
}
}
}
LEAN_EXPORT lean_object* l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0___boxed(lean_object* v_x_1812_, lean_object* v_x_1813_){
_start:
{
uint8_t v_res_1814_; lean_object* v_r_1815_; 
v_res_1814_ = l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0(v_x_1812_, v_x_1813_);
lean_dec(v_x_1813_);
lean_dec(v_x_1812_);
v_r_1815_ = lean_box(v_res_1814_);
return v_r_1815_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___lam__0(lean_object* v_lhs_1819_, lean_object* v_rhs_1820_, lean_object* v_mvarId_1821_, lean_object* v_h_1822_, lean_object* v___y_1823_, lean_object* v___y_1824_, lean_object* v___y_1825_, lean_object* v___y_1826_){
_start:
{
lean_object* v___x_1828_; 
lean_inc_ref(v_rhs_1820_);
lean_inc_ref(v_lhs_1819_);
v___x_1828_ = l_Lean_Meta_floatLitValuesEq_x3f(v_lhs_1819_, v_rhs_1820_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_);
if (lean_ptr_tag(v___x_1828_) == 0)
{
lean_object* v_a_1829_; lean_object* v___x_1831_; uint8_t v_isShared_1832_; uint8_t v_isSharedCheck_1891_; 
v_a_1829_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1891_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1891_ == 0)
{
v___x_1831_ = v___x_1828_;
v_isShared_1832_ = v_isSharedCheck_1891_;
goto v_resetjp_1830_;
}
else
{
lean_inc(v_a_1829_);
lean_dec(v___x_1828_);
v___x_1831_ = lean_box(0);
v_isShared_1832_ = v_isSharedCheck_1891_;
goto v_resetjp_1830_;
}
v_resetjp_1830_:
{
uint8_t v___x_1833_; lean_object* v___x_1834_; uint8_t v___x_1835_; 
v___x_1833_ = 0;
v___x_1834_ = ((lean_object*)(l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___closed__0));
v___x_1835_ = l_instBEqOption_beq___at___00Lean_MVarId_closeIfDistinctFloatLits_spec__0(v_a_1829_, v___x_1834_);
lean_dec(v_a_1829_);
if (v___x_1835_ == 0)
{
lean_object* v___x_1836_; lean_object* v___x_1838_; 
lean_dec_ref(v_h_1822_);
lean_dec(v_mvarId_1821_);
lean_dec_ref(v_rhs_1820_);
lean_dec_ref(v_lhs_1819_);
v___x_1836_ = lean_box(v___x_1833_);
if (v_isShared_1832_ == 0)
{
lean_ctor_set(v___x_1831_, 0, v___x_1836_);
v___x_1838_ = v___x_1831_;
goto v_reusejp_1837_;
}
else
{
lean_object* v_reuseFailAlloc_1839_; 
v_reuseFailAlloc_1839_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1839_, 0, v___x_1836_);
v___x_1838_ = v_reuseFailAlloc_1839_;
goto v_reusejp_1837_;
}
v_reusejp_1837_:
{
return v___x_1838_;
}
}
else
{
lean_object* v___x_1840_; 
lean_del_object(v___x_1831_);
v___x_1840_ = l_Lean_Meta_mkEq(v_lhs_1819_, v_rhs_1820_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_);
if (lean_ptr_tag(v___x_1840_) == 0)
{
lean_object* v_a_1841_; lean_object* v___x_1842_; lean_object* v___x_1843_; 
v_a_1841_ = lean_ctor_get(v___x_1840_, 0);
lean_inc(v_a_1841_);
lean_dec_ref_known(v___x_1840_, 1);
v___x_1842_ = l_Lean_mkNot(v_a_1841_);
v___x_1843_ = l_Lean_Meta_mkDecideProof(v___x_1842_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_);
if (lean_ptr_tag(v___x_1843_) == 0)
{
lean_object* v_a_1844_; lean_object* v___x_1845_; 
v_a_1844_ = lean_ctor_get(v___x_1843_, 0);
lean_inc(v_a_1844_);
lean_dec_ref_known(v___x_1843_, 1);
lean_inc(v_mvarId_1821_);
v___x_1845_ = l_Lean_MVarId_getType(v_mvarId_1821_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_);
if (lean_ptr_tag(v___x_1845_) == 0)
{
lean_object* v_a_1846_; lean_object* v___x_1847_; 
v_a_1846_ = lean_ctor_get(v___x_1845_, 0);
lean_inc(v_a_1846_);
lean_dec_ref_known(v___x_1845_, 1);
v___x_1847_ = l_Lean_Meta_mkAbsurd(v_a_1846_, v_h_1822_, v_a_1844_, v___y_1823_, v___y_1824_, v___y_1825_, v___y_1826_);
if (lean_ptr_tag(v___x_1847_) == 0)
{
lean_object* v_a_1848_; lean_object* v___x_1849_; lean_object* v___x_1851_; uint8_t v_isShared_1852_; uint8_t v_isSharedCheck_1857_; 
v_a_1848_ = lean_ctor_get(v___x_1847_, 0);
lean_inc(v_a_1848_);
lean_dec_ref_known(v___x_1847_, 1);
v___x_1849_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_1821_, v_a_1848_, v___y_1824_);
v_isSharedCheck_1857_ = !lean_is_exclusive(v___x_1849_);
if (v_isSharedCheck_1857_ == 0)
{
lean_object* v_unused_1858_; 
v_unused_1858_ = lean_ctor_get(v___x_1849_, 0);
lean_dec(v_unused_1858_);
v___x_1851_ = v___x_1849_;
v_isShared_1852_ = v_isSharedCheck_1857_;
goto v_resetjp_1850_;
}
else
{
lean_dec(v___x_1849_);
v___x_1851_ = lean_box(0);
v_isShared_1852_ = v_isSharedCheck_1857_;
goto v_resetjp_1850_;
}
v_resetjp_1850_:
{
lean_object* v___x_1853_; lean_object* v___x_1855_; 
v___x_1853_ = lean_box(v___x_1835_);
if (v_isShared_1852_ == 0)
{
lean_ctor_set(v___x_1851_, 0, v___x_1853_);
v___x_1855_ = v___x_1851_;
goto v_reusejp_1854_;
}
else
{
lean_object* v_reuseFailAlloc_1856_; 
v_reuseFailAlloc_1856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1856_, 0, v___x_1853_);
v___x_1855_ = v_reuseFailAlloc_1856_;
goto v_reusejp_1854_;
}
v_reusejp_1854_:
{
return v___x_1855_;
}
}
}
else
{
lean_object* v_a_1859_; lean_object* v___x_1861_; uint8_t v_isShared_1862_; uint8_t v_isSharedCheck_1866_; 
lean_dec(v_mvarId_1821_);
v_a_1859_ = lean_ctor_get(v___x_1847_, 0);
v_isSharedCheck_1866_ = !lean_is_exclusive(v___x_1847_);
if (v_isSharedCheck_1866_ == 0)
{
v___x_1861_ = v___x_1847_;
v_isShared_1862_ = v_isSharedCheck_1866_;
goto v_resetjp_1860_;
}
else
{
lean_inc(v_a_1859_);
lean_dec(v___x_1847_);
v___x_1861_ = lean_box(0);
v_isShared_1862_ = v_isSharedCheck_1866_;
goto v_resetjp_1860_;
}
v_resetjp_1860_:
{
lean_object* v___x_1864_; 
if (v_isShared_1862_ == 0)
{
v___x_1864_ = v___x_1861_;
goto v_reusejp_1863_;
}
else
{
lean_object* v_reuseFailAlloc_1865_; 
v_reuseFailAlloc_1865_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1865_, 0, v_a_1859_);
v___x_1864_ = v_reuseFailAlloc_1865_;
goto v_reusejp_1863_;
}
v_reusejp_1863_:
{
return v___x_1864_;
}
}
}
}
else
{
lean_object* v_a_1867_; lean_object* v___x_1869_; uint8_t v_isShared_1870_; uint8_t v_isSharedCheck_1874_; 
lean_dec(v_a_1844_);
lean_dec_ref(v_h_1822_);
lean_dec(v_mvarId_1821_);
v_a_1867_ = lean_ctor_get(v___x_1845_, 0);
v_isSharedCheck_1874_ = !lean_is_exclusive(v___x_1845_);
if (v_isSharedCheck_1874_ == 0)
{
v___x_1869_ = v___x_1845_;
v_isShared_1870_ = v_isSharedCheck_1874_;
goto v_resetjp_1868_;
}
else
{
lean_inc(v_a_1867_);
lean_dec(v___x_1845_);
v___x_1869_ = lean_box(0);
v_isShared_1870_ = v_isSharedCheck_1874_;
goto v_resetjp_1868_;
}
v_resetjp_1868_:
{
lean_object* v___x_1872_; 
if (v_isShared_1870_ == 0)
{
v___x_1872_ = v___x_1869_;
goto v_reusejp_1871_;
}
else
{
lean_object* v_reuseFailAlloc_1873_; 
v_reuseFailAlloc_1873_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1873_, 0, v_a_1867_);
v___x_1872_ = v_reuseFailAlloc_1873_;
goto v_reusejp_1871_;
}
v_reusejp_1871_:
{
return v___x_1872_;
}
}
}
}
else
{
lean_object* v_a_1875_; lean_object* v___x_1877_; uint8_t v_isShared_1878_; uint8_t v_isSharedCheck_1882_; 
lean_dec_ref(v_h_1822_);
lean_dec(v_mvarId_1821_);
v_a_1875_ = lean_ctor_get(v___x_1843_, 0);
v_isSharedCheck_1882_ = !lean_is_exclusive(v___x_1843_);
if (v_isSharedCheck_1882_ == 0)
{
v___x_1877_ = v___x_1843_;
v_isShared_1878_ = v_isSharedCheck_1882_;
goto v_resetjp_1876_;
}
else
{
lean_inc(v_a_1875_);
lean_dec(v___x_1843_);
v___x_1877_ = lean_box(0);
v_isShared_1878_ = v_isSharedCheck_1882_;
goto v_resetjp_1876_;
}
v_resetjp_1876_:
{
lean_object* v___x_1880_; 
if (v_isShared_1878_ == 0)
{
v___x_1880_ = v___x_1877_;
goto v_reusejp_1879_;
}
else
{
lean_object* v_reuseFailAlloc_1881_; 
v_reuseFailAlloc_1881_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1881_, 0, v_a_1875_);
v___x_1880_ = v_reuseFailAlloc_1881_;
goto v_reusejp_1879_;
}
v_reusejp_1879_:
{
return v___x_1880_;
}
}
}
}
else
{
lean_object* v_a_1883_; lean_object* v___x_1885_; uint8_t v_isShared_1886_; uint8_t v_isSharedCheck_1890_; 
lean_dec_ref(v_h_1822_);
lean_dec(v_mvarId_1821_);
v_a_1883_ = lean_ctor_get(v___x_1840_, 0);
v_isSharedCheck_1890_ = !lean_is_exclusive(v___x_1840_);
if (v_isSharedCheck_1890_ == 0)
{
v___x_1885_ = v___x_1840_;
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
else
{
lean_inc(v_a_1883_);
lean_dec(v___x_1840_);
v___x_1885_ = lean_box(0);
v_isShared_1886_ = v_isSharedCheck_1890_;
goto v_resetjp_1884_;
}
v_resetjp_1884_:
{
lean_object* v___x_1888_; 
if (v_isShared_1886_ == 0)
{
v___x_1888_ = v___x_1885_;
goto v_reusejp_1887_;
}
else
{
lean_object* v_reuseFailAlloc_1889_; 
v_reuseFailAlloc_1889_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1889_, 0, v_a_1883_);
v___x_1888_ = v_reuseFailAlloc_1889_;
goto v_reusejp_1887_;
}
v_reusejp_1887_:
{
return v___x_1888_;
}
}
}
}
}
}
else
{
lean_object* v_a_1892_; lean_object* v___x_1894_; uint8_t v_isShared_1895_; uint8_t v_isSharedCheck_1899_; 
lean_dec_ref(v_h_1822_);
lean_dec(v_mvarId_1821_);
lean_dec_ref(v_rhs_1820_);
lean_dec_ref(v_lhs_1819_);
v_a_1892_ = lean_ctor_get(v___x_1828_, 0);
v_isSharedCheck_1899_ = !lean_is_exclusive(v___x_1828_);
if (v_isSharedCheck_1899_ == 0)
{
v___x_1894_ = v___x_1828_;
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
else
{
lean_inc(v_a_1892_);
lean_dec(v___x_1828_);
v___x_1894_ = lean_box(0);
v_isShared_1895_ = v_isSharedCheck_1899_;
goto v_resetjp_1893_;
}
v_resetjp_1893_:
{
lean_object* v___x_1897_; 
if (v_isShared_1895_ == 0)
{
v___x_1897_ = v___x_1894_;
goto v_reusejp_1896_;
}
else
{
lean_object* v_reuseFailAlloc_1898_; 
v_reuseFailAlloc_1898_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1898_, 0, v_a_1892_);
v___x_1897_ = v_reuseFailAlloc_1898_;
goto v_reusejp_1896_;
}
v_reusejp_1896_:
{
return v___x_1897_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___boxed(lean_object* v_lhs_1900_, lean_object* v_rhs_1901_, lean_object* v_mvarId_1902_, lean_object* v_h_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_, lean_object* v___y_1907_, lean_object* v___y_1908_){
_start:
{
lean_object* v_res_1909_; 
v_res_1909_ = l_Lean_MVarId_closeIfDistinctFloatLits___lam__0(v_lhs_1900_, v_rhs_1901_, v_mvarId_1902_, v_h_1903_, v___y_1904_, v___y_1905_, v___y_1906_, v___y_1907_);
lean_dec(v___y_1907_);
lean_dec_ref(v___y_1906_);
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
return v_res_1909_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits(lean_object* v_mvarId_1910_, lean_object* v_h_1911_, lean_object* v_lhs_1912_, lean_object* v_rhs_1913_, lean_object* v_a_1914_, lean_object* v_a_1915_, lean_object* v_a_1916_, lean_object* v_a_1917_){
_start:
{
lean_object* v___f_1919_; lean_object* v___x_1920_; 
lean_inc(v_mvarId_1910_);
v___f_1919_ = lean_alloc_closure((void*)(l_Lean_MVarId_closeIfDistinctFloatLits___lam__0___boxed), 9, 4);
lean_closure_set(v___f_1919_, 0, v_lhs_1912_);
lean_closure_set(v___f_1919_, 1, v_rhs_1913_);
lean_closure_set(v___f_1919_, 2, v_mvarId_1910_);
lean_closure_set(v___f_1919_, 3, v_h_1911_);
v___x_1920_ = l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_1910_, v___f_1919_, v_a_1914_, v_a_1915_, v_a_1916_, v_a_1917_);
return v___x_1920_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_closeIfDistinctFloatLits___boxed(lean_object* v_mvarId_1921_, lean_object* v_h_1922_, lean_object* v_lhs_1923_, lean_object* v_rhs_1924_, lean_object* v_a_1925_, lean_object* v_a_1926_, lean_object* v_a_1927_, lean_object* v_a_1928_, lean_object* v_a_1929_){
_start:
{
lean_object* v_res_1930_; 
v_res_1930_ = l_Lean_MVarId_closeIfDistinctFloatLits(v_mvarId_1921_, v_h_1922_, v_lhs_1923_, v_rhs_1924_, v_a_1925_, v_a_1926_, v_a_1927_, v_a_1928_);
lean_dec(v_a_1928_);
lean_dec_ref(v_a_1927_);
lean_dec(v_a_1926_);
lean_dec_ref(v_a_1925_);
return v_res_1930_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(lean_object* v_msg_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_){
_start:
{
lean_object* v_ref_1937_; lean_object* v___x_1938_; lean_object* v_a_1939_; lean_object* v___x_1941_; uint8_t v_isShared_1942_; uint8_t v_isSharedCheck_1947_; 
v_ref_1937_ = lean_ctor_get(v___y_1934_, 2);
v___x_1938_ = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00Lean_Meta_ElimEmptyInductive_elim_spec__3_spec__3(v_msg_1931_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
v_a_1939_ = lean_ctor_get(v___x_1938_, 0);
v_isSharedCheck_1947_ = !lean_is_exclusive(v___x_1938_);
if (v_isSharedCheck_1947_ == 0)
{
v___x_1941_ = v___x_1938_;
v_isShared_1942_ = v_isSharedCheck_1947_;
goto v_resetjp_1940_;
}
else
{
lean_inc(v_a_1939_);
lean_dec(v___x_1938_);
v___x_1941_ = lean_box(0);
v_isShared_1942_ = v_isSharedCheck_1947_;
goto v_resetjp_1940_;
}
v_resetjp_1940_:
{
lean_object* v___x_1943_; lean_object* v___x_1945_; 
lean_inc(v_ref_1937_);
v___x_1943_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1943_, 0, v_ref_1937_);
lean_ctor_set(v___x_1943_, 1, v_a_1939_);
if (v_isShared_1942_ == 0)
{
lean_ctor_set_tag(v___x_1941_, 1);
lean_ctor_set(v___x_1941_, 0, v___x_1943_);
v___x_1945_ = v___x_1941_;
goto v_reusejp_1944_;
}
else
{
lean_object* v_reuseFailAlloc_1946_; 
v_reuseFailAlloc_1946_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1946_, 0, v___x_1943_);
v___x_1945_ = v_reuseFailAlloc_1946_;
goto v_reusejp_1944_;
}
v_reusejp_1944_:
{
return v___x_1945_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg___boxed(lean_object* v_msg_1948_, lean_object* v___y_1949_, lean_object* v___y_1950_, lean_object* v___y_1951_, lean_object* v___y_1952_, lean_object* v___y_1953_){
_start:
{
lean_object* v_res_1954_; 
v_res_1954_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(v_msg_1948_, v___y_1949_, v___y_1950_, v___y_1951_, v___y_1952_);
lean_dec(v___y_1952_);
lean_dec_ref(v___y_1951_);
lean_dec(v___y_1950_);
lean_dec_ref(v___y_1949_);
return v_res_1954_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(lean_object* v_ref_1955_, lean_object* v_msg_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_){
_start:
{
lean_object* v_toCold_1962_; lean_object* v_currRecDepth_1963_; lean_object* v_ref_1964_; uint16_t v_optionFlags_1965_; uint8_t v_suppressElabErrors_1966_; uint8_t v_checkDeprecated_1967_; uint8_t v_isRecordingDeps_1968_; lean_object* v_ref_1969_; lean_object* v___x_1970_; lean_object* v___x_1971_; 
v_toCold_1962_ = lean_ctor_get(v___y_1959_, 0);
v_currRecDepth_1963_ = lean_ctor_get(v___y_1959_, 1);
v_ref_1964_ = lean_ctor_get(v___y_1959_, 2);
v_optionFlags_1965_ = lean_ctor_get_uint16(v___y_1959_, sizeof(void*)*3);
v_suppressElabErrors_1966_ = lean_ctor_get_uint8(v___y_1959_, sizeof(void*)*3 + 2);
v_checkDeprecated_1967_ = lean_ctor_get_uint8(v___y_1959_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1968_ = lean_ctor_get_uint8(v___y_1959_, sizeof(void*)*3 + 4);
v_ref_1969_ = l_Lean_replaceRef(v_ref_1955_, v_ref_1964_);
lean_inc(v_currRecDepth_1963_);
lean_inc_ref(v_toCold_1962_);
v___x_1970_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1970_, 0, v_toCold_1962_);
lean_ctor_set(v___x_1970_, 1, v_currRecDepth_1963_);
lean_ctor_set(v___x_1970_, 2, v_ref_1969_);
lean_ctor_set_uint16(v___x_1970_, sizeof(void*)*3, v_optionFlags_1965_);
lean_ctor_set_uint8(v___x_1970_, sizeof(void*)*3 + 2, v_suppressElabErrors_1966_);
lean_ctor_set_uint8(v___x_1970_, sizeof(void*)*3 + 3, v_checkDeprecated_1967_);
lean_ctor_set_uint8(v___x_1970_, sizeof(void*)*3 + 4, v_isRecordingDeps_1968_);
v___x_1971_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(v_msg_1956_, v___y_1957_, v___y_1958_, v___x_1970_, v___y_1960_);
lean_dec_ref_known(v___x_1970_, 3);
return v___x_1971_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg___boxed(lean_object* v_ref_1972_, lean_object* v_msg_1973_, lean_object* v___y_1974_, lean_object* v___y_1975_, lean_object* v___y_1976_, lean_object* v___y_1977_, lean_object* v___y_1978_){
_start:
{
lean_object* v_res_1979_; 
v_res_1979_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(v_ref_1972_, v_msg_1973_, v___y_1974_, v___y_1975_, v___y_1976_, v___y_1977_);
lean_dec(v___y_1977_);
lean_dec_ref(v___y_1976_);
lean_dec(v___y_1975_);
lean_dec_ref(v___y_1974_);
lean_dec(v_ref_1972_);
return v_res_1979_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0(void){
_start:
{
lean_object* v___x_1980_; 
v___x_1980_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1980_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1(void){
_start:
{
lean_object* v___x_1981_; lean_object* v___x_1982_; 
v___x_1981_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__0);
v___x_1982_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1982_, 0, v___x_1981_);
return v___x_1982_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2(void){
_start:
{
lean_object* v___x_1983_; lean_object* v___x_1984_; lean_object* v___x_1985_; 
v___x_1983_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1);
v___x_1984_ = lean_unsigned_to_nat(0u);
v___x_1985_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1985_, 0, v___x_1984_);
lean_ctor_set(v___x_1985_, 1, v___x_1984_);
lean_ctor_set(v___x_1985_, 2, v___x_1984_);
lean_ctor_set(v___x_1985_, 3, v___x_1984_);
lean_ctor_set(v___x_1985_, 4, v___x_1983_);
lean_ctor_set(v___x_1985_, 5, v___x_1983_);
lean_ctor_set(v___x_1985_, 6, v___x_1983_);
lean_ctor_set(v___x_1985_, 7, v___x_1983_);
lean_ctor_set(v___x_1985_, 8, v___x_1983_);
lean_ctor_set(v___x_1985_, 9, v___x_1983_);
lean_ctor_set(v___x_1985_, 10, v___x_1983_);
return v___x_1985_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3(void){
_start:
{
lean_object* v___x_1986_; lean_object* v___x_1987_; lean_object* v___x_1988_; 
v___x_1986_ = lean_unsigned_to_nat(32u);
v___x_1987_ = lean_mk_empty_array_with_capacity(v___x_1986_);
v___x_1988_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1988_, 0, v___x_1987_);
return v___x_1988_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4(void){
_start:
{
size_t v___x_1989_; lean_object* v___x_1990_; lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1994_; 
v___x_1989_ = ((size_t)5ULL);
v___x_1990_ = lean_unsigned_to_nat(0u);
v___x_1991_ = lean_unsigned_to_nat(32u);
v___x_1992_ = lean_mk_empty_array_with_capacity(v___x_1991_);
v___x_1993_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__3);
v___x_1994_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1994_, 0, v___x_1993_);
lean_ctor_set(v___x_1994_, 1, v___x_1992_);
lean_ctor_set(v___x_1994_, 2, v___x_1990_);
lean_ctor_set(v___x_1994_, 3, v___x_1990_);
lean_ctor_set_usize(v___x_1994_, 4, v___x_1989_);
return v___x_1994_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5(void){
_start:
{
lean_object* v___x_1995_; lean_object* v___x_1996_; lean_object* v___x_1997_; lean_object* v___x_1998_; 
v___x_1995_ = lean_box(1);
v___x_1996_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__4);
v___x_1997_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__1);
v___x_1998_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1998_, 0, v___x_1997_);
lean_ctor_set(v___x_1998_, 1, v___x_1996_);
lean_ctor_set(v___x_1998_, 2, v___x_1995_);
return v___x_1998_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7(void){
_start:
{
lean_object* v___x_2000_; lean_object* v___x_2001_; 
v___x_2000_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__6));
v___x_2001_ = l_Lean_stringToMessageData(v___x_2000_);
return v___x_2001_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9(void){
_start:
{
lean_object* v___x_2003_; lean_object* v___x_2004_; 
v___x_2003_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__8));
v___x_2004_ = l_Lean_stringToMessageData(v___x_2003_);
return v___x_2004_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11(void){
_start:
{
lean_object* v___x_2006_; lean_object* v___x_2007_; 
v___x_2006_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__10));
v___x_2007_ = l_Lean_stringToMessageData(v___x_2006_);
return v___x_2007_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13(void){
_start:
{
lean_object* v___x_2009_; lean_object* v___x_2010_; 
v___x_2009_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__12));
v___x_2010_ = l_Lean_stringToMessageData(v___x_2009_);
return v___x_2010_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15(void){
_start:
{
lean_object* v___x_2012_; lean_object* v___x_2013_; 
v___x_2012_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__14));
v___x_2013_ = l_Lean_stringToMessageData(v___x_2012_);
return v___x_2013_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17(void){
_start:
{
lean_object* v___x_2015_; lean_object* v___x_2016_; 
v___x_2015_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__16));
v___x_2016_ = l_Lean_stringToMessageData(v___x_2015_);
return v___x_2016_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19(void){
_start:
{
lean_object* v___x_2018_; lean_object* v___x_2019_; 
v___x_2018_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__18));
v___x_2019_ = l_Lean_stringToMessageData(v___x_2018_);
return v___x_2019_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21(void){
_start:
{
lean_object* v___x_2021_; lean_object* v___x_2022_; 
v___x_2021_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__20));
v___x_2022_ = l_Lean_stringToMessageData(v___x_2021_);
return v___x_2022_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23(void){
_start:
{
lean_object* v___x_2024_; lean_object* v___x_2025_; 
v___x_2024_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__22));
v___x_2025_ = l_Lean_stringToMessageData(v___x_2024_);
return v___x_2025_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25(void){
_start:
{
lean_object* v___x_2027_; lean_object* v___x_2028_; 
v___x_2027_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__24));
v___x_2028_ = l_Lean_stringToMessageData(v___x_2027_);
return v___x_2028_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27(void){
_start:
{
lean_object* v___x_2030_; lean_object* v___x_2031_; 
v___x_2030_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__26));
v___x_2031_ = l_Lean_stringToMessageData(v___x_2030_);
return v___x_2031_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(lean_object* v_msg_2032_, lean_object* v_declHint_2033_, lean_object* v___y_2034_){
_start:
{
lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v_env_2038_; uint8_t v___x_2039_; 
v___x_2036_ = lean_box(0);
v___x_2037_ = lean_st_ref_get(v___y_2034_);
v_env_2038_ = lean_ctor_get(v___x_2037_, 0);
lean_inc_ref(v_env_2038_);
lean_dec(v___x_2037_);
v___x_2039_ = l_Lean_Name_isAnonymous(v_declHint_2033_);
if (v___x_2039_ == 0)
{
uint8_t v_isExporting_2040_; 
v_isExporting_2040_ = lean_ctor_get_uint8(v_env_2038_, sizeof(void*)*13);
if (v_isExporting_2040_ == 0)
{
lean_object* v___x_2041_; 
lean_dec_ref(v_env_2038_);
lean_dec(v_declHint_2033_);
v___x_2041_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2041_, 0, v_msg_2032_);
return v___x_2041_;
}
else
{
lean_object* v___x_2042_; uint8_t v___x_2043_; 
lean_inc_ref(v_env_2038_);
v___x_2042_ = l_Lean_Environment_setExporting(v_env_2038_, v___x_2039_);
v___x_2043_ = l_Lean_Environment_contains(v___x_2042_, v_declHint_2033_, v_isExporting_2040_);
if (v___x_2043_ == 0)
{
lean_object* v___x_2044_; 
lean_dec_ref(v___x_2042_);
lean_dec_ref(v_env_2038_);
lean_dec(v_declHint_2033_);
v___x_2044_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2044_, 0, v_msg_2032_);
return v___x_2044_;
}
else
{
lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v_c_2050_; lean_object* v___x_2051_; 
v___x_2045_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__2);
v___x_2046_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__5);
v___x_2047_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2042_);
v___x_2048_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2048_, 0, v___x_2042_);
lean_ctor_set(v___x_2048_, 1, v___x_2045_);
lean_ctor_set(v___x_2048_, 2, v___x_2046_);
lean_ctor_set(v___x_2048_, 3, v___x_2047_);
lean_inc(v_declHint_2033_);
v___x_2049_ = l_Lean_MessageData_ofConstName(v_declHint_2033_, v___x_2039_);
v_c_2050_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_c_2050_, 0, v___x_2048_);
lean_ctor_set(v_c_2050_, 1, v___x_2049_);
v___x_2051_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2042_, v_declHint_2033_);
lean_dec_ref(v___x_2042_);
if (!lean_is_scalar(v___x_2051_))
{
lean_object* v_val_2059_; lean_object* v___x_2061_; uint8_t v_isShared_2062_; uint8_t v_isSharedCheck_2112_; 
v_val_2059_ = lean_ctor_get(v___x_2051_, 0);
v_isSharedCheck_2112_ = !lean_is_exclusive(v___x_2051_);
if (v_isSharedCheck_2112_ == 0)
{
v___x_2061_ = v___x_2051_;
v_isShared_2062_ = v_isSharedCheck_2112_;
goto v_resetjp_2060_;
}
else
{
lean_inc(v_val_2059_);
lean_dec(v___x_2051_);
v___x_2061_ = lean_box(0);
v_isShared_2062_ = v_isSharedCheck_2112_;
goto v_resetjp_2060_;
}
v_resetjp_2060_:
{
lean_object* v___x_2063_; lean_object* v_modules_2064_; lean_object* v_moduleNames_2065_; lean_object* v_mod_2066_; uint8_t v___x_2081_; 
v___x_2063_ = l_Lean_Environment_header(v_env_2038_);
lean_dec_ref(v_env_2038_);
v_modules_2064_ = lean_ctor_get(v___x_2063_, 3);
lean_inc_ref(v_modules_2064_);
v_moduleNames_2065_ = lean_ctor_get(v___x_2063_, 4);
lean_inc_ref(v_moduleNames_2065_);
lean_dec_ref(v___x_2063_);
v_mod_2066_ = lean_array_get(v___x_2036_, v_moduleNames_2065_, v_val_2059_);
lean_dec_ref(v_moduleNames_2065_);
v___x_2081_ = l_Lean_isPrivateName(v_declHint_2033_);
lean_dec(v_declHint_2033_);
if (v___x_2081_ == 0)
{
lean_object* v___x_2082_; uint8_t v___x_2083_; 
v___x_2082_ = lean_array_get_size(v_modules_2064_);
v___x_2083_ = lean_nat_dec_lt(v_val_2059_, v___x_2082_);
if (v___x_2083_ == 0)
{
lean_dec_ref(v_modules_2064_);
lean_dec(v_val_2059_);
goto v___jp_2067_;
}
else
{
lean_object* v___x_2084_; lean_object* v_toImport_2085_; uint8_t v_isExported_2086_; 
v___x_2084_ = lean_array_fget(v_modules_2064_, v_val_2059_);
lean_dec(v_val_2059_);
lean_dec_ref(v_modules_2064_);
v_toImport_2085_ = lean_ctor_get(v___x_2084_, 0);
lean_inc_ref(v_toImport_2085_);
lean_dec(v___x_2084_);
v_isExported_2086_ = lean_ctor_get_uint8(v_toImport_2085_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2085_);
if (v_isExported_2086_ == 0)
{
goto v___jp_2067_;
}
else
{
lean_object* v___x_2087_; lean_object* v___x_2088_; lean_object* v___x_2089_; lean_object* v___x_2090_; lean_object* v___x_2091_; lean_object* v___x_2092_; lean_object* v___x_2093_; lean_object* v___x_2094_; lean_object* v___x_2095_; lean_object* v___x_2096_; lean_object* v___x_2097_; lean_object* v___x_2098_; lean_object* v___x_2099_; lean_object* v___x_2100_; 
lean_del_object(v___x_2061_);
v___x_2087_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__17);
v___x_2088_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2088_, 0, v___x_2087_);
lean_ctor_set(v___x_2088_, 1, v_c_2050_);
v___x_2089_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__19);
v___x_2090_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2090_, 0, v___x_2088_);
lean_ctor_set(v___x_2090_, 1, v___x_2089_);
v___x_2091_ = l_Lean_MessageData_ofName(v_mod_2066_);
lean_inc_ref(v___x_2091_);
v___x_2092_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2092_, 0, v___x_2090_);
lean_ctor_set(v___x_2092_, 1, v___x_2091_);
v___x_2093_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__21);
v___x_2094_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2094_, 0, v___x_2092_);
lean_ctor_set(v___x_2094_, 1, v___x_2093_);
v___x_2095_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2095_, 0, v___x_2094_);
lean_ctor_set(v___x_2095_, 1, v___x_2091_);
v___x_2096_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__23);
v___x_2097_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2097_, 0, v___x_2095_);
lean_ctor_set(v___x_2097_, 1, v___x_2096_);
v___x_2098_ = l_Lean_MessageData_note(v___x_2097_);
v___x_2099_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2099_, 0, v_msg_2032_);
lean_ctor_set(v___x_2099_, 1, v___x_2098_);
v___x_2100_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2100_, 0, v___x_2099_);
return v___x_2100_;
}
}
}
else
{
lean_object* v___x_2101_; lean_object* v___x_2102_; lean_object* v___x_2103_; lean_object* v___x_2104_; lean_object* v___x_2105_; lean_object* v___x_2106_; lean_object* v___x_2107_; lean_object* v___x_2108_; lean_object* v___x_2109_; lean_object* v___x_2110_; lean_object* v___x_2111_; 
lean_dec_ref(v_modules_2064_);
lean_del_object(v___x_2061_);
lean_dec(v_val_2059_);
v___x_2101_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7);
v___x_2102_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2102_, 0, v___x_2101_);
lean_ctor_set(v___x_2102_, 1, v_c_2050_);
v___x_2103_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__25);
v___x_2104_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2104_, 0, v___x_2102_);
lean_ctor_set(v___x_2104_, 1, v___x_2103_);
v___x_2105_ = l_Lean_MessageData_ofName(v_mod_2066_);
v___x_2106_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2106_, 0, v___x_2104_);
lean_ctor_set(v___x_2106_, 1, v___x_2105_);
v___x_2107_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__27);
v___x_2108_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2108_, 0, v___x_2106_);
lean_ctor_set(v___x_2108_, 1, v___x_2107_);
v___x_2109_ = l_Lean_MessageData_note(v___x_2108_);
v___x_2110_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2110_, 0, v_msg_2032_);
lean_ctor_set(v___x_2110_, 1, v___x_2109_);
v___x_2111_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2111_, 0, v___x_2110_);
return v___x_2111_;
}
v___jp_2067_:
{
lean_object* v___x_2068_; lean_object* v___x_2069_; lean_object* v___x_2070_; lean_object* v___x_2071_; lean_object* v___x_2072_; lean_object* v___x_2073_; lean_object* v___x_2074_; lean_object* v___x_2075_; lean_object* v___x_2076_; lean_object* v___x_2077_; lean_object* v___x_2079_; 
v___x_2068_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__11);
v___x_2069_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2069_, 0, v___x_2068_);
lean_ctor_set(v___x_2069_, 1, v_c_2050_);
v___x_2070_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__13);
v___x_2071_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2071_, 0, v___x_2069_);
lean_ctor_set(v___x_2071_, 1, v___x_2070_);
v___x_2072_ = l_Lean_MessageData_ofName(v_mod_2066_);
v___x_2073_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2073_, 0, v___x_2071_);
lean_ctor_set(v___x_2073_, 1, v___x_2072_);
v___x_2074_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__15);
v___x_2075_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2075_, 0, v___x_2073_);
lean_ctor_set(v___x_2075_, 1, v___x_2074_);
v___x_2076_ = l_Lean_MessageData_note(v___x_2075_);
v___x_2077_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2077_, 0, v_msg_2032_);
lean_ctor_set(v___x_2077_, 1, v___x_2076_);
if (v_isShared_2062_ == 0)
{
lean_ctor_set_tag(v___x_2061_, 0);
lean_ctor_set(v___x_2061_, 0, v___x_2077_);
v___x_2079_ = v___x_2061_;
goto v_reusejp_2078_;
}
else
{
lean_object* v_reuseFailAlloc_2080_; 
v_reuseFailAlloc_2080_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2080_, 0, v___x_2077_);
v___x_2079_ = v_reuseFailAlloc_2080_;
goto v_reusejp_2078_;
}
v_reusejp_2078_:
{
return v___x_2079_;
}
}
}
}
else
{
lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___x_2056_; lean_object* v___x_2057_; lean_object* v___x_2058_; 
lean_dec_ref(v_env_2038_);
lean_dec(v_declHint_2033_);
v___x_2052_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__7);
v___x_2053_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2052_);
lean_ctor_set(v___x_2053_, 1, v_c_2050_);
v___x_2054_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___closed__9);
v___x_2055_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2053_);
lean_ctor_set(v___x_2055_, 1, v___x_2054_);
v___x_2056_ = l_Lean_MessageData_note(v___x_2055_);
v___x_2057_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2057_, 0, v_msg_2032_);
lean_ctor_set(v___x_2057_, 1, v___x_2056_);
v___x_2058_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2058_, 0, v___x_2057_);
return v___x_2058_;
}
}
}
}
else
{
lean_object* v___x_2113_; 
lean_dec_ref(v_env_2038_);
lean_dec(v_declHint_2033_);
v___x_2113_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2113_, 0, v_msg_2032_);
return v___x_2113_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg___boxed(lean_object* v_msg_2114_, lean_object* v_declHint_2115_, lean_object* v___y_2116_, lean_object* v___y_2117_){
_start:
{
lean_object* v_res_2118_; 
v_res_2118_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(v_msg_2114_, v_declHint_2115_, v___y_2116_);
lean_dec(v___y_2116_);
return v_res_2118_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10(lean_object* v_msg_2119_, lean_object* v_declHint_2120_, lean_object* v___y_2121_, lean_object* v___y_2122_, lean_object* v___y_2123_, lean_object* v___y_2124_){
_start:
{
lean_object* v___x_2126_; lean_object* v_a_2127_; lean_object* v___x_2129_; uint8_t v_isShared_2130_; uint8_t v_isSharedCheck_2136_; 
v___x_2126_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(v_msg_2119_, v_declHint_2120_, v___y_2124_);
v_a_2127_ = lean_ctor_get(v___x_2126_, 0);
v_isSharedCheck_2136_ = !lean_is_exclusive(v___x_2126_);
if (v_isSharedCheck_2136_ == 0)
{
v___x_2129_ = v___x_2126_;
v_isShared_2130_ = v_isSharedCheck_2136_;
goto v_resetjp_2128_;
}
else
{
lean_inc(v_a_2127_);
lean_dec(v___x_2126_);
v___x_2129_ = lean_box(0);
v_isShared_2130_ = v_isSharedCheck_2136_;
goto v_resetjp_2128_;
}
v_resetjp_2128_:
{
lean_object* v___x_2131_; lean_object* v___x_2132_; lean_object* v___x_2134_; 
v___x_2131_ = l_Lean_unknownIdentifierMessageTag;
v___x_2132_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2132_, 0, v___x_2131_);
lean_ctor_set(v___x_2132_, 1, v_a_2127_);
if (v_isShared_2130_ == 0)
{
lean_ctor_set(v___x_2129_, 0, v___x_2132_);
v___x_2134_ = v___x_2129_;
goto v_reusejp_2133_;
}
else
{
lean_object* v_reuseFailAlloc_2135_; 
v_reuseFailAlloc_2135_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2135_, 0, v___x_2132_);
v___x_2134_ = v_reuseFailAlloc_2135_;
goto v_reusejp_2133_;
}
v_reusejp_2133_:
{
return v___x_2134_;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10___boxed(lean_object* v_msg_2137_, lean_object* v_declHint_2138_, lean_object* v___y_2139_, lean_object* v___y_2140_, lean_object* v___y_2141_, lean_object* v___y_2142_, lean_object* v___y_2143_){
_start:
{
lean_object* v_res_2144_; 
v_res_2144_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10(v_msg_2137_, v_declHint_2138_, v___y_2139_, v___y_2140_, v___y_2141_, v___y_2142_);
lean_dec(v___y_2142_);
lean_dec_ref(v___y_2141_);
lean_dec(v___y_2140_);
lean_dec_ref(v___y_2139_);
return v_res_2144_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(lean_object* v_ref_2145_, lean_object* v_msg_2146_, lean_object* v_declHint_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_){
_start:
{
lean_object* v___x_2153_; lean_object* v_a_2154_; lean_object* v___x_2155_; 
v___x_2153_ = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10(v_msg_2146_, v_declHint_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_);
v_a_2154_ = lean_ctor_get(v___x_2153_, 0);
lean_inc(v_a_2154_);
lean_dec_ref(v___x_2153_);
v___x_2155_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(v_ref_2145_, v_a_2154_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_);
return v___x_2155_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_ref_2156_, lean_object* v_msg_2157_, lean_object* v_declHint_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_){
_start:
{
lean_object* v_res_2164_; 
v_res_2164_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_2156_, v_msg_2157_, v_declHint_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_);
lean_dec(v___y_2162_);
lean_dec_ref(v___y_2161_);
lean_dec(v___y_2160_);
lean_dec_ref(v___y_2159_);
lean_dec(v_ref_2156_);
return v_res_2164_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1(void){
_start:
{
lean_object* v___x_2166_; lean_object* v___x_2167_; 
v___x_2166_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__0));
v___x_2167_ = l_Lean_stringToMessageData(v___x_2166_);
return v___x_2167_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3(void){
_start:
{
lean_object* v___x_2169_; lean_object* v___x_2170_; 
v___x_2169_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__2));
v___x_2170_ = l_Lean_stringToMessageData(v___x_2169_);
return v___x_2170_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(lean_object* v_ref_2171_, lean_object* v_constName_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_){
_start:
{
lean_object* v___x_2178_; uint8_t v___x_2179_; lean_object* v___x_2180_; lean_object* v___x_2181_; lean_object* v___x_2182_; lean_object* v___x_2183_; lean_object* v___x_2184_; 
v___x_2178_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__1);
v___x_2179_ = 0;
lean_inc(v_constName_2172_);
v___x_2180_ = l_Lean_MessageData_ofConstName(v_constName_2172_, v___x_2179_);
v___x_2181_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2181_, 0, v___x_2178_);
lean_ctor_set(v___x_2181_, 1, v___x_2180_);
v___x_2182_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___closed__3);
v___x_2183_ = lean_alloc_ctor(7, 2, 0);
lean_ctor_set(v___x_2183_, 0, v___x_2181_);
lean_ctor_set(v___x_2183_, 1, v___x_2182_);
v___x_2184_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_2171_, v___x_2183_, v_constName_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_);
return v___x_2184_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg___boxed(lean_object* v_ref_2185_, lean_object* v_constName_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_){
_start:
{
lean_object* v_res_2192_; 
v_res_2192_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_2185_, v_constName_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_);
lean_dec(v___y_2190_);
lean_dec_ref(v___y_2189_);
lean_dec(v___y_2188_);
lean_dec_ref(v___y_2187_);
lean_dec(v_ref_2185_);
return v_res_2192_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(lean_object* v_constName_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_){
_start:
{
lean_object* v_ref_2199_; lean_object* v___x_2200_; 
v_ref_2199_ = lean_ctor_get(v___y_2196_, 2);
v___x_2200_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_2199_, v_constName_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_);
return v___x_2200_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_constName_2201_, lean_object* v___y_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_){
_start:
{
lean_object* v_res_2207_; 
v_res_2207_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(v_constName_2201_, v___y_2202_, v___y_2203_, v___y_2204_, v___y_2205_);
lean_dec(v___y_2205_);
lean_dec_ref(v___y_2204_);
lean_dec(v___y_2203_);
lean_dec_ref(v___y_2202_);
return v_res_2207_;
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0(lean_object* v_constName_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_){
_start:
{
lean_object* v___x_2214_; lean_object* v_env_2215_; uint8_t v___x_2216_; lean_object* v___x_2217_; 
v___x_2214_ = lean_st_ref_get(v___y_2212_);
v_env_2215_ = lean_ctor_get(v___x_2214_, 0);
lean_inc_ref(v_env_2215_);
lean_dec(v___x_2214_);
v___x_2216_ = 0;
v___x_2217_ = l_Lean_Environment_find_x3f(v_env_2215_, v_constName_2208_, v___x_2216_);
lean_dec_ref(v_env_2215_);
if (!lean_is_scalar(v___x_2217_))
{
lean_object* v_val_2219_; lean_object* v___x_2221_; uint8_t v_isShared_2222_; uint8_t v_isSharedCheck_2226_; 
lean_dec(v_constName_2208_);
v_val_2219_ = lean_ctor_get(v___x_2217_, 0);
v_isSharedCheck_2226_ = !lean_is_exclusive(v___x_2217_);
if (v_isSharedCheck_2226_ == 0)
{
v___x_2221_ = v___x_2217_;
v_isShared_2222_ = v_isSharedCheck_2226_;
goto v_resetjp_2220_;
}
else
{
lean_inc(v_val_2219_);
lean_dec(v___x_2217_);
v___x_2221_ = lean_box(0);
v_isShared_2222_ = v_isSharedCheck_2226_;
goto v_resetjp_2220_;
}
v_resetjp_2220_:
{
lean_object* v___x_2224_; 
if (v_isShared_2222_ == 0)
{
lean_ctor_set_tag(v___x_2221_, 0);
v___x_2224_ = v___x_2221_;
goto v_reusejp_2223_;
}
else
{
lean_object* v_reuseFailAlloc_2225_; 
v_reuseFailAlloc_2225_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2225_, 0, v_val_2219_);
v___x_2224_ = v_reuseFailAlloc_2225_;
goto v_reusejp_2223_;
}
v_reusejp_2223_:
{
return v___x_2224_;
}
}
}
else
{
lean_object* v___x_2218_; 
v___x_2218_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(v_constName_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_);
return v___x_2218_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0___boxed(lean_object* v_constName_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_){
_start:
{
lean_object* v_res_2233_; 
v_res_2233_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0(v_constName_2227_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_);
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
return v_res_2233_;
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(lean_object* v_declName_2234_, lean_object* v___y_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_){
_start:
{
lean_object* v___x_2240_; 
v___x_2240_ = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0(v_declName_2234_, v___y_2235_, v___y_2236_, v___y_2237_, v___y_2238_);
if (lean_ptr_tag(v___x_2240_) == 0)
{
lean_object* v_a_2241_; lean_object* v___x_2243_; uint8_t v_isShared_2244_; uint8_t v_isSharedCheck_2256_; 
v_a_2241_ = lean_ctor_get(v___x_2240_, 0);
v_isSharedCheck_2256_ = !lean_is_exclusive(v___x_2240_);
if (v_isSharedCheck_2256_ == 0)
{
v___x_2243_ = v___x_2240_;
v_isShared_2244_ = v_isSharedCheck_2256_;
goto v_resetjp_2242_;
}
else
{
lean_inc(v_a_2241_);
lean_dec(v___x_2240_);
v___x_2243_ = lean_box(0);
v_isShared_2244_ = v_isSharedCheck_2256_;
goto v_resetjp_2242_;
}
v_resetjp_2242_:
{
if (lean_obj_tag(v_a_2241_) == 5)
{
lean_object* v_val_2245_; uint8_t v_hasLargeElim_2246_; lean_object* v___x_2247_; lean_object* v___x_2249_; 
v_val_2245_ = lean_ctor_get(v_a_2241_, 0);
lean_inc_ref(v_val_2245_);
lean_dec_ref_known(v_a_2241_, 1);
v_hasLargeElim_2246_ = lean_ctor_get_uint8(v_val_2245_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_2245_);
v___x_2247_ = lean_box(v_hasLargeElim_2246_);
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 0, v___x_2247_);
v___x_2249_ = v___x_2243_;
goto v_reusejp_2248_;
}
else
{
lean_object* v_reuseFailAlloc_2250_; 
v_reuseFailAlloc_2250_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2250_, 0, v___x_2247_);
v___x_2249_ = v_reuseFailAlloc_2250_;
goto v_reusejp_2248_;
}
v_reusejp_2248_:
{
return v___x_2249_;
}
}
else
{
uint8_t v___x_2251_; lean_object* v___x_2252_; lean_object* v___x_2254_; 
lean_dec(v_a_2241_);
v___x_2251_ = 0;
v___x_2252_ = lean_box(v___x_2251_);
if (v_isShared_2244_ == 0)
{
lean_ctor_set(v___x_2243_, 0, v___x_2252_);
v___x_2254_ = v___x_2243_;
goto v_reusejp_2253_;
}
else
{
lean_object* v_reuseFailAlloc_2255_; 
v_reuseFailAlloc_2255_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2255_, 0, v___x_2252_);
v___x_2254_ = v_reuseFailAlloc_2255_;
goto v_reusejp_2253_;
}
v_reusejp_2253_:
{
return v___x_2254_;
}
}
}
}
else
{
lean_object* v_a_2257_; lean_object* v___x_2259_; uint8_t v_isShared_2260_; uint8_t v_isSharedCheck_2264_; 
v_a_2257_ = lean_ctor_get(v___x_2240_, 0);
v_isSharedCheck_2264_ = !lean_is_exclusive(v___x_2240_);
if (v_isSharedCheck_2264_ == 0)
{
v___x_2259_ = v___x_2240_;
v_isShared_2260_ = v_isSharedCheck_2264_;
goto v_resetjp_2258_;
}
else
{
lean_inc(v_a_2257_);
lean_dec(v___x_2240_);
v___x_2259_ = lean_box(0);
v_isShared_2260_ = v_isSharedCheck_2264_;
goto v_resetjp_2258_;
}
v_resetjp_2258_:
{
lean_object* v___x_2262_; 
if (v_isShared_2260_ == 0)
{
v___x_2262_ = v___x_2259_;
goto v_reusejp_2261_;
}
else
{
lean_object* v_reuseFailAlloc_2263_; 
v_reuseFailAlloc_2263_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2263_, 0, v_a_2257_);
v___x_2262_ = v_reuseFailAlloc_2263_;
goto v_reusejp_2261_;
}
v_reusejp_2261_:
{
return v___x_2262_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0___boxed(lean_object* v_declName_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_){
_start:
{
lean_object* v_res_2271_; 
v_res_2271_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_declName_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_);
lean_dec(v___y_2269_);
lean_dec_ref(v___y_2268_);
lean_dec(v___y_2267_);
lean_dec_ref(v___y_2266_);
return v_res_2271_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6(void){
_start:
{
lean_object* v___x_2283_; lean_object* v___x_2284_; lean_object* v___x_2285_; 
v___x_2283_ = lean_box(0);
v___x_2284_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__5));
v___x_2285_ = l_Lean_mkConst(v___x_2284_, v___x_2283_);
return v___x_2285_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7(lean_object* v_config_2288_, lean_object* v_mvarId_2289_, lean_object* v_as_2290_, size_t v_sz_2291_, size_t v_i_2292_, lean_object* v_b_2293_, lean_object* v___y_2294_, lean_object* v___y_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_){
_start:
{
uint8_t v___x_2299_; 
v___x_2299_ = lean_usize_dec_lt(v_i_2292_, v_sz_2291_);
if (v___x_2299_ == 0)
{
lean_object* v___x_2300_; 
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v___x_2300_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2300_, 0, v_b_2293_);
return v___x_2300_;
}
else
{
lean_object* v_snd_2301_; lean_object* v___x_2303_; uint8_t v_isShared_2304_; uint8_t v_isSharedCheck_2914_; 
v_snd_2301_ = lean_ctor_get(v_b_2293_, 1);
v_isSharedCheck_2914_ = !lean_is_exclusive(v_b_2293_);
if (v_isSharedCheck_2914_ == 0)
{
lean_object* v_unused_2915_; 
v_unused_2915_ = lean_ctor_get(v_b_2293_, 0);
lean_dec(v_unused_2915_);
v___x_2303_ = v_b_2293_;
v_isShared_2304_ = v_isSharedCheck_2914_;
goto v_resetjp_2302_;
}
else
{
lean_inc(v_snd_2301_);
lean_dec(v_b_2293_);
v___x_2303_ = lean_box(0);
v_isShared_2304_ = v_isSharedCheck_2914_;
goto v_resetjp_2302_;
}
v_resetjp_2302_:
{
lean_object* v_a_2306_; lean_object* v___x_2312_; lean_object* v_a_2314_; lean_object* v_a_2319_; 
v___x_2312_ = lean_box(0);
v_a_2319_ = lean_array_uget(v_as_2290_, v_i_2292_);
if (!lean_is_scalar(v_a_2319_))
{
lean_object* v_val_2320_; lean_object* v___x_2322_; uint8_t v_isShared_2323_; uint8_t v_isSharedCheck_2913_; 
v_val_2320_ = lean_ctor_get(v_a_2319_, 0);
v_isSharedCheck_2913_ = !lean_is_exclusive(v_a_2319_);
if (v_isSharedCheck_2913_ == 0)
{
v___x_2322_ = v_a_2319_;
v_isShared_2323_ = v_isSharedCheck_2913_;
goto v_resetjp_2321_;
}
else
{
lean_inc(v_val_2320_);
lean_dec(v_a_2319_);
v___x_2322_ = lean_box(0);
v_isShared_2323_ = v_isSharedCheck_2913_;
goto v_resetjp_2321_;
}
v_resetjp_2321_:
{
lean_object* v___x_2324_; lean_object* v___x_2325_; uint8_t v___y_2327_; uint8_t v___y_2328_; lean_object* v___y_2329_; lean_object* v___y_2330_; lean_object* v___y_2331_; lean_object* v___y_2332_; uint8_t v___x_2352_; 
v___x_2324_ = lean_box(0);
v___x_2325_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__0));
v___x_2352_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2320_);
if (v___x_2352_ == 0)
{
lean_object* v___x_2353_; uint8_t v___y_2355_; uint8_t v___y_2356_; lean_object* v___y_2357_; lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2378_; lean_object* v___y_2379_; lean_object* v___y_2380_; uint8_t v___y_2381_; lean_object* v___y_2382_; uint8_t v___y_2383_; lean_object* v_a_2384_; lean_object* v___y_2390_; lean_object* v___y_2391_; lean_object* v___y_2392_; lean_object* v___y_2393_; uint8_t v___y_2394_; lean_object* v___y_2395_; lean_object* v___y_2396_; uint8_t v___y_2397_; lean_object* v___y_2398_; lean_object* v___y_2421_; lean_object* v___y_2422_; lean_object* v___y_2423_; uint8_t v___y_2424_; lean_object* v___y_2425_; lean_object* v___y_2426_; uint8_t v___y_2427_; lean_object* v___y_2428_; uint8_t v___y_2442_; uint8_t v_isHEq_2443_; lean_object* v___y_2444_; lean_object* v___y_2445_; lean_object* v___y_2446_; lean_object* v___y_2447_; uint8_t v_isEq_2485_; lean_object* v___y_2486_; lean_object* v___y_2487_; lean_object* v___y_2488_; lean_object* v___y_2489_; lean_object* v___y_2613_; lean_object* v___y_2614_; lean_object* v___y_2615_; lean_object* v___y_2616_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___x_2850_; 
v___x_2353_ = l_Lean_LocalDecl_type(v_val_2320_);
lean_inc_ref(v___x_2353_);
v___x_2850_ = l_Lean_Meta_matchNot_x3f(v___x_2353_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_);
if (lean_ptr_tag(v___x_2850_) == 0)
{
lean_object* v_a_2851_; 
v_a_2851_ = lean_ctor_get(v___x_2850_, 0);
lean_inc(v_a_2851_);
lean_dec_ref_known(v___x_2850_, 1);
if (lean_obj_tag(v_a_2851_) == 1)
{
lean_object* v_val_2852_; lean_object* v___x_2853_; 
v_val_2852_ = lean_ctor_get(v_a_2851_, 0);
lean_inc(v_val_2852_);
lean_dec_ref_known(v_a_2851_, 1);
v___x_2853_ = l_Lean_Meta_findLocalDeclWithType_x3f(v_val_2852_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_);
if (lean_ptr_tag(v___x_2853_) == 0)
{
lean_object* v_a_2854_; 
v_a_2854_ = lean_ctor_get(v___x_2853_, 0);
lean_inc(v_a_2854_);
lean_dec_ref_known(v___x_2853_, 1);
if (lean_obj_tag(v_a_2854_) == 1)
{
lean_object* v_val_2855_; lean_object* v___x_2857_; uint8_t v_isShared_2858_; uint8_t v_isSharedCheck_2896_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec_ref(v_config_2288_);
v_val_2855_ = lean_ctor_get(v_a_2854_, 0);
v_isSharedCheck_2896_ = !lean_is_exclusive(v_a_2854_);
if (v_isSharedCheck_2896_ == 0)
{
v___x_2857_ = v_a_2854_;
v_isShared_2858_ = v_isSharedCheck_2896_;
goto v_resetjp_2856_;
}
else
{
lean_inc(v_val_2855_);
lean_dec(v_a_2854_);
v___x_2857_ = lean_box(0);
v_isShared_2858_ = v_isSharedCheck_2896_;
goto v_resetjp_2856_;
}
v_resetjp_2856_:
{
lean_object* v___x_2859_; 
lean_inc(v_mvarId_2289_);
v___x_2859_ = l_Lean_MVarId_getType(v_mvarId_2289_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_);
if (lean_ptr_tag(v___x_2859_) == 0)
{
lean_object* v_a_2860_; lean_object* v___x_2861_; lean_object* v___x_2862_; lean_object* v___x_2863_; lean_object* v___x_2864_; 
v_a_2860_ = lean_ctor_get(v___x_2859_, 0);
lean_inc(v_a_2860_);
lean_dec_ref_known(v___x_2859_, 1);
v___x_2861_ = l_Lean_LocalDecl_toExpr(v_val_2320_);
v___x_2862_ = l_Lean_mkFVar(v_val_2855_);
v___x_2863_ = l_Lean_Expr_app___override(v___x_2861_, v___x_2862_);
v___x_2864_ = l_Lean_Meta_mkFalseElim(v_a_2860_, v___x_2863_, v___y_2294_, v___y_2295_, v___y_2296_, v___y_2297_);
if (lean_ptr_tag(v___x_2864_) == 0)
{
lean_object* v_a_2865_; lean_object* v___x_2866_; 
v_a_2865_ = lean_ctor_get(v___x_2864_, 0);
lean_inc(v_a_2865_);
lean_dec_ref_known(v___x_2864_, 1);
v___x_2866_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2289_, v_a_2865_, v___y_2295_);
if (lean_ptr_tag(v___x_2866_) == 0)
{
lean_object* v___x_2867_; lean_object* v___x_2869_; 
lean_dec_ref_known(v___x_2866_, 1);
v___x_2867_ = lean_box(v___x_2299_);
if (v_isShared_2858_ == 0)
{
lean_ctor_set(v___x_2857_, 0, v___x_2867_);
v___x_2869_ = v___x_2857_;
goto v_reusejp_2868_;
}
else
{
lean_object* v_reuseFailAlloc_2871_; 
v_reuseFailAlloc_2871_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2871_, 0, v___x_2867_);
v___x_2869_ = v_reuseFailAlloc_2871_;
goto v_reusejp_2868_;
}
v_reusejp_2868_:
{
lean_object* v___x_2870_; 
v___x_2870_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2870_, 0, v___x_2869_);
lean_ctor_set(v___x_2870_, 1, v___x_2324_);
v_a_2306_ = v___x_2870_;
goto v___jp_2305_;
}
}
else
{
lean_object* v_a_2872_; lean_object* v___x_2874_; uint8_t v_isShared_2875_; uint8_t v_isSharedCheck_2879_; 
lean_del_object(v___x_2857_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2872_ = lean_ctor_get(v___x_2866_, 0);
v_isSharedCheck_2879_ = !lean_is_exclusive(v___x_2866_);
if (v_isSharedCheck_2879_ == 0)
{
v___x_2874_ = v___x_2866_;
v_isShared_2875_ = v_isSharedCheck_2879_;
goto v_resetjp_2873_;
}
else
{
lean_inc(v_a_2872_);
lean_dec(v___x_2866_);
v___x_2874_ = lean_box(0);
v_isShared_2875_ = v_isSharedCheck_2879_;
goto v_resetjp_2873_;
}
v_resetjp_2873_:
{
lean_object* v___x_2877_; 
if (v_isShared_2875_ == 0)
{
v___x_2877_ = v___x_2874_;
goto v_reusejp_2876_;
}
else
{
lean_object* v_reuseFailAlloc_2878_; 
v_reuseFailAlloc_2878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2878_, 0, v_a_2872_);
v___x_2877_ = v_reuseFailAlloc_2878_;
goto v_reusejp_2876_;
}
v_reusejp_2876_:
{
return v___x_2877_;
}
}
}
}
else
{
lean_object* v_a_2880_; lean_object* v___x_2882_; uint8_t v_isShared_2883_; uint8_t v_isSharedCheck_2887_; 
lean_del_object(v___x_2857_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2880_ = lean_ctor_get(v___x_2864_, 0);
v_isSharedCheck_2887_ = !lean_is_exclusive(v___x_2864_);
if (v_isSharedCheck_2887_ == 0)
{
v___x_2882_ = v___x_2864_;
v_isShared_2883_ = v_isSharedCheck_2887_;
goto v_resetjp_2881_;
}
else
{
lean_inc(v_a_2880_);
lean_dec(v___x_2864_);
v___x_2882_ = lean_box(0);
v_isShared_2883_ = v_isSharedCheck_2887_;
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
lean_object* v_reuseFailAlloc_2886_; 
v_reuseFailAlloc_2886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2886_, 0, v_a_2880_);
v___x_2885_ = v_reuseFailAlloc_2886_;
goto v_reusejp_2884_;
}
v_reusejp_2884_:
{
return v___x_2885_;
}
}
}
}
else
{
lean_object* v_a_2888_; lean_object* v___x_2890_; uint8_t v_isShared_2891_; uint8_t v_isSharedCheck_2895_; 
lean_del_object(v___x_2857_);
lean_dec(v_val_2855_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2888_ = lean_ctor_get(v___x_2859_, 0);
v_isSharedCheck_2895_ = !lean_is_exclusive(v___x_2859_);
if (v_isSharedCheck_2895_ == 0)
{
v___x_2890_ = v___x_2859_;
v_isShared_2891_ = v_isSharedCheck_2895_;
goto v_resetjp_2889_;
}
else
{
lean_inc(v_a_2888_);
lean_dec(v___x_2859_);
v___x_2890_ = lean_box(0);
v_isShared_2891_ = v_isSharedCheck_2895_;
goto v_resetjp_2889_;
}
v_resetjp_2889_:
{
lean_object* v___x_2893_; 
if (v_isShared_2891_ == 0)
{
v___x_2893_ = v___x_2890_;
goto v_reusejp_2892_;
}
else
{
lean_object* v_reuseFailAlloc_2894_; 
v_reuseFailAlloc_2894_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2894_, 0, v_a_2888_);
v___x_2893_ = v_reuseFailAlloc_2894_;
goto v_reusejp_2892_;
}
v_reusejp_2892_:
{
return v___x_2893_;
}
}
}
}
}
else
{
lean_dec(v_a_2854_);
v___y_2716_ = v___y_2294_;
v___y_2717_ = v___y_2295_;
v___y_2718_ = v___y_2296_;
v___y_2719_ = v___y_2297_;
goto v___jp_2715_;
}
}
else
{
lean_object* v_a_2897_; lean_object* v___x_2899_; uint8_t v_isShared_2900_; uint8_t v_isSharedCheck_2904_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2897_ = lean_ctor_get(v___x_2853_, 0);
v_isSharedCheck_2904_ = !lean_is_exclusive(v___x_2853_);
if (v_isSharedCheck_2904_ == 0)
{
v___x_2899_ = v___x_2853_;
v_isShared_2900_ = v_isSharedCheck_2904_;
goto v_resetjp_2898_;
}
else
{
lean_inc(v_a_2897_);
lean_dec(v___x_2853_);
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
else
{
lean_dec(v_a_2851_);
v___y_2716_ = v___y_2294_;
v___y_2717_ = v___y_2295_;
v___y_2718_ = v___y_2296_;
v___y_2719_ = v___y_2297_;
goto v___jp_2715_;
}
}
else
{
lean_object* v_a_2905_; lean_object* v___x_2907_; uint8_t v_isShared_2908_; uint8_t v_isSharedCheck_2912_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2905_ = lean_ctor_get(v___x_2850_, 0);
v_isSharedCheck_2912_ = !lean_is_exclusive(v___x_2850_);
if (v_isSharedCheck_2912_ == 0)
{
v___x_2907_ = v___x_2850_;
v_isShared_2908_ = v_isSharedCheck_2912_;
goto v_resetjp_2906_;
}
else
{
lean_inc(v_a_2905_);
lean_dec(v___x_2850_);
v___x_2907_ = lean_box(0);
v_isShared_2908_ = v_isSharedCheck_2912_;
goto v_resetjp_2906_;
}
v_resetjp_2906_:
{
lean_object* v___x_2910_; 
if (v_isShared_2908_ == 0)
{
v___x_2910_ = v___x_2907_;
goto v_reusejp_2909_;
}
else
{
lean_object* v_reuseFailAlloc_2911_; 
v_reuseFailAlloc_2911_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2911_, 0, v_a_2905_);
v___x_2910_ = v_reuseFailAlloc_2911_;
goto v_reusejp_2909_;
}
v_reusejp_2909_:
{
return v___x_2910_;
}
}
}
v___jp_2354_:
{
uint8_t v_genDiseq_2361_; 
v_genDiseq_2361_ = lean_ctor_get_uint8(v_config_2288_, sizeof(void*)*1 + 2);
if (v_genDiseq_2361_ == 0)
{
lean_dec_ref(v___x_2353_);
v___y_2327_ = v___y_2355_;
v___y_2328_ = v___y_2356_;
v___y_2329_ = v___y_2357_;
v___y_2330_ = v___y_2358_;
v___y_2331_ = v___y_2359_;
v___y_2332_ = v___y_2360_;
goto v___jp_2326_;
}
else
{
uint8_t v___x_2362_; 
v___x_2362_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___x_2353_);
lean_dec_ref(v___x_2353_);
if (v___x_2362_ == 0)
{
v___y_2327_ = v___y_2355_;
v___y_2328_ = v___y_2356_;
v___y_2329_ = v___y_2357_;
v___y_2330_ = v___y_2358_;
v___y_2331_ = v___y_2359_;
v___y_2332_ = v___y_2360_;
goto v___jp_2326_;
}
else
{
lean_object* v___x_2363_; 
lean_inc(v_val_2320_);
lean_inc(v_mvarId_2289_);
v___x_2363_ = l_Lean_Meta_processGenDiseq(v_mvarId_2289_, v_val_2320_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_);
if (lean_ptr_tag(v___x_2363_) == 0)
{
lean_object* v_a_2364_; uint8_t v___x_2365_; 
v_a_2364_ = lean_ctor_get(v___x_2363_, 0);
lean_inc(v_a_2364_);
lean_dec_ref_known(v___x_2363_, 1);
v___x_2365_ = lean_unbox(v_a_2364_);
lean_dec(v_a_2364_);
if (v___x_2365_ == 0)
{
v___y_2327_ = v___y_2355_;
v___y_2328_ = v___y_2356_;
v___y_2329_ = v___y_2357_;
v___y_2330_ = v___y_2358_;
v___y_2331_ = v___y_2359_;
v___y_2332_ = v___y_2360_;
goto v___jp_2326_;
}
else
{
lean_object* v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; 
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v___x_2366_ = lean_box(v___x_2299_);
v___x_2367_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2367_, 0, v___x_2366_);
v___x_2368_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2368_, 0, v___x_2367_);
lean_ctor_set(v___x_2368_, 1, v___x_2324_);
v_a_2306_ = v___x_2368_;
goto v___jp_2305_;
}
}
else
{
lean_object* v_a_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2376_; 
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2369_ = lean_ctor_get(v___x_2363_, 0);
v_isSharedCheck_2376_ = !lean_is_exclusive(v___x_2363_);
if (v_isSharedCheck_2376_ == 0)
{
v___x_2371_ = v___x_2363_;
v_isShared_2372_ = v_isSharedCheck_2376_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_a_2369_);
lean_dec(v___x_2363_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2376_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
lean_object* v___x_2374_; 
if (v_isShared_2372_ == 0)
{
v___x_2374_ = v___x_2371_;
goto v_reusejp_2373_;
}
else
{
lean_object* v_reuseFailAlloc_2375_; 
v_reuseFailAlloc_2375_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2375_, 0, v_a_2369_);
v___x_2374_ = v_reuseFailAlloc_2375_;
goto v_reusejp_2373_;
}
v_reusejp_2373_:
{
return v___x_2374_;
}
}
}
}
}
}
v___jp_2377_:
{
uint8_t v___x_2385_; 
v___x_2385_ = l_Lean_Exception_isInterrupt(v_a_2384_);
if (v___x_2385_ == 0)
{
uint8_t v___x_2386_; 
lean_inc_ref(v_a_2384_);
v___x_2386_ = l_Lean_Exception_isRuntime(v_a_2384_);
if (v___x_2386_ == 0)
{
lean_dec_ref(v_a_2384_);
v___y_2355_ = v___y_2381_;
v___y_2356_ = v___y_2383_;
v___y_2357_ = v___y_2379_;
v___y_2358_ = v___y_2380_;
v___y_2359_ = v___y_2378_;
v___y_2360_ = v___y_2382_;
goto v___jp_2354_;
}
else
{
lean_object* v___x_2387_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v___x_2387_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2387_, 0, v_a_2384_);
return v___x_2387_;
}
}
else
{
lean_object* v___x_2388_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v___x_2388_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2388_, 0, v_a_2384_);
return v___x_2388_;
}
}
v___jp_2389_:
{
lean_object* v___x_2399_; lean_object* v___x_2400_; lean_object* v___x_2401_; 
v___x_2399_ = lean_array_push(v___y_2398_, v___y_2393_);
lean_inc_ref(v___y_2396_);
v___x_2400_ = l_Lean_mkAppN(v___y_2396_, v___x_2399_);
lean_dec_ref(v___x_2399_);
lean_inc(v_mvarId_2289_);
v___x_2401_ = l_Lean_MVarId_getType(v_mvarId_2289_, v___y_2391_, v___y_2392_, v___y_2390_, v___y_2395_);
if (lean_ptr_tag(v___x_2401_) == 0)
{
lean_object* v_a_2402_; lean_object* v___x_2403_; lean_object* v___x_2404_; 
v_a_2402_ = lean_ctor_get(v___x_2401_, 0);
lean_inc(v_a_2402_);
lean_dec_ref_known(v___x_2401_, 1);
lean_inc(v_val_2320_);
v___x_2403_ = l_Lean_LocalDecl_toExpr(v_val_2320_);
v___x_2404_ = l_Lean_Meta_mkAbsurd(v_a_2402_, v___x_2403_, v___x_2400_, v___y_2391_, v___y_2392_, v___y_2390_, v___y_2395_);
if (lean_ptr_tag(v___x_2404_) == 0)
{
lean_object* v_a_2405_; lean_object* v___x_2406_; 
v_a_2405_ = lean_ctor_get(v___x_2404_, 0);
lean_inc(v_a_2405_);
lean_dec_ref_known(v___x_2404_, 1);
lean_inc(v_mvarId_2289_);
v___x_2406_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2289_, v_a_2405_, v___y_2392_);
if (lean_ptr_tag(v___x_2406_) == 0)
{
lean_object* v___x_2408_; uint8_t v_isShared_2409_; uint8_t v_isSharedCheck_2415_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_isSharedCheck_2415_ = !lean_is_exclusive(v___x_2406_);
if (v_isSharedCheck_2415_ == 0)
{
lean_object* v_unused_2416_; 
v_unused_2416_ = lean_ctor_get(v___x_2406_, 0);
lean_dec(v_unused_2416_);
v___x_2408_ = v___x_2406_;
v_isShared_2409_ = v_isSharedCheck_2415_;
goto v_resetjp_2407_;
}
else
{
lean_dec(v___x_2406_);
v___x_2408_ = lean_box(0);
v_isShared_2409_ = v_isSharedCheck_2415_;
goto v_resetjp_2407_;
}
v_resetjp_2407_:
{
lean_object* v___x_2410_; lean_object* v___x_2412_; 
v___x_2410_ = lean_box(v___x_2299_);
if (v_isShared_2409_ == 0)
{
lean_ctor_set_tag(v___x_2408_, 1);
lean_ctor_set(v___x_2408_, 0, v___x_2410_);
v___x_2412_ = v___x_2408_;
goto v_reusejp_2411_;
}
else
{
lean_object* v_reuseFailAlloc_2414_; 
v_reuseFailAlloc_2414_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2414_, 0, v___x_2410_);
v___x_2412_ = v_reuseFailAlloc_2414_;
goto v_reusejp_2411_;
}
v_reusejp_2411_:
{
lean_object* v___x_2413_; 
v___x_2413_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2413_, 0, v___x_2412_);
lean_ctor_set(v___x_2413_, 1, v___x_2324_);
v_a_2306_ = v___x_2413_;
goto v___jp_2305_;
}
}
}
else
{
lean_object* v_a_2417_; 
v_a_2417_ = lean_ctor_get(v___x_2406_, 0);
lean_inc(v_a_2417_);
lean_dec_ref_known(v___x_2406_, 1);
v___y_2378_ = v___y_2390_;
v___y_2379_ = v___y_2391_;
v___y_2380_ = v___y_2392_;
v___y_2381_ = v___y_2394_;
v___y_2382_ = v___y_2395_;
v___y_2383_ = v___y_2397_;
v_a_2384_ = v_a_2417_;
goto v___jp_2377_;
}
}
else
{
lean_object* v_a_2418_; 
v_a_2418_ = lean_ctor_get(v___x_2404_, 0);
lean_inc(v_a_2418_);
lean_dec_ref_known(v___x_2404_, 1);
v___y_2378_ = v___y_2390_;
v___y_2379_ = v___y_2391_;
v___y_2380_ = v___y_2392_;
v___y_2381_ = v___y_2394_;
v___y_2382_ = v___y_2395_;
v___y_2383_ = v___y_2397_;
v_a_2384_ = v_a_2418_;
goto v___jp_2377_;
}
}
else
{
lean_object* v_a_2419_; 
lean_dec_ref(v___x_2400_);
v_a_2419_ = lean_ctor_get(v___x_2401_, 0);
lean_inc(v_a_2419_);
lean_dec_ref_known(v___x_2401_, 1);
v___y_2378_ = v___y_2390_;
v___y_2379_ = v___y_2391_;
v___y_2380_ = v___y_2392_;
v___y_2381_ = v___y_2394_;
v___y_2382_ = v___y_2395_;
v___y_2383_ = v___y_2397_;
v_a_2384_ = v_a_2419_;
goto v___jp_2377_;
}
}
v___jp_2420_:
{
if (lean_ptr_tag(v___y_2428_) == 0)
{
lean_object* v_a_2429_; lean_object* v___x_2430_; uint8_t v___x_2431_; 
v_a_2429_ = lean_ctor_get(v___y_2428_, 0);
lean_inc(v_a_2429_);
lean_dec_ref_known(v___y_2428_, 1);
v___x_2430_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3));
v___x_2431_ = l_Lean_Expr_isConstOf(v_a_2429_, v___x_2430_);
lean_dec(v_a_2429_);
if (v___x_2431_ == 0)
{
lean_dec_ref(v___y_2426_);
v___y_2355_ = v___y_2424_;
v___y_2356_ = v___y_2427_;
v___y_2357_ = v___y_2422_;
v___y_2358_ = v___y_2423_;
v___y_2359_ = v___y_2421_;
v___y_2360_ = v___y_2425_;
goto v___jp_2354_;
}
else
{
lean_object* v___x_2432_; 
lean_inc_ref(v___y_2426_);
v___x_2432_ = l_Lean_Meta_mkEqRefl(v___y_2426_, v___y_2422_, v___y_2423_, v___y_2421_, v___y_2425_);
if (lean_ptr_tag(v___x_2432_) == 0)
{
lean_object* v_a_2433_; lean_object* v___x_2434_; uint8_t v___x_2435_; 
v_a_2433_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_a_2433_);
lean_dec_ref_known(v___x_2432_, 1);
v___x_2434_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6);
v___x_2435_ = l_Lean_Expr_isApp(v___y_2426_);
if (v___x_2435_ == 0)
{
lean_object* v___x_2436_; 
lean_dec_ref(v___y_2426_);
v___x_2436_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7));
v___y_2390_ = v___y_2421_;
v___y_2391_ = v___y_2422_;
v___y_2392_ = v___y_2423_;
v___y_2393_ = v_a_2433_;
v___y_2394_ = v___y_2424_;
v___y_2395_ = v___y_2425_;
v___y_2396_ = v___x_2434_;
v___y_2397_ = v___y_2427_;
v___y_2398_ = v___x_2436_;
goto v___jp_2389_;
}
else
{
lean_object* v___x_2437_; lean_object* v___x_2438_; 
v___x_2437_ = l_Lean_Expr_getAppNumArgs(v___y_2426_);
v___x_2438_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2437_, v___y_2426_);
lean_dec_ref(v___y_2426_);
lean_dec(v___x_2437_);
v___y_2390_ = v___y_2421_;
v___y_2391_ = v___y_2422_;
v___y_2392_ = v___y_2423_;
v___y_2393_ = v_a_2433_;
v___y_2394_ = v___y_2424_;
v___y_2395_ = v___y_2425_;
v___y_2396_ = v___x_2434_;
v___y_2397_ = v___y_2427_;
v___y_2398_ = v___x_2438_;
goto v___jp_2389_;
}
}
else
{
lean_object* v_a_2439_; 
lean_dec_ref(v___y_2426_);
v_a_2439_ = lean_ctor_get(v___x_2432_, 0);
lean_inc(v_a_2439_);
lean_dec_ref_known(v___x_2432_, 1);
v___y_2378_ = v___y_2421_;
v___y_2379_ = v___y_2422_;
v___y_2380_ = v___y_2423_;
v___y_2381_ = v___y_2424_;
v___y_2382_ = v___y_2425_;
v___y_2383_ = v___y_2427_;
v_a_2384_ = v_a_2439_;
goto v___jp_2377_;
}
}
}
else
{
lean_object* v_a_2440_; 
lean_dec_ref(v___y_2426_);
v_a_2440_ = lean_ctor_get(v___y_2428_, 0);
lean_inc(v_a_2440_);
lean_dec_ref_known(v___y_2428_, 1);
v___y_2378_ = v___y_2421_;
v___y_2379_ = v___y_2422_;
v___y_2380_ = v___y_2423_;
v___y_2381_ = v___y_2424_;
v___y_2382_ = v___y_2425_;
v___y_2383_ = v___y_2427_;
v_a_2384_ = v_a_2440_;
goto v___jp_2377_;
}
}
v___jp_2441_:
{
uint8_t v_useDecide_2448_; 
v_useDecide_2448_ = lean_ctor_get_uint8(v_config_2288_, sizeof(void*)*1);
if (v_useDecide_2448_ == 0)
{
v___y_2355_ = v_isHEq_2443_;
v___y_2356_ = v___y_2442_;
v___y_2357_ = v___y_2444_;
v___y_2358_ = v___y_2445_;
v___y_2359_ = v___y_2446_;
v___y_2360_ = v___y_2447_;
goto v___jp_2354_;
}
else
{
uint8_t v___x_2449_; 
v___x_2449_ = l_Lean_Expr_hasFVar(v___x_2353_);
if (v___x_2449_ == 0)
{
lean_object* v___x_2450_; 
lean_inc_ref(v___x_2353_);
v___x_2450_ = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_2353_, v___y_2445_);
if (lean_ptr_tag(v___x_2450_) == 0)
{
lean_object* v_a_2451_; uint8_t v___x_2452_; 
v_a_2451_ = lean_ctor_get(v___x_2450_, 0);
lean_inc(v_a_2451_);
lean_dec_ref_known(v___x_2450_, 1);
v___x_2452_ = l_Lean_Expr_hasMVar(v_a_2451_);
if (v___x_2452_ == 0)
{
uint8_t v___x_2453_; 
v___x_2453_ = l_Lean_Expr_hasFVar(v_a_2451_);
lean_dec(v_a_2451_);
if (v___x_2453_ == 0)
{
lean_object* v___x_2454_; 
lean_inc_ref(v___x_2353_);
v___x_2454_ = l_Lean_Meta_mkDecide(v___x_2353_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_);
if (lean_ptr_tag(v___x_2454_) == 0)
{
lean_object* v_a_2455_; lean_object* v___x_2456_; uint8_t v_transparency_2457_; uint8_t v___x_2458_; uint8_t v___x_2459_; 
v_a_2455_ = lean_ctor_get(v___x_2454_, 0);
lean_inc(v_a_2455_);
lean_dec_ref_known(v___x_2454_, 1);
v___x_2456_ = l_Lean_Meta_Context_config(v___y_2444_);
v_transparency_2457_ = lean_ctor_get_uint8(v___x_2456_, 9);
lean_dec_ref(v___x_2456_);
v___x_2458_ = 1;
v___x_2459_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_2457_, v___x_2458_);
if (v___x_2459_ == 0)
{
lean_object* v_keyedConfig_2460_; uint8_t v_trackZetaDelta_2461_; lean_object* v_zetaDeltaSet_2462_; lean_object* v_lctx_2463_; lean_object* v_localInstances_2464_; lean_object* v_defEqCtx_x3f_2465_; lean_object* v_synthPendingDepth_2466_; lean_object* v_customCanUnfoldPredicate_x3f_2467_; uint8_t v_univApprox_2468_; uint8_t v_inTypeClassResolution_2469_; uint8_t v_cacheInferType_2470_; lean_object* v___x_2471_; lean_object* v___x_2472_; lean_object* v___x_2473_; 
v_keyedConfig_2460_ = lean_ctor_get(v___y_2444_, 0);
v_trackZetaDelta_2461_ = lean_ctor_get_uint8(v___y_2444_, sizeof(void*)*7);
v_zetaDeltaSet_2462_ = lean_ctor_get(v___y_2444_, 1);
v_lctx_2463_ = lean_ctor_get(v___y_2444_, 2);
v_localInstances_2464_ = lean_ctor_get(v___y_2444_, 3);
v_defEqCtx_x3f_2465_ = lean_ctor_get(v___y_2444_, 4);
v_synthPendingDepth_2466_ = lean_ctor_get(v___y_2444_, 5);
v_customCanUnfoldPredicate_x3f_2467_ = lean_ctor_get(v___y_2444_, 6);
v_univApprox_2468_ = lean_ctor_get_uint8(v___y_2444_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_2469_ = lean_ctor_get_uint8(v___y_2444_, sizeof(void*)*7 + 2);
v_cacheInferType_2470_ = lean_ctor_get_uint8(v___y_2444_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_2460_);
v___x_2471_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_2458_, v_keyedConfig_2460_);
lean_inc(v_customCanUnfoldPredicate_x3f_2467_);
lean_inc(v_synthPendingDepth_2466_);
lean_inc(v_defEqCtx_x3f_2465_);
lean_inc_ref(v_localInstances_2464_);
lean_inc_ref(v_lctx_2463_);
lean_inc(v_zetaDeltaSet_2462_);
v___x_2472_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_2472_, 0, v___x_2471_);
lean_ctor_set(v___x_2472_, 1, v_zetaDeltaSet_2462_);
lean_ctor_set(v___x_2472_, 2, v_lctx_2463_);
lean_ctor_set(v___x_2472_, 3, v_localInstances_2464_);
lean_ctor_set(v___x_2472_, 4, v_defEqCtx_x3f_2465_);
lean_ctor_set(v___x_2472_, 5, v_synthPendingDepth_2466_);
lean_ctor_set(v___x_2472_, 6, v_customCanUnfoldPredicate_x3f_2467_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*7, v_trackZetaDelta_2461_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*7 + 1, v_univApprox_2468_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*7 + 2, v_inTypeClassResolution_2469_);
lean_ctor_set_uint8(v___x_2472_, sizeof(void*)*7 + 3, v_cacheInferType_2470_);
lean_inc(v_a_2455_);
v___x_2473_ = lean_whnf(v_a_2455_, v___x_2472_, v___y_2445_, v___y_2446_, v___y_2447_);
lean_dec_ref_known(v___x_2472_, 7);
v___y_2421_ = v___y_2446_;
v___y_2422_ = v___y_2444_;
v___y_2423_ = v___y_2445_;
v___y_2424_ = v_isHEq_2443_;
v___y_2425_ = v___y_2447_;
v___y_2426_ = v_a_2455_;
v___y_2427_ = v___y_2442_;
v___y_2428_ = v___x_2473_;
goto v___jp_2420_;
}
else
{
lean_object* v___x_2474_; 
lean_inc(v_a_2455_);
v___x_2474_ = lean_whnf(v_a_2455_, v___y_2444_, v___y_2445_, v___y_2446_, v___y_2447_);
v___y_2421_ = v___y_2446_;
v___y_2422_ = v___y_2444_;
v___y_2423_ = v___y_2445_;
v___y_2424_ = v_isHEq_2443_;
v___y_2425_ = v___y_2447_;
v___y_2426_ = v_a_2455_;
v___y_2427_ = v___y_2442_;
v___y_2428_ = v___x_2474_;
goto v___jp_2420_;
}
}
else
{
lean_object* v_a_2475_; 
v_a_2475_ = lean_ctor_get(v___x_2454_, 0);
lean_inc(v_a_2475_);
lean_dec_ref_known(v___x_2454_, 1);
v___y_2378_ = v___y_2446_;
v___y_2379_ = v___y_2444_;
v___y_2380_ = v___y_2445_;
v___y_2381_ = v_isHEq_2443_;
v___y_2382_ = v___y_2447_;
v___y_2383_ = v___y_2442_;
v_a_2384_ = v_a_2475_;
goto v___jp_2377_;
}
}
else
{
v___y_2355_ = v_isHEq_2443_;
v___y_2356_ = v___y_2442_;
v___y_2357_ = v___y_2444_;
v___y_2358_ = v___y_2445_;
v___y_2359_ = v___y_2446_;
v___y_2360_ = v___y_2447_;
goto v___jp_2354_;
}
}
else
{
lean_dec(v_a_2451_);
v___y_2355_ = v_isHEq_2443_;
v___y_2356_ = v___y_2442_;
v___y_2357_ = v___y_2444_;
v___y_2358_ = v___y_2445_;
v___y_2359_ = v___y_2446_;
v___y_2360_ = v___y_2447_;
goto v___jp_2354_;
}
}
else
{
lean_object* v_a_2476_; lean_object* v___x_2478_; uint8_t v_isShared_2479_; uint8_t v_isSharedCheck_2483_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2476_ = lean_ctor_get(v___x_2450_, 0);
v_isSharedCheck_2483_ = !lean_is_exclusive(v___x_2450_);
if (v_isSharedCheck_2483_ == 0)
{
v___x_2478_ = v___x_2450_;
v_isShared_2479_ = v_isSharedCheck_2483_;
goto v_resetjp_2477_;
}
else
{
lean_inc(v_a_2476_);
lean_dec(v___x_2450_);
v___x_2478_ = lean_box(0);
v_isShared_2479_ = v_isSharedCheck_2483_;
goto v_resetjp_2477_;
}
v_resetjp_2477_:
{
lean_object* v___x_2481_; 
if (v_isShared_2479_ == 0)
{
v___x_2481_ = v___x_2478_;
goto v_reusejp_2480_;
}
else
{
lean_object* v_reuseFailAlloc_2482_; 
v_reuseFailAlloc_2482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2482_, 0, v_a_2476_);
v___x_2481_ = v_reuseFailAlloc_2482_;
goto v_reusejp_2480_;
}
v_reusejp_2480_:
{
return v___x_2481_;
}
}
}
}
else
{
v___y_2355_ = v_isHEq_2443_;
v___y_2356_ = v___y_2442_;
v___y_2357_ = v___y_2444_;
v___y_2358_ = v___y_2445_;
v___y_2359_ = v___y_2446_;
v___y_2360_ = v___y_2447_;
goto v___jp_2354_;
}
}
}
v___jp_2484_:
{
lean_object* v___x_2490_; 
lean_inc_ref(v___x_2353_);
v___x_2490_ = l_Lean_Meta_matchHEq_x3f(v___x_2353_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
if (lean_ptr_tag(v___x_2490_) == 0)
{
lean_object* v_a_2491_; 
v_a_2491_ = lean_ctor_get(v___x_2490_, 0);
lean_inc(v_a_2491_);
lean_dec_ref_known(v___x_2490_, 1);
if (lean_obj_tag(v_a_2491_) == 1)
{
lean_object* v_val_2492_; lean_object* v_snd_2493_; lean_object* v_snd_2494_; lean_object* v_fst_2495_; lean_object* v_fst_2496_; lean_object* v_fst_2497_; lean_object* v_snd_2498_; lean_object* v___x_2500_; uint8_t v_isShared_2501_; uint8_t v_isSharedCheck_2603_; 
v_val_2492_ = lean_ctor_get(v_a_2491_, 0);
lean_inc(v_val_2492_);
lean_dec_ref_known(v_a_2491_, 1);
v_snd_2493_ = lean_ctor_get(v_val_2492_, 1);
lean_inc(v_snd_2493_);
v_snd_2494_ = lean_ctor_get(v_snd_2493_, 1);
lean_inc(v_snd_2494_);
v_fst_2495_ = lean_ctor_get(v_val_2492_, 0);
lean_inc(v_fst_2495_);
lean_dec(v_val_2492_);
v_fst_2496_ = lean_ctor_get(v_snd_2493_, 0);
lean_inc(v_fst_2496_);
lean_dec(v_snd_2493_);
v_fst_2497_ = lean_ctor_get(v_snd_2494_, 0);
v_snd_2498_ = lean_ctor_get(v_snd_2494_, 1);
v_isSharedCheck_2603_ = !lean_is_exclusive(v_snd_2494_);
if (v_isSharedCheck_2603_ == 0)
{
v___x_2500_ = v_snd_2494_;
v_isShared_2501_ = v_isSharedCheck_2603_;
goto v_resetjp_2499_;
}
else
{
lean_inc(v_snd_2498_);
lean_inc(v_fst_2497_);
lean_dec(v_snd_2494_);
v___x_2500_ = lean_box(0);
v_isShared_2501_ = v_isSharedCheck_2603_;
goto v_resetjp_2499_;
}
v_resetjp_2499_:
{
lean_object* v___x_2502_; 
v___x_2502_ = l_Lean_Meta_matchConstructorApp_x3f(v_fst_2496_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
if (lean_ptr_tag(v___x_2502_) == 0)
{
lean_object* v_a_2503_; 
v_a_2503_ = lean_ctor_get(v___x_2502_, 0);
lean_inc(v_a_2503_);
lean_dec_ref_known(v___x_2502_, 1);
if (lean_obj_tag(v_a_2503_) == 1)
{
lean_object* v_val_2504_; lean_object* v___x_2505_; 
v_val_2504_ = lean_ctor_get(v_a_2503_, 0);
lean_inc(v_val_2504_);
lean_dec_ref_known(v_a_2503_, 1);
v___x_2505_ = l_Lean_Meta_matchConstructorApp_x3f(v_snd_2498_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
if (lean_ptr_tag(v___x_2505_) == 0)
{
lean_object* v_a_2506_; 
v_a_2506_ = lean_ctor_get(v___x_2505_, 0);
lean_inc(v_a_2506_);
lean_dec_ref_known(v___x_2505_, 1);
if (lean_obj_tag(v_a_2506_) == 1)
{
lean_object* v_val_2507_; lean_object* v___x_2509_; uint8_t v_isShared_2510_; uint8_t v_isSharedCheck_2586_; 
v_val_2507_ = lean_ctor_get(v_a_2506_, 0);
v_isSharedCheck_2586_ = !lean_is_exclusive(v_a_2506_);
if (v_isSharedCheck_2586_ == 0)
{
v___x_2509_ = v_a_2506_;
v_isShared_2510_ = v_isSharedCheck_2586_;
goto v_resetjp_2508_;
}
else
{
lean_inc(v_val_2507_);
lean_dec(v_a_2506_);
v___x_2509_ = lean_box(0);
v_isShared_2510_ = v_isSharedCheck_2586_;
goto v_resetjp_2508_;
}
v_resetjp_2508_:
{
lean_object* v_toConstantVal_2511_; lean_object* v_induct_2512_; lean_object* v___x_2513_; 
v_toConstantVal_2511_ = lean_ctor_get(v_val_2504_, 0);
lean_inc_ref(v_toConstantVal_2511_);
v_induct_2512_ = lean_ctor_get(v_val_2504_, 1);
lean_inc(v_induct_2512_);
lean_dec(v_val_2504_);
v___x_2513_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_2512_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
if (lean_ptr_tag(v___x_2513_) == 0)
{
lean_object* v_toConstantVal_2514_; lean_object* v_a_2515_; lean_object* v_name_2516_; lean_object* v_name_2517_; uint8_t v___x_2518_; 
v_toConstantVal_2514_ = lean_ctor_get(v_val_2507_, 0);
lean_inc_ref(v_toConstantVal_2514_);
lean_dec(v_val_2507_);
v_a_2515_ = lean_ctor_get(v___x_2513_, 0);
lean_inc(v_a_2515_);
lean_dec_ref_known(v___x_2513_, 1);
v_name_2516_ = lean_ctor_get(v_toConstantVal_2511_, 0);
lean_inc(v_name_2516_);
lean_dec_ref(v_toConstantVal_2511_);
v_name_2517_ = lean_ctor_get(v_toConstantVal_2514_, 0);
lean_inc(v_name_2517_);
lean_dec_ref(v_toConstantVal_2514_);
v___x_2518_ = lean_name_eq(v_name_2516_, v_name_2517_);
lean_dec(v_name_2517_);
lean_dec(v_name_2516_);
if (v___x_2518_ == 0)
{
uint8_t v___x_2519_; 
v___x_2519_ = lean_unbox(v_a_2515_);
lean_dec(v_a_2515_);
if (v___x_2519_ == 0)
{
lean_del_object(v___x_2509_);
lean_del_object(v___x_2500_);
lean_dec(v_fst_2497_);
lean_dec(v_fst_2495_);
v___y_2442_ = v_isEq_2485_;
v_isHEq_2443_ = v___x_2299_;
v___y_2444_ = v___y_2486_;
v___y_2445_ = v___y_2487_;
v___y_2446_ = v___y_2488_;
v___y_2447_ = v___y_2489_;
goto v___jp_2441_;
}
else
{
lean_object* v___x_2520_; 
v___x_2520_ = l_Lean_Meta_isExprDefEq(v_fst_2495_, v_fst_2497_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
if (lean_ptr_tag(v___x_2520_) == 0)
{
lean_object* v_a_2521_; uint8_t v___x_2522_; 
v_a_2521_ = lean_ctor_get(v___x_2520_, 0);
lean_inc(v_a_2521_);
lean_dec_ref_known(v___x_2520_, 1);
v___x_2522_ = lean_unbox(v_a_2521_);
lean_dec(v_a_2521_);
if (v___x_2522_ == 0)
{
lean_del_object(v___x_2509_);
lean_del_object(v___x_2500_);
v___y_2442_ = v_isEq_2485_;
v_isHEq_2443_ = v___x_2299_;
v___y_2444_ = v___y_2486_;
v___y_2445_ = v___y_2487_;
v___y_2446_ = v___y_2488_;
v___y_2447_ = v___y_2489_;
goto v___jp_2441_;
}
else
{
lean_object* v___x_2523_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec_ref(v_config_2288_);
lean_inc(v_mvarId_2289_);
v___x_2523_ = l_Lean_MVarId_getType(v_mvarId_2289_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
if (lean_ptr_tag(v___x_2523_) == 0)
{
lean_object* v_a_2524_; lean_object* v___x_2525_; lean_object* v___x_2526_; 
v_a_2524_ = lean_ctor_get(v___x_2523_, 0);
lean_inc(v_a_2524_);
lean_dec_ref_known(v___x_2523_, 1);
v___x_2525_ = l_Lean_LocalDecl_toExpr(v_val_2320_);
v___x_2526_ = l_Lean_Meta_mkEqOfHEq(v___x_2525_, v___x_2299_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
if (lean_ptr_tag(v___x_2526_) == 0)
{
lean_object* v_a_2527_; lean_object* v___x_2528_; 
v_a_2527_ = lean_ctor_get(v___x_2526_, 0);
lean_inc(v_a_2527_);
lean_dec_ref_known(v___x_2526_, 1);
v___x_2528_ = l_Lean_Meta_mkNoConfusion(v_a_2524_, v_a_2527_, v___y_2486_, v___y_2487_, v___y_2488_, v___y_2489_);
if (lean_ptr_tag(v___x_2528_) == 0)
{
lean_object* v_a_2529_; lean_object* v___x_2530_; 
v_a_2529_ = lean_ctor_get(v___x_2528_, 0);
lean_inc(v_a_2529_);
lean_dec_ref_known(v___x_2528_, 1);
v___x_2530_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2289_, v_a_2529_, v___y_2487_);
if (lean_ptr_tag(v___x_2530_) == 0)
{
lean_object* v___x_2531_; lean_object* v___x_2533_; 
lean_dec_ref_known(v___x_2530_, 1);
v___x_2531_ = lean_box(v___x_2299_);
if (v_isShared_2510_ == 0)
{
lean_ctor_set(v___x_2509_, 0, v___x_2531_);
v___x_2533_ = v___x_2509_;
goto v_reusejp_2532_;
}
else
{
lean_object* v_reuseFailAlloc_2537_; 
v_reuseFailAlloc_2537_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2537_, 0, v___x_2531_);
v___x_2533_ = v_reuseFailAlloc_2537_;
goto v_reusejp_2532_;
}
v_reusejp_2532_:
{
lean_object* v___x_2535_; 
if (v_isShared_2501_ == 0)
{
lean_ctor_set(v___x_2500_, 1, v___x_2324_);
lean_ctor_set(v___x_2500_, 0, v___x_2533_);
v___x_2535_ = v___x_2500_;
goto v_reusejp_2534_;
}
else
{
lean_object* v_reuseFailAlloc_2536_; 
v_reuseFailAlloc_2536_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2536_, 0, v___x_2533_);
lean_ctor_set(v_reuseFailAlloc_2536_, 1, v___x_2324_);
v___x_2535_ = v_reuseFailAlloc_2536_;
goto v_reusejp_2534_;
}
v_reusejp_2534_:
{
v_a_2306_ = v___x_2535_;
goto v___jp_2305_;
}
}
}
else
{
lean_object* v_a_2538_; lean_object* v___x_2540_; uint8_t v_isShared_2541_; uint8_t v_isSharedCheck_2545_; 
lean_del_object(v___x_2509_);
lean_del_object(v___x_2500_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2538_ = lean_ctor_get(v___x_2530_, 0);
v_isSharedCheck_2545_ = !lean_is_exclusive(v___x_2530_);
if (v_isSharedCheck_2545_ == 0)
{
v___x_2540_ = v___x_2530_;
v_isShared_2541_ = v_isSharedCheck_2545_;
goto v_resetjp_2539_;
}
else
{
lean_inc(v_a_2538_);
lean_dec(v___x_2530_);
v___x_2540_ = lean_box(0);
v_isShared_2541_ = v_isSharedCheck_2545_;
goto v_resetjp_2539_;
}
v_resetjp_2539_:
{
lean_object* v___x_2543_; 
if (v_isShared_2541_ == 0)
{
v___x_2543_ = v___x_2540_;
goto v_reusejp_2542_;
}
else
{
lean_object* v_reuseFailAlloc_2544_; 
v_reuseFailAlloc_2544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2544_, 0, v_a_2538_);
v___x_2543_ = v_reuseFailAlloc_2544_;
goto v_reusejp_2542_;
}
v_reusejp_2542_:
{
return v___x_2543_;
}
}
}
}
else
{
lean_object* v_a_2546_; lean_object* v___x_2548_; uint8_t v_isShared_2549_; uint8_t v_isSharedCheck_2553_; 
lean_del_object(v___x_2509_);
lean_del_object(v___x_2500_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2546_ = lean_ctor_get(v___x_2528_, 0);
v_isSharedCheck_2553_ = !lean_is_exclusive(v___x_2528_);
if (v_isSharedCheck_2553_ == 0)
{
v___x_2548_ = v___x_2528_;
v_isShared_2549_ = v_isSharedCheck_2553_;
goto v_resetjp_2547_;
}
else
{
lean_inc(v_a_2546_);
lean_dec(v___x_2528_);
v___x_2548_ = lean_box(0);
v_isShared_2549_ = v_isSharedCheck_2553_;
goto v_resetjp_2547_;
}
v_resetjp_2547_:
{
lean_object* v___x_2551_; 
if (v_isShared_2549_ == 0)
{
v___x_2551_ = v___x_2548_;
goto v_reusejp_2550_;
}
else
{
lean_object* v_reuseFailAlloc_2552_; 
v_reuseFailAlloc_2552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2552_, 0, v_a_2546_);
v___x_2551_ = v_reuseFailAlloc_2552_;
goto v_reusejp_2550_;
}
v_reusejp_2550_:
{
return v___x_2551_;
}
}
}
}
else
{
lean_object* v_a_2554_; lean_object* v___x_2556_; uint8_t v_isShared_2557_; uint8_t v_isSharedCheck_2561_; 
lean_dec(v_a_2524_);
lean_del_object(v___x_2509_);
lean_del_object(v___x_2500_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2554_ = lean_ctor_get(v___x_2526_, 0);
v_isSharedCheck_2561_ = !lean_is_exclusive(v___x_2526_);
if (v_isSharedCheck_2561_ == 0)
{
v___x_2556_ = v___x_2526_;
v_isShared_2557_ = v_isSharedCheck_2561_;
goto v_resetjp_2555_;
}
else
{
lean_inc(v_a_2554_);
lean_dec(v___x_2526_);
v___x_2556_ = lean_box(0);
v_isShared_2557_ = v_isSharedCheck_2561_;
goto v_resetjp_2555_;
}
v_resetjp_2555_:
{
lean_object* v___x_2559_; 
if (v_isShared_2557_ == 0)
{
v___x_2559_ = v___x_2556_;
goto v_reusejp_2558_;
}
else
{
lean_object* v_reuseFailAlloc_2560_; 
v_reuseFailAlloc_2560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2560_, 0, v_a_2554_);
v___x_2559_ = v_reuseFailAlloc_2560_;
goto v_reusejp_2558_;
}
v_reusejp_2558_:
{
return v___x_2559_;
}
}
}
}
else
{
lean_object* v_a_2562_; lean_object* v___x_2564_; uint8_t v_isShared_2565_; uint8_t v_isSharedCheck_2569_; 
lean_del_object(v___x_2509_);
lean_del_object(v___x_2500_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2562_ = lean_ctor_get(v___x_2523_, 0);
v_isSharedCheck_2569_ = !lean_is_exclusive(v___x_2523_);
if (v_isSharedCheck_2569_ == 0)
{
v___x_2564_ = v___x_2523_;
v_isShared_2565_ = v_isSharedCheck_2569_;
goto v_resetjp_2563_;
}
else
{
lean_inc(v_a_2562_);
lean_dec(v___x_2523_);
v___x_2564_ = lean_box(0);
v_isShared_2565_ = v_isSharedCheck_2569_;
goto v_resetjp_2563_;
}
v_resetjp_2563_:
{
lean_object* v___x_2567_; 
if (v_isShared_2565_ == 0)
{
v___x_2567_ = v___x_2564_;
goto v_reusejp_2566_;
}
else
{
lean_object* v_reuseFailAlloc_2568_; 
v_reuseFailAlloc_2568_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2568_, 0, v_a_2562_);
v___x_2567_ = v_reuseFailAlloc_2568_;
goto v_reusejp_2566_;
}
v_reusejp_2566_:
{
return v___x_2567_;
}
}
}
}
}
else
{
lean_object* v_a_2570_; lean_object* v___x_2572_; uint8_t v_isShared_2573_; uint8_t v_isSharedCheck_2577_; 
lean_del_object(v___x_2509_);
lean_del_object(v___x_2500_);
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2570_ = lean_ctor_get(v___x_2520_, 0);
v_isSharedCheck_2577_ = !lean_is_exclusive(v___x_2520_);
if (v_isSharedCheck_2577_ == 0)
{
v___x_2572_ = v___x_2520_;
v_isShared_2573_ = v_isSharedCheck_2577_;
goto v_resetjp_2571_;
}
else
{
lean_inc(v_a_2570_);
lean_dec(v___x_2520_);
v___x_2572_ = lean_box(0);
v_isShared_2573_ = v_isSharedCheck_2577_;
goto v_resetjp_2571_;
}
v_resetjp_2571_:
{
lean_object* v___x_2575_; 
if (v_isShared_2573_ == 0)
{
v___x_2575_ = v___x_2572_;
goto v_reusejp_2574_;
}
else
{
lean_object* v_reuseFailAlloc_2576_; 
v_reuseFailAlloc_2576_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2576_, 0, v_a_2570_);
v___x_2575_ = v_reuseFailAlloc_2576_;
goto v_reusejp_2574_;
}
v_reusejp_2574_:
{
return v___x_2575_;
}
}
}
}
}
else
{
lean_dec(v_a_2515_);
lean_del_object(v___x_2509_);
lean_del_object(v___x_2500_);
lean_dec(v_fst_2497_);
lean_dec(v_fst_2495_);
v___y_2442_ = v_isEq_2485_;
v_isHEq_2443_ = v___x_2299_;
v___y_2444_ = v___y_2486_;
v___y_2445_ = v___y_2487_;
v___y_2446_ = v___y_2488_;
v___y_2447_ = v___y_2489_;
goto v___jp_2441_;
}
}
else
{
lean_object* v_a_2578_; lean_object* v___x_2580_; uint8_t v_isShared_2581_; uint8_t v_isSharedCheck_2585_; 
lean_dec_ref(v_toConstantVal_2511_);
lean_del_object(v___x_2509_);
lean_dec(v_val_2507_);
lean_del_object(v___x_2500_);
lean_dec(v_fst_2497_);
lean_dec(v_fst_2495_);
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2578_ = lean_ctor_get(v___x_2513_, 0);
v_isSharedCheck_2585_ = !lean_is_exclusive(v___x_2513_);
if (v_isSharedCheck_2585_ == 0)
{
v___x_2580_ = v___x_2513_;
v_isShared_2581_ = v_isSharedCheck_2585_;
goto v_resetjp_2579_;
}
else
{
lean_inc(v_a_2578_);
lean_dec(v___x_2513_);
v___x_2580_ = lean_box(0);
v_isShared_2581_ = v_isSharedCheck_2585_;
goto v_resetjp_2579_;
}
v_resetjp_2579_:
{
lean_object* v___x_2583_; 
if (v_isShared_2581_ == 0)
{
v___x_2583_ = v___x_2580_;
goto v_reusejp_2582_;
}
else
{
lean_object* v_reuseFailAlloc_2584_; 
v_reuseFailAlloc_2584_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2584_, 0, v_a_2578_);
v___x_2583_ = v_reuseFailAlloc_2584_;
goto v_reusejp_2582_;
}
v_reusejp_2582_:
{
return v___x_2583_;
}
}
}
}
}
else
{
lean_dec(v_a_2506_);
lean_dec(v_val_2504_);
lean_del_object(v___x_2500_);
lean_dec(v_fst_2497_);
lean_dec(v_fst_2495_);
v___y_2442_ = v_isEq_2485_;
v_isHEq_2443_ = v___x_2299_;
v___y_2444_ = v___y_2486_;
v___y_2445_ = v___y_2487_;
v___y_2446_ = v___y_2488_;
v___y_2447_ = v___y_2489_;
goto v___jp_2441_;
}
}
else
{
lean_object* v_a_2587_; lean_object* v___x_2589_; uint8_t v_isShared_2590_; uint8_t v_isSharedCheck_2594_; 
lean_dec(v_val_2504_);
lean_del_object(v___x_2500_);
lean_dec(v_fst_2497_);
lean_dec(v_fst_2495_);
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2587_ = lean_ctor_get(v___x_2505_, 0);
v_isSharedCheck_2594_ = !lean_is_exclusive(v___x_2505_);
if (v_isSharedCheck_2594_ == 0)
{
v___x_2589_ = v___x_2505_;
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
else
{
lean_inc(v_a_2587_);
lean_dec(v___x_2505_);
v___x_2589_ = lean_box(0);
v_isShared_2590_ = v_isSharedCheck_2594_;
goto v_resetjp_2588_;
}
v_resetjp_2588_:
{
lean_object* v___x_2592_; 
if (v_isShared_2590_ == 0)
{
v___x_2592_ = v___x_2589_;
goto v_reusejp_2591_;
}
else
{
lean_object* v_reuseFailAlloc_2593_; 
v_reuseFailAlloc_2593_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2593_, 0, v_a_2587_);
v___x_2592_ = v_reuseFailAlloc_2593_;
goto v_reusejp_2591_;
}
v_reusejp_2591_:
{
return v___x_2592_;
}
}
}
}
else
{
lean_dec(v_a_2503_);
lean_del_object(v___x_2500_);
lean_dec(v_snd_2498_);
lean_dec(v_fst_2497_);
lean_dec(v_fst_2495_);
v___y_2442_ = v_isEq_2485_;
v_isHEq_2443_ = v___x_2299_;
v___y_2444_ = v___y_2486_;
v___y_2445_ = v___y_2487_;
v___y_2446_ = v___y_2488_;
v___y_2447_ = v___y_2489_;
goto v___jp_2441_;
}
}
else
{
lean_object* v_a_2595_; lean_object* v___x_2597_; uint8_t v_isShared_2598_; uint8_t v_isSharedCheck_2602_; 
lean_del_object(v___x_2500_);
lean_dec(v_snd_2498_);
lean_dec(v_fst_2497_);
lean_dec(v_fst_2495_);
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2595_ = lean_ctor_get(v___x_2502_, 0);
v_isSharedCheck_2602_ = !lean_is_exclusive(v___x_2502_);
if (v_isSharedCheck_2602_ == 0)
{
v___x_2597_ = v___x_2502_;
v_isShared_2598_ = v_isSharedCheck_2602_;
goto v_resetjp_2596_;
}
else
{
lean_inc(v_a_2595_);
lean_dec(v___x_2502_);
v___x_2597_ = lean_box(0);
v_isShared_2598_ = v_isSharedCheck_2602_;
goto v_resetjp_2596_;
}
v_resetjp_2596_:
{
lean_object* v___x_2600_; 
if (v_isShared_2598_ == 0)
{
v___x_2600_ = v___x_2597_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2601_; 
v_reuseFailAlloc_2601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2601_, 0, v_a_2595_);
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
}
else
{
lean_dec(v_a_2491_);
v___y_2442_ = v_isEq_2485_;
v_isHEq_2443_ = v___x_2352_;
v___y_2444_ = v___y_2486_;
v___y_2445_ = v___y_2487_;
v___y_2446_ = v___y_2488_;
v___y_2447_ = v___y_2489_;
goto v___jp_2441_;
}
}
else
{
lean_object* v_a_2604_; lean_object* v___x_2606_; uint8_t v_isShared_2607_; uint8_t v_isSharedCheck_2611_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2604_ = lean_ctor_get(v___x_2490_, 0);
v_isSharedCheck_2611_ = !lean_is_exclusive(v___x_2490_);
if (v_isSharedCheck_2611_ == 0)
{
v___x_2606_ = v___x_2490_;
v_isShared_2607_ = v_isSharedCheck_2611_;
goto v_resetjp_2605_;
}
else
{
lean_inc(v_a_2604_);
lean_dec(v___x_2490_);
v___x_2606_ = lean_box(0);
v_isShared_2607_ = v_isSharedCheck_2611_;
goto v_resetjp_2605_;
}
v_resetjp_2605_:
{
lean_object* v___x_2609_; 
if (v_isShared_2607_ == 0)
{
v___x_2609_ = v___x_2606_;
goto v_reusejp_2608_;
}
else
{
lean_object* v_reuseFailAlloc_2610_; 
v_reuseFailAlloc_2610_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2610_, 0, v_a_2604_);
v___x_2609_ = v_reuseFailAlloc_2610_;
goto v_reusejp_2608_;
}
v_reusejp_2608_:
{
return v___x_2609_;
}
}
}
}
v___jp_2612_:
{
lean_object* v___x_2617_; 
lean_inc_ref(v___x_2353_);
v___x_2617_ = l_Lean_Meta_matchEq_x3f(v___x_2353_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
if (lean_ptr_tag(v___x_2617_) == 0)
{
lean_object* v_a_2618_; 
v_a_2618_ = lean_ctor_get(v___x_2617_, 0);
lean_inc(v_a_2618_);
lean_dec_ref_known(v___x_2617_, 1);
if (lean_obj_tag(v_a_2618_) == 1)
{
lean_object* v_val_2619_; lean_object* v_snd_2620_; lean_object* v_fst_2621_; lean_object* v_snd_2622_; lean_object* v___x_2624_; uint8_t v_isShared_2625_; uint8_t v_isSharedCheck_2706_; 
v_val_2619_ = lean_ctor_get(v_a_2618_, 0);
lean_inc(v_val_2619_);
lean_dec_ref_known(v_a_2618_, 1);
v_snd_2620_ = lean_ctor_get(v_val_2619_, 1);
lean_inc(v_snd_2620_);
lean_dec(v_val_2619_);
v_fst_2621_ = lean_ctor_get(v_snd_2620_, 0);
v_snd_2622_ = lean_ctor_get(v_snd_2620_, 1);
v_isSharedCheck_2706_ = !lean_is_exclusive(v_snd_2620_);
if (v_isSharedCheck_2706_ == 0)
{
v___x_2624_ = v_snd_2620_;
v_isShared_2625_ = v_isSharedCheck_2706_;
goto v_resetjp_2623_;
}
else
{
lean_inc(v_snd_2622_);
lean_inc(v_fst_2621_);
lean_dec(v_snd_2620_);
v___x_2624_ = lean_box(0);
v_isShared_2625_ = v_isSharedCheck_2706_;
goto v_resetjp_2623_;
}
v_resetjp_2623_:
{
lean_object* v___x_2626_; 
v___x_2626_ = l_Lean_Meta_matchConstructorApp_x3f(v_fst_2621_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
if (lean_ptr_tag(v___x_2626_) == 0)
{
lean_object* v_a_2627_; 
v_a_2627_ = lean_ctor_get(v___x_2626_, 0);
lean_inc(v_a_2627_);
lean_dec_ref_known(v___x_2626_, 1);
if (lean_obj_tag(v_a_2627_) == 1)
{
lean_object* v_val_2628_; lean_object* v___x_2629_; 
v_val_2628_ = lean_ctor_get(v_a_2627_, 0);
lean_inc(v_val_2628_);
lean_dec_ref_known(v_a_2627_, 1);
v___x_2629_ = l_Lean_Meta_matchConstructorApp_x3f(v_snd_2622_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
if (lean_ptr_tag(v___x_2629_) == 0)
{
lean_object* v_a_2630_; 
v_a_2630_ = lean_ctor_get(v___x_2629_, 0);
lean_inc(v_a_2630_);
lean_dec_ref_known(v___x_2629_, 1);
if (lean_obj_tag(v_a_2630_) == 1)
{
lean_object* v_val_2631_; lean_object* v___x_2633_; uint8_t v_isShared_2634_; uint8_t v_isSharedCheck_2689_; 
v_val_2631_ = lean_ctor_get(v_a_2630_, 0);
v_isSharedCheck_2689_ = !lean_is_exclusive(v_a_2630_);
if (v_isSharedCheck_2689_ == 0)
{
v___x_2633_ = v_a_2630_;
v_isShared_2634_ = v_isSharedCheck_2689_;
goto v_resetjp_2632_;
}
else
{
lean_inc(v_val_2631_);
lean_dec(v_a_2630_);
v___x_2633_ = lean_box(0);
v_isShared_2634_ = v_isSharedCheck_2689_;
goto v_resetjp_2632_;
}
v_resetjp_2632_:
{
lean_object* v_toConstantVal_2635_; lean_object* v_induct_2636_; lean_object* v___x_2637_; 
v_toConstantVal_2635_ = lean_ctor_get(v_val_2628_, 0);
lean_inc_ref(v_toConstantVal_2635_);
v_induct_2636_ = lean_ctor_get(v_val_2628_, 1);
lean_inc(v_induct_2636_);
lean_dec(v_val_2628_);
v___x_2637_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_2636_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
if (lean_ptr_tag(v___x_2637_) == 0)
{
lean_object* v_toConstantVal_2638_; lean_object* v_a_2639_; lean_object* v_name_2640_; lean_object* v_name_2641_; uint8_t v___x_2642_; 
v_toConstantVal_2638_ = lean_ctor_get(v_val_2631_, 0);
lean_inc_ref(v_toConstantVal_2638_);
lean_dec(v_val_2631_);
v_a_2639_ = lean_ctor_get(v___x_2637_, 0);
lean_inc(v_a_2639_);
lean_dec_ref_known(v___x_2637_, 1);
v_name_2640_ = lean_ctor_get(v_toConstantVal_2635_, 0);
lean_inc(v_name_2640_);
lean_dec_ref(v_toConstantVal_2635_);
v_name_2641_ = lean_ctor_get(v_toConstantVal_2638_, 0);
lean_inc(v_name_2641_);
lean_dec_ref(v_toConstantVal_2638_);
v___x_2642_ = lean_name_eq(v_name_2640_, v_name_2641_);
lean_dec(v_name_2641_);
lean_dec(v_name_2640_);
if (v___x_2642_ == 0)
{
uint8_t v___x_2643_; 
v___x_2643_ = lean_unbox(v_a_2639_);
lean_dec(v_a_2639_);
if (v___x_2643_ == 0)
{
lean_del_object(v___x_2633_);
lean_del_object(v___x_2624_);
v_isEq_2485_ = v___x_2299_;
v___y_2486_ = v___y_2613_;
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___y_2615_;
v___y_2489_ = v___y_2616_;
goto v___jp_2484_;
}
else
{
lean_object* v___x_2644_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec_ref(v_config_2288_);
lean_inc(v_mvarId_2289_);
v___x_2644_ = l_Lean_MVarId_getType(v_mvarId_2289_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
if (lean_ptr_tag(v___x_2644_) == 0)
{
lean_object* v_a_2645_; lean_object* v___x_2646_; lean_object* v___x_2647_; 
v_a_2645_ = lean_ctor_get(v___x_2644_, 0);
lean_inc(v_a_2645_);
lean_dec_ref_known(v___x_2644_, 1);
v___x_2646_ = l_Lean_LocalDecl_toExpr(v_val_2320_);
v___x_2647_ = l_Lean_Meta_mkNoConfusion(v_a_2645_, v___x_2646_, v___y_2613_, v___y_2614_, v___y_2615_, v___y_2616_);
if (lean_ptr_tag(v___x_2647_) == 0)
{
lean_object* v_a_2648_; lean_object* v___x_2649_; 
v_a_2648_ = lean_ctor_get(v___x_2647_, 0);
lean_inc(v_a_2648_);
lean_dec_ref_known(v___x_2647_, 1);
v___x_2649_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2289_, v_a_2648_, v___y_2614_);
if (lean_ptr_tag(v___x_2649_) == 0)
{
lean_object* v___x_2650_; lean_object* v___x_2652_; 
lean_dec_ref_known(v___x_2649_, 1);
v___x_2650_ = lean_box(v___x_2299_);
if (v_isShared_2634_ == 0)
{
lean_ctor_set(v___x_2633_, 0, v___x_2650_);
v___x_2652_ = v___x_2633_;
goto v_reusejp_2651_;
}
else
{
lean_object* v_reuseFailAlloc_2656_; 
v_reuseFailAlloc_2656_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2656_, 0, v___x_2650_);
v___x_2652_ = v_reuseFailAlloc_2656_;
goto v_reusejp_2651_;
}
v_reusejp_2651_:
{
lean_object* v___x_2654_; 
if (v_isShared_2625_ == 0)
{
lean_ctor_set(v___x_2624_, 1, v___x_2324_);
lean_ctor_set(v___x_2624_, 0, v___x_2652_);
v___x_2654_ = v___x_2624_;
goto v_reusejp_2653_;
}
else
{
lean_object* v_reuseFailAlloc_2655_; 
v_reuseFailAlloc_2655_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2655_, 0, v___x_2652_);
lean_ctor_set(v_reuseFailAlloc_2655_, 1, v___x_2324_);
v___x_2654_ = v_reuseFailAlloc_2655_;
goto v_reusejp_2653_;
}
v_reusejp_2653_:
{
v_a_2306_ = v___x_2654_;
goto v___jp_2305_;
}
}
}
else
{
lean_object* v_a_2657_; lean_object* v___x_2659_; uint8_t v_isShared_2660_; uint8_t v_isSharedCheck_2664_; 
lean_del_object(v___x_2633_);
lean_del_object(v___x_2624_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2657_ = lean_ctor_get(v___x_2649_, 0);
v_isSharedCheck_2664_ = !lean_is_exclusive(v___x_2649_);
if (v_isSharedCheck_2664_ == 0)
{
v___x_2659_ = v___x_2649_;
v_isShared_2660_ = v_isSharedCheck_2664_;
goto v_resetjp_2658_;
}
else
{
lean_inc(v_a_2657_);
lean_dec(v___x_2649_);
v___x_2659_ = lean_box(0);
v_isShared_2660_ = v_isSharedCheck_2664_;
goto v_resetjp_2658_;
}
v_resetjp_2658_:
{
lean_object* v___x_2662_; 
if (v_isShared_2660_ == 0)
{
v___x_2662_ = v___x_2659_;
goto v_reusejp_2661_;
}
else
{
lean_object* v_reuseFailAlloc_2663_; 
v_reuseFailAlloc_2663_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2663_, 0, v_a_2657_);
v___x_2662_ = v_reuseFailAlloc_2663_;
goto v_reusejp_2661_;
}
v_reusejp_2661_:
{
return v___x_2662_;
}
}
}
}
else
{
lean_object* v_a_2665_; lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2672_; 
lean_del_object(v___x_2633_);
lean_del_object(v___x_2624_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2665_ = lean_ctor_get(v___x_2647_, 0);
v_isSharedCheck_2672_ = !lean_is_exclusive(v___x_2647_);
if (v_isSharedCheck_2672_ == 0)
{
v___x_2667_ = v___x_2647_;
v_isShared_2668_ = v_isSharedCheck_2672_;
goto v_resetjp_2666_;
}
else
{
lean_inc(v_a_2665_);
lean_dec(v___x_2647_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2672_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
lean_object* v___x_2670_; 
if (v_isShared_2668_ == 0)
{
v___x_2670_ = v___x_2667_;
goto v_reusejp_2669_;
}
else
{
lean_object* v_reuseFailAlloc_2671_; 
v_reuseFailAlloc_2671_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2671_, 0, v_a_2665_);
v___x_2670_ = v_reuseFailAlloc_2671_;
goto v_reusejp_2669_;
}
v_reusejp_2669_:
{
return v___x_2670_;
}
}
}
}
else
{
lean_object* v_a_2673_; lean_object* v___x_2675_; uint8_t v_isShared_2676_; uint8_t v_isSharedCheck_2680_; 
lean_del_object(v___x_2633_);
lean_del_object(v___x_2624_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2673_ = lean_ctor_get(v___x_2644_, 0);
v_isSharedCheck_2680_ = !lean_is_exclusive(v___x_2644_);
if (v_isSharedCheck_2680_ == 0)
{
v___x_2675_ = v___x_2644_;
v_isShared_2676_ = v_isSharedCheck_2680_;
goto v_resetjp_2674_;
}
else
{
lean_inc(v_a_2673_);
lean_dec(v___x_2644_);
v___x_2675_ = lean_box(0);
v_isShared_2676_ = v_isSharedCheck_2680_;
goto v_resetjp_2674_;
}
v_resetjp_2674_:
{
lean_object* v___x_2678_; 
if (v_isShared_2676_ == 0)
{
v___x_2678_ = v___x_2675_;
goto v_reusejp_2677_;
}
else
{
lean_object* v_reuseFailAlloc_2679_; 
v_reuseFailAlloc_2679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2679_, 0, v_a_2673_);
v___x_2678_ = v_reuseFailAlloc_2679_;
goto v_reusejp_2677_;
}
v_reusejp_2677_:
{
return v___x_2678_;
}
}
}
}
}
else
{
lean_dec(v_a_2639_);
lean_del_object(v___x_2633_);
lean_del_object(v___x_2624_);
v_isEq_2485_ = v___x_2299_;
v___y_2486_ = v___y_2613_;
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___y_2615_;
v___y_2489_ = v___y_2616_;
goto v___jp_2484_;
}
}
else
{
lean_object* v_a_2681_; lean_object* v___x_2683_; uint8_t v_isShared_2684_; uint8_t v_isSharedCheck_2688_; 
lean_dec_ref(v_toConstantVal_2635_);
lean_del_object(v___x_2633_);
lean_dec(v_val_2631_);
lean_del_object(v___x_2624_);
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2681_ = lean_ctor_get(v___x_2637_, 0);
v_isSharedCheck_2688_ = !lean_is_exclusive(v___x_2637_);
if (v_isSharedCheck_2688_ == 0)
{
v___x_2683_ = v___x_2637_;
v_isShared_2684_ = v_isSharedCheck_2688_;
goto v_resetjp_2682_;
}
else
{
lean_inc(v_a_2681_);
lean_dec(v___x_2637_);
v___x_2683_ = lean_box(0);
v_isShared_2684_ = v_isSharedCheck_2688_;
goto v_resetjp_2682_;
}
v_resetjp_2682_:
{
lean_object* v___x_2686_; 
if (v_isShared_2684_ == 0)
{
v___x_2686_ = v___x_2683_;
goto v_reusejp_2685_;
}
else
{
lean_object* v_reuseFailAlloc_2687_; 
v_reuseFailAlloc_2687_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2687_, 0, v_a_2681_);
v___x_2686_ = v_reuseFailAlloc_2687_;
goto v_reusejp_2685_;
}
v_reusejp_2685_:
{
return v___x_2686_;
}
}
}
}
}
else
{
lean_dec(v_a_2630_);
lean_dec(v_val_2628_);
lean_del_object(v___x_2624_);
v_isEq_2485_ = v___x_2299_;
v___y_2486_ = v___y_2613_;
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___y_2615_;
v___y_2489_ = v___y_2616_;
goto v___jp_2484_;
}
}
else
{
lean_object* v_a_2690_; lean_object* v___x_2692_; uint8_t v_isShared_2693_; uint8_t v_isSharedCheck_2697_; 
lean_dec(v_val_2628_);
lean_del_object(v___x_2624_);
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2690_ = lean_ctor_get(v___x_2629_, 0);
v_isSharedCheck_2697_ = !lean_is_exclusive(v___x_2629_);
if (v_isSharedCheck_2697_ == 0)
{
v___x_2692_ = v___x_2629_;
v_isShared_2693_ = v_isSharedCheck_2697_;
goto v_resetjp_2691_;
}
else
{
lean_inc(v_a_2690_);
lean_dec(v___x_2629_);
v___x_2692_ = lean_box(0);
v_isShared_2693_ = v_isSharedCheck_2697_;
goto v_resetjp_2691_;
}
v_resetjp_2691_:
{
lean_object* v___x_2695_; 
if (v_isShared_2693_ == 0)
{
v___x_2695_ = v___x_2692_;
goto v_reusejp_2694_;
}
else
{
lean_object* v_reuseFailAlloc_2696_; 
v_reuseFailAlloc_2696_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2696_, 0, v_a_2690_);
v___x_2695_ = v_reuseFailAlloc_2696_;
goto v_reusejp_2694_;
}
v_reusejp_2694_:
{
return v___x_2695_;
}
}
}
}
else
{
lean_dec(v_a_2627_);
lean_del_object(v___x_2624_);
lean_dec(v_snd_2622_);
v_isEq_2485_ = v___x_2299_;
v___y_2486_ = v___y_2613_;
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___y_2615_;
v___y_2489_ = v___y_2616_;
goto v___jp_2484_;
}
}
else
{
lean_object* v_a_2698_; lean_object* v___x_2700_; uint8_t v_isShared_2701_; uint8_t v_isSharedCheck_2705_; 
lean_del_object(v___x_2624_);
lean_dec(v_snd_2622_);
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2698_ = lean_ctor_get(v___x_2626_, 0);
v_isSharedCheck_2705_ = !lean_is_exclusive(v___x_2626_);
if (v_isSharedCheck_2705_ == 0)
{
v___x_2700_ = v___x_2626_;
v_isShared_2701_ = v_isSharedCheck_2705_;
goto v_resetjp_2699_;
}
else
{
lean_inc(v_a_2698_);
lean_dec(v___x_2626_);
v___x_2700_ = lean_box(0);
v_isShared_2701_ = v_isSharedCheck_2705_;
goto v_resetjp_2699_;
}
v_resetjp_2699_:
{
lean_object* v___x_2703_; 
if (v_isShared_2701_ == 0)
{
v___x_2703_ = v___x_2700_;
goto v_reusejp_2702_;
}
else
{
lean_object* v_reuseFailAlloc_2704_; 
v_reuseFailAlloc_2704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2704_, 0, v_a_2698_);
v___x_2703_ = v_reuseFailAlloc_2704_;
goto v_reusejp_2702_;
}
v_reusejp_2702_:
{
return v___x_2703_;
}
}
}
}
}
else
{
lean_dec(v_a_2618_);
v_isEq_2485_ = v___x_2352_;
v___y_2486_ = v___y_2613_;
v___y_2487_ = v___y_2614_;
v___y_2488_ = v___y_2615_;
v___y_2489_ = v___y_2616_;
goto v___jp_2484_;
}
}
else
{
lean_object* v_a_2707_; lean_object* v___x_2709_; uint8_t v_isShared_2710_; uint8_t v_isSharedCheck_2714_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2707_ = lean_ctor_get(v___x_2617_, 0);
v_isSharedCheck_2714_ = !lean_is_exclusive(v___x_2617_);
if (v_isSharedCheck_2714_ == 0)
{
v___x_2709_ = v___x_2617_;
v_isShared_2710_ = v_isSharedCheck_2714_;
goto v_resetjp_2708_;
}
else
{
lean_inc(v_a_2707_);
lean_dec(v___x_2617_);
v___x_2709_ = lean_box(0);
v_isShared_2710_ = v_isSharedCheck_2714_;
goto v_resetjp_2708_;
}
v_resetjp_2708_:
{
lean_object* v___x_2712_; 
if (v_isShared_2710_ == 0)
{
v___x_2712_ = v___x_2709_;
goto v_reusejp_2711_;
}
else
{
lean_object* v_reuseFailAlloc_2713_; 
v_reuseFailAlloc_2713_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2713_, 0, v_a_2707_);
v___x_2712_ = v_reuseFailAlloc_2713_;
goto v_reusejp_2711_;
}
v_reusejp_2711_:
{
return v___x_2712_;
}
}
}
}
v___jp_2715_:
{
lean_object* v___x_2720_; 
lean_inc_ref(v___x_2353_);
v___x_2720_ = l_Lean_refutableHasNotBit_x3f(v___x_2353_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
if (lean_ptr_tag(v___x_2720_) == 0)
{
lean_object* v_a_2721_; 
v_a_2721_ = lean_ctor_get(v___x_2720_, 0);
lean_inc(v_a_2721_);
lean_dec_ref_known(v___x_2720_, 1);
if (lean_obj_tag(v_a_2721_) == 1)
{
lean_object* v_val_2722_; lean_object* v___x_2724_; uint8_t v_isShared_2725_; uint8_t v_isSharedCheck_2761_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec_ref(v_config_2288_);
v_val_2722_ = lean_ctor_get(v_a_2721_, 0);
v_isSharedCheck_2761_ = !lean_is_exclusive(v_a_2721_);
if (v_isSharedCheck_2761_ == 0)
{
v___x_2724_ = v_a_2721_;
v_isShared_2725_ = v_isSharedCheck_2761_;
goto v_resetjp_2723_;
}
else
{
lean_inc(v_val_2722_);
lean_dec(v_a_2721_);
v___x_2724_ = lean_box(0);
v_isShared_2725_ = v_isSharedCheck_2761_;
goto v_resetjp_2723_;
}
v_resetjp_2723_:
{
lean_object* v___x_2726_; 
lean_inc(v_mvarId_2289_);
v___x_2726_ = l_Lean_MVarId_getType(v_mvarId_2289_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
if (lean_ptr_tag(v___x_2726_) == 0)
{
lean_object* v_a_2727_; lean_object* v___x_2728_; lean_object* v___x_2729_; 
v_a_2727_ = lean_ctor_get(v___x_2726_, 0);
lean_inc(v_a_2727_);
lean_dec_ref_known(v___x_2726_, 1);
v___x_2728_ = l_Lean_LocalDecl_toExpr(v_val_2320_);
v___x_2729_ = l_Lean_Meta_mkAbsurd(v_a_2727_, v_val_2722_, v___x_2728_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
if (lean_ptr_tag(v___x_2729_) == 0)
{
lean_object* v_a_2730_; lean_object* v___x_2731_; 
v_a_2730_ = lean_ctor_get(v___x_2729_, 0);
lean_inc(v_a_2730_);
lean_dec_ref_known(v___x_2729_, 1);
v___x_2731_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2289_, v_a_2730_, v___y_2717_);
if (lean_ptr_tag(v___x_2731_) == 0)
{
lean_object* v___x_2732_; lean_object* v___x_2734_; 
lean_dec_ref_known(v___x_2731_, 1);
v___x_2732_ = lean_box(v___x_2299_);
if (v_isShared_2725_ == 0)
{
lean_ctor_set(v___x_2724_, 0, v___x_2732_);
v___x_2734_ = v___x_2724_;
goto v_reusejp_2733_;
}
else
{
lean_object* v_reuseFailAlloc_2736_; 
v_reuseFailAlloc_2736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2736_, 0, v___x_2732_);
v___x_2734_ = v_reuseFailAlloc_2736_;
goto v_reusejp_2733_;
}
v_reusejp_2733_:
{
lean_object* v___x_2735_; 
v___x_2735_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2735_, 0, v___x_2734_);
lean_ctor_set(v___x_2735_, 1, v___x_2324_);
v_a_2306_ = v___x_2735_;
goto v___jp_2305_;
}
}
else
{
lean_object* v_a_2737_; lean_object* v___x_2739_; uint8_t v_isShared_2740_; uint8_t v_isSharedCheck_2744_; 
lean_del_object(v___x_2724_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2737_ = lean_ctor_get(v___x_2731_, 0);
v_isSharedCheck_2744_ = !lean_is_exclusive(v___x_2731_);
if (v_isSharedCheck_2744_ == 0)
{
v___x_2739_ = v___x_2731_;
v_isShared_2740_ = v_isSharedCheck_2744_;
goto v_resetjp_2738_;
}
else
{
lean_inc(v_a_2737_);
lean_dec(v___x_2731_);
v___x_2739_ = lean_box(0);
v_isShared_2740_ = v_isSharedCheck_2744_;
goto v_resetjp_2738_;
}
v_resetjp_2738_:
{
lean_object* v___x_2742_; 
if (v_isShared_2740_ == 0)
{
v___x_2742_ = v___x_2739_;
goto v_reusejp_2741_;
}
else
{
lean_object* v_reuseFailAlloc_2743_; 
v_reuseFailAlloc_2743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2743_, 0, v_a_2737_);
v___x_2742_ = v_reuseFailAlloc_2743_;
goto v_reusejp_2741_;
}
v_reusejp_2741_:
{
return v___x_2742_;
}
}
}
}
else
{
lean_object* v_a_2745_; lean_object* v___x_2747_; uint8_t v_isShared_2748_; uint8_t v_isSharedCheck_2752_; 
lean_del_object(v___x_2724_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2745_ = lean_ctor_get(v___x_2729_, 0);
v_isSharedCheck_2752_ = !lean_is_exclusive(v___x_2729_);
if (v_isSharedCheck_2752_ == 0)
{
v___x_2747_ = v___x_2729_;
v_isShared_2748_ = v_isSharedCheck_2752_;
goto v_resetjp_2746_;
}
else
{
lean_inc(v_a_2745_);
lean_dec(v___x_2729_);
v___x_2747_ = lean_box(0);
v_isShared_2748_ = v_isSharedCheck_2752_;
goto v_resetjp_2746_;
}
v_resetjp_2746_:
{
lean_object* v___x_2750_; 
if (v_isShared_2748_ == 0)
{
v___x_2750_ = v___x_2747_;
goto v_reusejp_2749_;
}
else
{
lean_object* v_reuseFailAlloc_2751_; 
v_reuseFailAlloc_2751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2751_, 0, v_a_2745_);
v___x_2750_ = v_reuseFailAlloc_2751_;
goto v_reusejp_2749_;
}
v_reusejp_2749_:
{
return v___x_2750_;
}
}
}
}
else
{
lean_object* v_a_2753_; lean_object* v___x_2755_; uint8_t v_isShared_2756_; uint8_t v_isSharedCheck_2760_; 
lean_del_object(v___x_2724_);
lean_dec(v_val_2722_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2753_ = lean_ctor_get(v___x_2726_, 0);
v_isSharedCheck_2760_ = !lean_is_exclusive(v___x_2726_);
if (v_isSharedCheck_2760_ == 0)
{
v___x_2755_ = v___x_2726_;
v_isShared_2756_ = v_isSharedCheck_2760_;
goto v_resetjp_2754_;
}
else
{
lean_inc(v_a_2753_);
lean_dec(v___x_2726_);
v___x_2755_ = lean_box(0);
v_isShared_2756_ = v_isSharedCheck_2760_;
goto v_resetjp_2754_;
}
v_resetjp_2754_:
{
lean_object* v___x_2758_; 
if (v_isShared_2756_ == 0)
{
v___x_2758_ = v___x_2755_;
goto v_reusejp_2757_;
}
else
{
lean_object* v_reuseFailAlloc_2759_; 
v_reuseFailAlloc_2759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2759_, 0, v_a_2753_);
v___x_2758_ = v_reuseFailAlloc_2759_;
goto v_reusejp_2757_;
}
v_reusejp_2757_:
{
return v___x_2758_;
}
}
}
}
}
else
{
lean_object* v___x_2762_; 
lean_dec(v_a_2721_);
lean_inc_ref(v___x_2353_);
v___x_2762_ = l_Lean_Meta_matchNe_x3f(v___x_2353_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
if (lean_ptr_tag(v___x_2762_) == 0)
{
lean_object* v_a_2763_; 
v_a_2763_ = lean_ctor_get(v___x_2762_, 0);
lean_inc(v_a_2763_);
lean_dec_ref_known(v___x_2762_, 1);
if (lean_obj_tag(v_a_2763_) == 1)
{
lean_object* v_val_2764_; lean_object* v___x_2766_; uint8_t v_isShared_2767_; uint8_t v_isSharedCheck_2833_; 
v_val_2764_ = lean_ctor_get(v_a_2763_, 0);
v_isSharedCheck_2833_ = !lean_is_exclusive(v_a_2763_);
if (v_isSharedCheck_2833_ == 0)
{
v___x_2766_ = v_a_2763_;
v_isShared_2767_ = v_isSharedCheck_2833_;
goto v_resetjp_2765_;
}
else
{
lean_inc(v_val_2764_);
lean_dec(v_a_2763_);
v___x_2766_ = lean_box(0);
v_isShared_2767_ = v_isSharedCheck_2833_;
goto v_resetjp_2765_;
}
v_resetjp_2765_:
{
lean_object* v_snd_2768_; lean_object* v_fst_2769_; lean_object* v_snd_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2832_; 
v_snd_2768_ = lean_ctor_get(v_val_2764_, 1);
lean_inc(v_snd_2768_);
lean_dec(v_val_2764_);
v_fst_2769_ = lean_ctor_get(v_snd_2768_, 0);
v_snd_2770_ = lean_ctor_get(v_snd_2768_, 1);
v_isSharedCheck_2832_ = !lean_is_exclusive(v_snd_2768_);
if (v_isSharedCheck_2832_ == 0)
{
v___x_2772_ = v_snd_2768_;
v_isShared_2773_ = v_isSharedCheck_2832_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_snd_2770_);
lean_inc(v_fst_2769_);
lean_dec(v_snd_2768_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2832_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
lean_object* v___x_2774_; 
lean_inc(v_fst_2769_);
v___x_2774_ = l_Lean_Meta_isExprDefEq(v_fst_2769_, v_snd_2770_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
if (lean_ptr_tag(v___x_2774_) == 0)
{
lean_object* v_a_2775_; uint8_t v___x_2776_; 
v_a_2775_ = lean_ctor_get(v___x_2774_, 0);
lean_inc(v_a_2775_);
lean_dec_ref_known(v___x_2774_, 1);
v___x_2776_ = lean_unbox(v_a_2775_);
lean_dec(v_a_2775_);
if (v___x_2776_ == 0)
{
lean_del_object(v___x_2772_);
lean_dec(v_fst_2769_);
lean_del_object(v___x_2766_);
v___y_2613_ = v___y_2716_;
v___y_2614_ = v___y_2717_;
v___y_2615_ = v___y_2718_;
v___y_2616_ = v___y_2719_;
goto v___jp_2612_;
}
else
{
lean_object* v___x_2777_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec_ref(v_config_2288_);
lean_inc(v_mvarId_2289_);
v___x_2777_ = l_Lean_MVarId_getType(v_mvarId_2289_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
if (lean_ptr_tag(v___x_2777_) == 0)
{
lean_object* v_a_2778_; lean_object* v___x_2779_; 
v_a_2778_ = lean_ctor_get(v___x_2777_, 0);
lean_inc(v_a_2778_);
lean_dec_ref_known(v___x_2777_, 1);
v___x_2779_ = l_Lean_Meta_mkEqRefl(v_fst_2769_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
if (lean_ptr_tag(v___x_2779_) == 0)
{
lean_object* v_a_2780_; lean_object* v___x_2781_; lean_object* v___x_2782_; 
v_a_2780_ = lean_ctor_get(v___x_2779_, 0);
lean_inc(v_a_2780_);
lean_dec_ref_known(v___x_2779_, 1);
v___x_2781_ = l_Lean_LocalDecl_toExpr(v_val_2320_);
v___x_2782_ = l_Lean_Meta_mkAbsurd(v_a_2778_, v_a_2780_, v___x_2781_, v___y_2716_, v___y_2717_, v___y_2718_, v___y_2719_);
if (lean_ptr_tag(v___x_2782_) == 0)
{
lean_object* v_a_2783_; lean_object* v___x_2784_; 
v_a_2783_ = lean_ctor_get(v___x_2782_, 0);
lean_inc(v_a_2783_);
lean_dec_ref_known(v___x_2782_, 1);
v___x_2784_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2289_, v_a_2783_, v___y_2717_);
if (lean_ptr_tag(v___x_2784_) == 0)
{
lean_object* v___x_2785_; lean_object* v___x_2787_; 
lean_dec_ref_known(v___x_2784_, 1);
v___x_2785_ = lean_box(v___x_2299_);
if (v_isShared_2767_ == 0)
{
lean_ctor_set(v___x_2766_, 0, v___x_2785_);
v___x_2787_ = v___x_2766_;
goto v_reusejp_2786_;
}
else
{
lean_object* v_reuseFailAlloc_2791_; 
v_reuseFailAlloc_2791_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2791_, 0, v___x_2785_);
v___x_2787_ = v_reuseFailAlloc_2791_;
goto v_reusejp_2786_;
}
v_reusejp_2786_:
{
lean_object* v___x_2789_; 
if (v_isShared_2773_ == 0)
{
lean_ctor_set(v___x_2772_, 1, v___x_2324_);
lean_ctor_set(v___x_2772_, 0, v___x_2787_);
v___x_2789_ = v___x_2772_;
goto v_reusejp_2788_;
}
else
{
lean_object* v_reuseFailAlloc_2790_; 
v_reuseFailAlloc_2790_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2790_, 0, v___x_2787_);
lean_ctor_set(v_reuseFailAlloc_2790_, 1, v___x_2324_);
v___x_2789_ = v_reuseFailAlloc_2790_;
goto v_reusejp_2788_;
}
v_reusejp_2788_:
{
v_a_2306_ = v___x_2789_;
goto v___jp_2305_;
}
}
}
else
{
lean_object* v_a_2792_; lean_object* v___x_2794_; uint8_t v_isShared_2795_; uint8_t v_isSharedCheck_2799_; 
lean_del_object(v___x_2772_);
lean_del_object(v___x_2766_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2792_ = lean_ctor_get(v___x_2784_, 0);
v_isSharedCheck_2799_ = !lean_is_exclusive(v___x_2784_);
if (v_isSharedCheck_2799_ == 0)
{
v___x_2794_ = v___x_2784_;
v_isShared_2795_ = v_isSharedCheck_2799_;
goto v_resetjp_2793_;
}
else
{
lean_inc(v_a_2792_);
lean_dec(v___x_2784_);
v___x_2794_ = lean_box(0);
v_isShared_2795_ = v_isSharedCheck_2799_;
goto v_resetjp_2793_;
}
v_resetjp_2793_:
{
lean_object* v___x_2797_; 
if (v_isShared_2795_ == 0)
{
v___x_2797_ = v___x_2794_;
goto v_reusejp_2796_;
}
else
{
lean_object* v_reuseFailAlloc_2798_; 
v_reuseFailAlloc_2798_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2798_, 0, v_a_2792_);
v___x_2797_ = v_reuseFailAlloc_2798_;
goto v_reusejp_2796_;
}
v_reusejp_2796_:
{
return v___x_2797_;
}
}
}
}
else
{
lean_object* v_a_2800_; lean_object* v___x_2802_; uint8_t v_isShared_2803_; uint8_t v_isSharedCheck_2807_; 
lean_del_object(v___x_2772_);
lean_del_object(v___x_2766_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2800_ = lean_ctor_get(v___x_2782_, 0);
v_isSharedCheck_2807_ = !lean_is_exclusive(v___x_2782_);
if (v_isSharedCheck_2807_ == 0)
{
v___x_2802_ = v___x_2782_;
v_isShared_2803_ = v_isSharedCheck_2807_;
goto v_resetjp_2801_;
}
else
{
lean_inc(v_a_2800_);
lean_dec(v___x_2782_);
v___x_2802_ = lean_box(0);
v_isShared_2803_ = v_isSharedCheck_2807_;
goto v_resetjp_2801_;
}
v_resetjp_2801_:
{
lean_object* v___x_2805_; 
if (v_isShared_2803_ == 0)
{
v___x_2805_ = v___x_2802_;
goto v_reusejp_2804_;
}
else
{
lean_object* v_reuseFailAlloc_2806_; 
v_reuseFailAlloc_2806_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2806_, 0, v_a_2800_);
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
else
{
lean_object* v_a_2808_; lean_object* v___x_2810_; uint8_t v_isShared_2811_; uint8_t v_isSharedCheck_2815_; 
lean_dec(v_a_2778_);
lean_del_object(v___x_2772_);
lean_del_object(v___x_2766_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2808_ = lean_ctor_get(v___x_2779_, 0);
v_isSharedCheck_2815_ = !lean_is_exclusive(v___x_2779_);
if (v_isSharedCheck_2815_ == 0)
{
v___x_2810_ = v___x_2779_;
v_isShared_2811_ = v_isSharedCheck_2815_;
goto v_resetjp_2809_;
}
else
{
lean_inc(v_a_2808_);
lean_dec(v___x_2779_);
v___x_2810_ = lean_box(0);
v_isShared_2811_ = v_isSharedCheck_2815_;
goto v_resetjp_2809_;
}
v_resetjp_2809_:
{
lean_object* v___x_2813_; 
if (v_isShared_2811_ == 0)
{
v___x_2813_ = v___x_2810_;
goto v_reusejp_2812_;
}
else
{
lean_object* v_reuseFailAlloc_2814_; 
v_reuseFailAlloc_2814_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2814_, 0, v_a_2808_);
v___x_2813_ = v_reuseFailAlloc_2814_;
goto v_reusejp_2812_;
}
v_reusejp_2812_:
{
return v___x_2813_;
}
}
}
}
else
{
lean_object* v_a_2816_; lean_object* v___x_2818_; uint8_t v_isShared_2819_; uint8_t v_isSharedCheck_2823_; 
lean_del_object(v___x_2772_);
lean_dec(v_fst_2769_);
lean_del_object(v___x_2766_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
v_a_2816_ = lean_ctor_get(v___x_2777_, 0);
v_isSharedCheck_2823_ = !lean_is_exclusive(v___x_2777_);
if (v_isSharedCheck_2823_ == 0)
{
v___x_2818_ = v___x_2777_;
v_isShared_2819_ = v_isSharedCheck_2823_;
goto v_resetjp_2817_;
}
else
{
lean_inc(v_a_2816_);
lean_dec(v___x_2777_);
v___x_2818_ = lean_box(0);
v_isShared_2819_ = v_isSharedCheck_2823_;
goto v_resetjp_2817_;
}
v_resetjp_2817_:
{
lean_object* v___x_2821_; 
if (v_isShared_2819_ == 0)
{
v___x_2821_ = v___x_2818_;
goto v_reusejp_2820_;
}
else
{
lean_object* v_reuseFailAlloc_2822_; 
v_reuseFailAlloc_2822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2822_, 0, v_a_2816_);
v___x_2821_ = v_reuseFailAlloc_2822_;
goto v_reusejp_2820_;
}
v_reusejp_2820_:
{
return v___x_2821_;
}
}
}
}
}
else
{
lean_object* v_a_2824_; lean_object* v___x_2826_; uint8_t v_isShared_2827_; uint8_t v_isSharedCheck_2831_; 
lean_del_object(v___x_2772_);
lean_dec(v_fst_2769_);
lean_del_object(v___x_2766_);
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2824_ = lean_ctor_get(v___x_2774_, 0);
v_isSharedCheck_2831_ = !lean_is_exclusive(v___x_2774_);
if (v_isSharedCheck_2831_ == 0)
{
v___x_2826_ = v___x_2774_;
v_isShared_2827_ = v_isSharedCheck_2831_;
goto v_resetjp_2825_;
}
else
{
lean_inc(v_a_2824_);
lean_dec(v___x_2774_);
v___x_2826_ = lean_box(0);
v_isShared_2827_ = v_isSharedCheck_2831_;
goto v_resetjp_2825_;
}
v_resetjp_2825_:
{
lean_object* v___x_2829_; 
if (v_isShared_2827_ == 0)
{
v___x_2829_ = v___x_2826_;
goto v_reusejp_2828_;
}
else
{
lean_object* v_reuseFailAlloc_2830_; 
v_reuseFailAlloc_2830_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2830_, 0, v_a_2824_);
v___x_2829_ = v_reuseFailAlloc_2830_;
goto v_reusejp_2828_;
}
v_reusejp_2828_:
{
return v___x_2829_;
}
}
}
}
}
}
else
{
lean_dec(v_a_2763_);
v___y_2613_ = v___y_2716_;
v___y_2614_ = v___y_2717_;
v___y_2615_ = v___y_2718_;
v___y_2616_ = v___y_2719_;
goto v___jp_2612_;
}
}
else
{
lean_object* v_a_2834_; lean_object* v___x_2836_; uint8_t v_isShared_2837_; uint8_t v_isSharedCheck_2841_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2834_ = lean_ctor_get(v___x_2762_, 0);
v_isSharedCheck_2841_ = !lean_is_exclusive(v___x_2762_);
if (v_isSharedCheck_2841_ == 0)
{
v___x_2836_ = v___x_2762_;
v_isShared_2837_ = v_isSharedCheck_2841_;
goto v_resetjp_2835_;
}
else
{
lean_inc(v_a_2834_);
lean_dec(v___x_2762_);
v___x_2836_ = lean_box(0);
v_isShared_2837_ = v_isSharedCheck_2841_;
goto v_resetjp_2835_;
}
v_resetjp_2835_:
{
lean_object* v___x_2839_; 
if (v_isShared_2837_ == 0)
{
v___x_2839_ = v___x_2836_;
goto v_reusejp_2838_;
}
else
{
lean_object* v_reuseFailAlloc_2840_; 
v_reuseFailAlloc_2840_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2840_, 0, v_a_2834_);
v___x_2839_ = v_reuseFailAlloc_2840_;
goto v_reusejp_2838_;
}
v_reusejp_2838_:
{
return v___x_2839_;
}
}
}
}
}
else
{
lean_object* v_a_2842_; lean_object* v___x_2844_; uint8_t v_isShared_2845_; uint8_t v_isSharedCheck_2849_; 
lean_dec_ref(v___x_2353_);
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2842_ = lean_ctor_get(v___x_2720_, 0);
v_isSharedCheck_2849_ = !lean_is_exclusive(v___x_2720_);
if (v_isSharedCheck_2849_ == 0)
{
v___x_2844_ = v___x_2720_;
v_isShared_2845_ = v_isSharedCheck_2849_;
goto v_resetjp_2843_;
}
else
{
lean_inc(v_a_2842_);
lean_dec(v___x_2720_);
v___x_2844_ = lean_box(0);
v_isShared_2845_ = v_isSharedCheck_2849_;
goto v_resetjp_2843_;
}
v_resetjp_2843_:
{
lean_object* v___x_2847_; 
if (v_isShared_2845_ == 0)
{
v___x_2847_ = v___x_2844_;
goto v_reusejp_2846_;
}
else
{
lean_object* v_reuseFailAlloc_2848_; 
v_reuseFailAlloc_2848_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2848_, 0, v_a_2842_);
v___x_2847_ = v_reuseFailAlloc_2848_;
goto v_reusejp_2846_;
}
v_reusejp_2846_:
{
return v___x_2847_;
}
}
}
}
}
else
{
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2314_ = v___x_2325_;
goto v___jp_2313_;
}
v___jp_2326_:
{
uint8_t v_emptyType_2333_; 
v_emptyType_2333_ = lean_ctor_get_uint8(v_config_2288_, sizeof(void*)*1 + 1);
if (v_emptyType_2333_ == 0)
{
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2314_ = v___x_2325_;
goto v___jp_2313_;
}
else
{
if (v___y_2328_ == 0)
{
if (v___y_2327_ == 0)
{
lean_object* v_searchFuel_2334_; lean_object* v___x_2335_; lean_object* v___x_2336_; 
v_searchFuel_2334_ = lean_ctor_get(v_config_2288_, 0);
v___x_2335_ = l_Lean_LocalDecl_fvarId(v_val_2320_);
lean_dec(v_val_2320_);
lean_inc(v_searchFuel_2334_);
lean_inc(v_mvarId_2289_);
v___x_2336_ = l_Lean_Meta_elimEmptyInductive(v_mvarId_2289_, v___x_2335_, v_searchFuel_2334_, v___y_2329_, v___y_2330_, v___y_2331_, v___y_2332_);
if (lean_ptr_tag(v___x_2336_) == 0)
{
lean_object* v_a_2337_; uint8_t v___x_2338_; 
v_a_2337_ = lean_ctor_get(v___x_2336_, 0);
lean_inc(v_a_2337_);
lean_dec_ref_known(v___x_2336_, 1);
v___x_2338_ = lean_unbox(v_a_2337_);
lean_dec(v_a_2337_);
if (v___x_2338_ == 0)
{
lean_del_object(v___x_2322_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2314_ = v___x_2325_;
goto v___jp_2313_;
}
else
{
lean_object* v___x_2339_; lean_object* v___x_2341_; 
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v___x_2339_ = lean_box(v___x_2299_);
if (v_isShared_2323_ == 0)
{
lean_ctor_set(v___x_2322_, 0, v___x_2339_);
v___x_2341_ = v___x_2322_;
goto v_reusejp_2340_;
}
else
{
lean_object* v_reuseFailAlloc_2343_; 
v_reuseFailAlloc_2343_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2343_, 0, v___x_2339_);
v___x_2341_ = v_reuseFailAlloc_2343_;
goto v_reusejp_2340_;
}
v_reusejp_2340_:
{
lean_object* v___x_2342_; 
v___x_2342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2342_, 0, v___x_2341_);
lean_ctor_set(v___x_2342_, 1, v___x_2324_);
v_a_2306_ = v___x_2342_;
goto v___jp_2305_;
}
}
}
else
{
lean_object* v_a_2344_; lean_object* v___x_2346_; uint8_t v_isShared_2347_; uint8_t v_isSharedCheck_2351_; 
lean_del_object(v___x_2322_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
lean_dec(v_mvarId_2289_);
lean_dec_ref(v_config_2288_);
v_a_2344_ = lean_ctor_get(v___x_2336_, 0);
v_isSharedCheck_2351_ = !lean_is_exclusive(v___x_2336_);
if (v_isSharedCheck_2351_ == 0)
{
v___x_2346_ = v___x_2336_;
v_isShared_2347_ = v_isSharedCheck_2351_;
goto v_resetjp_2345_;
}
else
{
lean_inc(v_a_2344_);
lean_dec(v___x_2336_);
v___x_2346_ = lean_box(0);
v_isShared_2347_ = v_isSharedCheck_2351_;
goto v_resetjp_2345_;
}
v_resetjp_2345_:
{
lean_object* v___x_2349_; 
if (v_isShared_2347_ == 0)
{
v___x_2349_ = v___x_2346_;
goto v_reusejp_2348_;
}
else
{
lean_object* v_reuseFailAlloc_2350_; 
v_reuseFailAlloc_2350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2350_, 0, v_a_2344_);
v___x_2349_ = v_reuseFailAlloc_2350_;
goto v_reusejp_2348_;
}
v_reusejp_2348_:
{
return v___x_2349_;
}
}
}
}
else
{
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2314_ = v___x_2325_;
goto v___jp_2313_;
}
}
else
{
lean_del_object(v___x_2322_);
lean_dec(v_val_2320_);
lean_del_object(v___x_2303_);
lean_dec(v_snd_2301_);
v_a_2314_ = v___x_2325_;
goto v___jp_2313_;
}
}
}
}
}
else
{
lean_del_object(v___x_2303_);
v_a_2314_ = v_snd_2301_;
goto v___jp_2313_;
}
v___jp_2305_:
{
lean_object* v___x_2307_; lean_object* v___x_2309_; 
v___x_2307_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2307_, 0, v_a_2306_);
if (v_isShared_2304_ == 0)
{
lean_ctor_set(v___x_2303_, 0, v___x_2307_);
v___x_2309_ = v___x_2303_;
goto v_reusejp_2308_;
}
else
{
lean_object* v_reuseFailAlloc_2311_; 
v_reuseFailAlloc_2311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2311_, 0, v___x_2307_);
lean_ctor_set(v_reuseFailAlloc_2311_, 1, v_snd_2301_);
v___x_2309_ = v_reuseFailAlloc_2311_;
goto v_reusejp_2308_;
}
v_reusejp_2308_:
{
lean_object* v___x_2310_; 
v___x_2310_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2310_, 0, v___x_2309_);
return v___x_2310_;
}
}
v___jp_2313_:
{
lean_object* v___x_2315_; size_t v___x_2316_; size_t v___x_2317_; 
v___x_2315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2315_, 0, v___x_2312_);
lean_ctor_set(v___x_2315_, 1, v_a_2314_);
v___x_2316_ = ((size_t)1ULL);
v___x_2317_ = lean_usize_add(v_i_2292_, v___x_2316_);
v_i_2292_ = v___x_2317_;
v_b_2293_ = v___x_2315_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___boxed(lean_object* v_config_2916_, lean_object* v_mvarId_2917_, lean_object* v_as_2918_, lean_object* v_sz_2919_, lean_object* v_i_2920_, lean_object* v_b_2921_, lean_object* v___y_2922_, lean_object* v___y_2923_, lean_object* v___y_2924_, lean_object* v___y_2925_, lean_object* v___y_2926_){
_start:
{
size_t v_sz_boxed_2927_; size_t v_i_boxed_2928_; lean_object* v_res_2929_; 
v_sz_boxed_2927_ = lean_unbox_usize(v_sz_2919_);
lean_dec(v_sz_2919_);
v_i_boxed_2928_ = lean_unbox_usize(v_i_2920_);
lean_dec(v_i_2920_);
v_res_2929_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7(v_config_2916_, v_mvarId_2917_, v_as_2918_, v_sz_boxed_2927_, v_i_boxed_2928_, v_b_2921_, v___y_2922_, v___y_2923_, v___y_2924_, v___y_2925_);
lean_dec(v___y_2925_);
lean_dec_ref(v___y_2924_);
lean_dec(v___y_2923_);
lean_dec_ref(v___y_2922_);
lean_dec_ref(v_as_2918_);
return v_res_2929_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3(lean_object* v_config_2930_, lean_object* v_mvarId_2931_, lean_object* v_as_2932_, size_t v_sz_2933_, size_t v_i_2934_, lean_object* v_b_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_, lean_object* v___y_2938_, lean_object* v___y_2939_){
_start:
{
uint8_t v___x_2941_; 
v___x_2941_ = lean_usize_dec_lt(v_i_2934_, v_sz_2933_);
if (v___x_2941_ == 0)
{
lean_object* v___x_2942_; 
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v___x_2942_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2942_, 0, v_b_2935_);
return v___x_2942_;
}
else
{
lean_object* v_snd_2943_; lean_object* v___x_2945_; uint8_t v_isShared_2946_; uint8_t v_isSharedCheck_3556_; 
v_snd_2943_ = lean_ctor_get(v_b_2935_, 1);
v_isSharedCheck_3556_ = !lean_is_exclusive(v_b_2935_);
if (v_isSharedCheck_3556_ == 0)
{
lean_object* v_unused_3557_; 
v_unused_3557_ = lean_ctor_get(v_b_2935_, 0);
lean_dec(v_unused_3557_);
v___x_2945_ = v_b_2935_;
v_isShared_2946_ = v_isSharedCheck_3556_;
goto v_resetjp_2944_;
}
else
{
lean_inc(v_snd_2943_);
lean_dec(v_b_2935_);
v___x_2945_ = lean_box(0);
v_isShared_2946_ = v_isSharedCheck_3556_;
goto v_resetjp_2944_;
}
v_resetjp_2944_:
{
lean_object* v_a_2948_; lean_object* v___x_2954_; lean_object* v_a_2956_; lean_object* v_a_2961_; 
v___x_2954_ = lean_box(0);
v_a_2961_ = lean_array_uget(v_as_2932_, v_i_2934_);
if (!lean_is_scalar(v_a_2961_))
{
lean_object* v_val_2962_; lean_object* v___x_2964_; uint8_t v_isShared_2965_; uint8_t v_isSharedCheck_3555_; 
v_val_2962_ = lean_ctor_get(v_a_2961_, 0);
v_isSharedCheck_3555_ = !lean_is_exclusive(v_a_2961_);
if (v_isSharedCheck_3555_ == 0)
{
v___x_2964_ = v_a_2961_;
v_isShared_2965_ = v_isSharedCheck_3555_;
goto v_resetjp_2963_;
}
else
{
lean_inc(v_val_2962_);
lean_dec(v_a_2961_);
v___x_2964_ = lean_box(0);
v_isShared_2965_ = v_isSharedCheck_3555_;
goto v_resetjp_2963_;
}
v_resetjp_2963_:
{
lean_object* v___x_2966_; lean_object* v___x_2967_; uint8_t v___y_2969_; uint8_t v___y_2970_; lean_object* v___y_2971_; lean_object* v___y_2972_; lean_object* v___y_2973_; lean_object* v___y_2974_; uint8_t v___x_2994_; 
v___x_2966_ = lean_box(0);
v___x_2967_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__0));
v___x_2994_ = l_Lean_LocalDecl_isImplementationDetail(v_val_2962_);
if (v___x_2994_ == 0)
{
lean_object* v___x_2995_; uint8_t v___y_2997_; uint8_t v___y_2998_; lean_object* v___y_2999_; lean_object* v___y_3000_; lean_object* v___y_3001_; lean_object* v___y_3002_; lean_object* v___y_3020_; lean_object* v___y_3021_; uint8_t v___y_3022_; uint8_t v___y_3023_; lean_object* v___y_3024_; lean_object* v___y_3025_; lean_object* v_a_3026_; lean_object* v___y_3032_; lean_object* v___y_3033_; lean_object* v___y_3034_; lean_object* v___y_3035_; uint8_t v___y_3036_; uint8_t v___y_3037_; lean_object* v___y_3038_; lean_object* v___y_3039_; lean_object* v___y_3040_; lean_object* v___y_3063_; lean_object* v___y_3064_; uint8_t v___y_3065_; lean_object* v___y_3066_; uint8_t v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; uint8_t v___y_3084_; uint8_t v_isHEq_3085_; lean_object* v___y_3086_; lean_object* v___y_3087_; lean_object* v___y_3088_; lean_object* v___y_3089_; uint8_t v_isEq_3127_; lean_object* v___y_3128_; lean_object* v___y_3129_; lean_object* v___y_3130_; lean_object* v___y_3131_; lean_object* v___y_3255_; lean_object* v___y_3256_; lean_object* v___y_3257_; lean_object* v___y_3258_; lean_object* v___y_3358_; lean_object* v___y_3359_; lean_object* v___y_3360_; lean_object* v___y_3361_; lean_object* v___x_3492_; 
v___x_2995_ = l_Lean_LocalDecl_type(v_val_2962_);
lean_inc_ref(v___x_2995_);
v___x_3492_ = l_Lean_Meta_matchNot_x3f(v___x_2995_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
if (lean_ptr_tag(v___x_3492_) == 0)
{
lean_object* v_a_3493_; 
v_a_3493_ = lean_ctor_get(v___x_3492_, 0);
lean_inc(v_a_3493_);
lean_dec_ref_known(v___x_3492_, 1);
if (lean_obj_tag(v_a_3493_) == 1)
{
lean_object* v_val_3494_; lean_object* v___x_3495_; 
v_val_3494_ = lean_ctor_get(v_a_3493_, 0);
lean_inc(v_val_3494_);
lean_dec_ref_known(v_a_3493_, 1);
v___x_3495_ = l_Lean_Meta_findLocalDeclWithType_x3f(v_val_3494_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
if (lean_ptr_tag(v___x_3495_) == 0)
{
lean_object* v_a_3496_; 
v_a_3496_ = lean_ctor_get(v___x_3495_, 0);
lean_inc(v_a_3496_);
lean_dec_ref_known(v___x_3495_, 1);
if (lean_obj_tag(v_a_3496_) == 1)
{
lean_object* v_val_3497_; lean_object* v___x_3499_; uint8_t v_isShared_3500_; uint8_t v_isSharedCheck_3538_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec_ref(v_config_2930_);
v_val_3497_ = lean_ctor_get(v_a_3496_, 0);
v_isSharedCheck_3538_ = !lean_is_exclusive(v_a_3496_);
if (v_isSharedCheck_3538_ == 0)
{
v___x_3499_ = v_a_3496_;
v_isShared_3500_ = v_isSharedCheck_3538_;
goto v_resetjp_3498_;
}
else
{
lean_inc(v_val_3497_);
lean_dec(v_a_3496_);
v___x_3499_ = lean_box(0);
v_isShared_3500_ = v_isSharedCheck_3538_;
goto v_resetjp_3498_;
}
v_resetjp_3498_:
{
lean_object* v___x_3501_; 
lean_inc(v_mvarId_2931_);
v___x_3501_ = l_Lean_MVarId_getType(v_mvarId_2931_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
if (lean_ptr_tag(v___x_3501_) == 0)
{
lean_object* v_a_3502_; lean_object* v___x_3503_; lean_object* v___x_3504_; lean_object* v___x_3505_; lean_object* v___x_3506_; 
v_a_3502_ = lean_ctor_get(v___x_3501_, 0);
lean_inc(v_a_3502_);
lean_dec_ref_known(v___x_3501_, 1);
v___x_3503_ = l_Lean_LocalDecl_toExpr(v_val_2962_);
v___x_3504_ = l_Lean_mkFVar(v_val_3497_);
v___x_3505_ = l_Lean_Expr_app___override(v___x_3503_, v___x_3504_);
v___x_3506_ = l_Lean_Meta_mkFalseElim(v_a_3502_, v___x_3505_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
if (lean_ptr_tag(v___x_3506_) == 0)
{
lean_object* v_a_3507_; lean_object* v___x_3508_; 
v_a_3507_ = lean_ctor_get(v___x_3506_, 0);
lean_inc(v_a_3507_);
lean_dec_ref_known(v___x_3506_, 1);
v___x_3508_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2931_, v_a_3507_, v___y_2937_);
if (lean_ptr_tag(v___x_3508_) == 0)
{
lean_object* v___x_3509_; lean_object* v___x_3511_; 
lean_dec_ref_known(v___x_3508_, 1);
v___x_3509_ = lean_box(v___x_2941_);
if (v_isShared_3500_ == 0)
{
lean_ctor_set(v___x_3499_, 0, v___x_3509_);
v___x_3511_ = v___x_3499_;
goto v_reusejp_3510_;
}
else
{
lean_object* v_reuseFailAlloc_3513_; 
v_reuseFailAlloc_3513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3513_, 0, v___x_3509_);
v___x_3511_ = v_reuseFailAlloc_3513_;
goto v_reusejp_3510_;
}
v_reusejp_3510_:
{
lean_object* v___x_3512_; 
v___x_3512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3512_, 0, v___x_3511_);
lean_ctor_set(v___x_3512_, 1, v___x_2966_);
v_a_2948_ = v___x_3512_;
goto v___jp_2947_;
}
}
else
{
lean_object* v_a_3514_; lean_object* v___x_3516_; uint8_t v_isShared_3517_; uint8_t v_isSharedCheck_3521_; 
lean_del_object(v___x_3499_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_3514_ = lean_ctor_get(v___x_3508_, 0);
v_isSharedCheck_3521_ = !lean_is_exclusive(v___x_3508_);
if (v_isSharedCheck_3521_ == 0)
{
v___x_3516_ = v___x_3508_;
v_isShared_3517_ = v_isSharedCheck_3521_;
goto v_resetjp_3515_;
}
else
{
lean_inc(v_a_3514_);
lean_dec(v___x_3508_);
v___x_3516_ = lean_box(0);
v_isShared_3517_ = v_isSharedCheck_3521_;
goto v_resetjp_3515_;
}
v_resetjp_3515_:
{
lean_object* v___x_3519_; 
if (v_isShared_3517_ == 0)
{
v___x_3519_ = v___x_3516_;
goto v_reusejp_3518_;
}
else
{
lean_object* v_reuseFailAlloc_3520_; 
v_reuseFailAlloc_3520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3520_, 0, v_a_3514_);
v___x_3519_ = v_reuseFailAlloc_3520_;
goto v_reusejp_3518_;
}
v_reusejp_3518_:
{
return v___x_3519_;
}
}
}
}
else
{
lean_object* v_a_3522_; lean_object* v___x_3524_; uint8_t v_isShared_3525_; uint8_t v_isSharedCheck_3529_; 
lean_del_object(v___x_3499_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3522_ = lean_ctor_get(v___x_3506_, 0);
v_isSharedCheck_3529_ = !lean_is_exclusive(v___x_3506_);
if (v_isSharedCheck_3529_ == 0)
{
v___x_3524_ = v___x_3506_;
v_isShared_3525_ = v_isSharedCheck_3529_;
goto v_resetjp_3523_;
}
else
{
lean_inc(v_a_3522_);
lean_dec(v___x_3506_);
v___x_3524_ = lean_box(0);
v_isShared_3525_ = v_isSharedCheck_3529_;
goto v_resetjp_3523_;
}
v_resetjp_3523_:
{
lean_object* v___x_3527_; 
if (v_isShared_3525_ == 0)
{
v___x_3527_ = v___x_3524_;
goto v_reusejp_3526_;
}
else
{
lean_object* v_reuseFailAlloc_3528_; 
v_reuseFailAlloc_3528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3528_, 0, v_a_3522_);
v___x_3527_ = v_reuseFailAlloc_3528_;
goto v_reusejp_3526_;
}
v_reusejp_3526_:
{
return v___x_3527_;
}
}
}
}
else
{
lean_object* v_a_3530_; lean_object* v___x_3532_; uint8_t v_isShared_3533_; uint8_t v_isSharedCheck_3537_; 
lean_del_object(v___x_3499_);
lean_dec(v_val_3497_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3530_ = lean_ctor_get(v___x_3501_, 0);
v_isSharedCheck_3537_ = !lean_is_exclusive(v___x_3501_);
if (v_isSharedCheck_3537_ == 0)
{
v___x_3532_ = v___x_3501_;
v_isShared_3533_ = v_isSharedCheck_3537_;
goto v_resetjp_3531_;
}
else
{
lean_inc(v_a_3530_);
lean_dec(v___x_3501_);
v___x_3532_ = lean_box(0);
v_isShared_3533_ = v_isSharedCheck_3537_;
goto v_resetjp_3531_;
}
v_resetjp_3531_:
{
lean_object* v___x_3535_; 
if (v_isShared_3533_ == 0)
{
v___x_3535_ = v___x_3532_;
goto v_reusejp_3534_;
}
else
{
lean_object* v_reuseFailAlloc_3536_; 
v_reuseFailAlloc_3536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3536_, 0, v_a_3530_);
v___x_3535_ = v_reuseFailAlloc_3536_;
goto v_reusejp_3534_;
}
v_reusejp_3534_:
{
return v___x_3535_;
}
}
}
}
}
else
{
lean_dec(v_a_3496_);
v___y_3358_ = v___y_2936_;
v___y_3359_ = v___y_2937_;
v___y_3360_ = v___y_2938_;
v___y_3361_ = v___y_2939_;
goto v___jp_3357_;
}
}
else
{
lean_object* v_a_3539_; lean_object* v___x_3541_; uint8_t v_isShared_3542_; uint8_t v_isSharedCheck_3546_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3539_ = lean_ctor_get(v___x_3495_, 0);
v_isSharedCheck_3546_ = !lean_is_exclusive(v___x_3495_);
if (v_isSharedCheck_3546_ == 0)
{
v___x_3541_ = v___x_3495_;
v_isShared_3542_ = v_isSharedCheck_3546_;
goto v_resetjp_3540_;
}
else
{
lean_inc(v_a_3539_);
lean_dec(v___x_3495_);
v___x_3541_ = lean_box(0);
v_isShared_3542_ = v_isSharedCheck_3546_;
goto v_resetjp_3540_;
}
v_resetjp_3540_:
{
lean_object* v___x_3544_; 
if (v_isShared_3542_ == 0)
{
v___x_3544_ = v___x_3541_;
goto v_reusejp_3543_;
}
else
{
lean_object* v_reuseFailAlloc_3545_; 
v_reuseFailAlloc_3545_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3545_, 0, v_a_3539_);
v___x_3544_ = v_reuseFailAlloc_3545_;
goto v_reusejp_3543_;
}
v_reusejp_3543_:
{
return v___x_3544_;
}
}
}
}
else
{
lean_dec(v_a_3493_);
v___y_3358_ = v___y_2936_;
v___y_3359_ = v___y_2937_;
v___y_3360_ = v___y_2938_;
v___y_3361_ = v___y_2939_;
goto v___jp_3357_;
}
}
else
{
lean_object* v_a_3547_; lean_object* v___x_3549_; uint8_t v_isShared_3550_; uint8_t v_isSharedCheck_3554_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3547_ = lean_ctor_get(v___x_3492_, 0);
v_isSharedCheck_3554_ = !lean_is_exclusive(v___x_3492_);
if (v_isSharedCheck_3554_ == 0)
{
v___x_3549_ = v___x_3492_;
v_isShared_3550_ = v_isSharedCheck_3554_;
goto v_resetjp_3548_;
}
else
{
lean_inc(v_a_3547_);
lean_dec(v___x_3492_);
v___x_3549_ = lean_box(0);
v_isShared_3550_ = v_isSharedCheck_3554_;
goto v_resetjp_3548_;
}
v_resetjp_3548_:
{
lean_object* v___x_3552_; 
if (v_isShared_3550_ == 0)
{
v___x_3552_ = v___x_3549_;
goto v_reusejp_3551_;
}
else
{
lean_object* v_reuseFailAlloc_3553_; 
v_reuseFailAlloc_3553_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3553_, 0, v_a_3547_);
v___x_3552_ = v_reuseFailAlloc_3553_;
goto v_reusejp_3551_;
}
v_reusejp_3551_:
{
return v___x_3552_;
}
}
}
v___jp_2996_:
{
uint8_t v_genDiseq_3003_; 
v_genDiseq_3003_ = lean_ctor_get_uint8(v_config_2930_, sizeof(void*)*1 + 2);
if (v_genDiseq_3003_ == 0)
{
lean_dec_ref(v___x_2995_);
v___y_2969_ = v___y_2997_;
v___y_2970_ = v___y_2998_;
v___y_2971_ = v___y_2999_;
v___y_2972_ = v___y_3000_;
v___y_2973_ = v___y_3001_;
v___y_2974_ = v___y_3002_;
goto v___jp_2968_;
}
else
{
uint8_t v___x_3004_; 
v___x_3004_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___x_2995_);
lean_dec_ref(v___x_2995_);
if (v___x_3004_ == 0)
{
v___y_2969_ = v___y_2997_;
v___y_2970_ = v___y_2998_;
v___y_2971_ = v___y_2999_;
v___y_2972_ = v___y_3000_;
v___y_2973_ = v___y_3001_;
v___y_2974_ = v___y_3002_;
goto v___jp_2968_;
}
else
{
lean_object* v___x_3005_; 
lean_inc(v_val_2962_);
lean_inc(v_mvarId_2931_);
v___x_3005_ = l_Lean_Meta_processGenDiseq(v_mvarId_2931_, v_val_2962_, v___y_2999_, v___y_3000_, v___y_3001_, v___y_3002_);
if (lean_ptr_tag(v___x_3005_) == 0)
{
lean_object* v_a_3006_; uint8_t v___x_3007_; 
v_a_3006_ = lean_ctor_get(v___x_3005_, 0);
lean_inc(v_a_3006_);
lean_dec_ref_known(v___x_3005_, 1);
v___x_3007_ = lean_unbox(v_a_3006_);
lean_dec(v_a_3006_);
if (v___x_3007_ == 0)
{
v___y_2969_ = v___y_2997_;
v___y_2970_ = v___y_2998_;
v___y_2971_ = v___y_2999_;
v___y_2972_ = v___y_3000_;
v___y_2973_ = v___y_3001_;
v___y_2974_ = v___y_3002_;
goto v___jp_2968_;
}
else
{
lean_object* v___x_3008_; lean_object* v___x_3009_; lean_object* v___x_3010_; 
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v___x_3008_ = lean_box(v___x_2941_);
v___x_3009_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3009_, 0, v___x_3008_);
v___x_3010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3010_, 0, v___x_3009_);
lean_ctor_set(v___x_3010_, 1, v___x_2966_);
v_a_2948_ = v___x_3010_;
goto v___jp_2947_;
}
}
else
{
lean_object* v_a_3011_; lean_object* v___x_3013_; uint8_t v_isShared_3014_; uint8_t v_isSharedCheck_3018_; 
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3011_ = lean_ctor_get(v___x_3005_, 0);
v_isSharedCheck_3018_ = !lean_is_exclusive(v___x_3005_);
if (v_isSharedCheck_3018_ == 0)
{
v___x_3013_ = v___x_3005_;
v_isShared_3014_ = v_isSharedCheck_3018_;
goto v_resetjp_3012_;
}
else
{
lean_inc(v_a_3011_);
lean_dec(v___x_3005_);
v___x_3013_ = lean_box(0);
v_isShared_3014_ = v_isSharedCheck_3018_;
goto v_resetjp_3012_;
}
v_resetjp_3012_:
{
lean_object* v___x_3016_; 
if (v_isShared_3014_ == 0)
{
v___x_3016_ = v___x_3013_;
goto v_reusejp_3015_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v_a_3011_);
v___x_3016_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3015_;
}
v_reusejp_3015_:
{
return v___x_3016_;
}
}
}
}
}
}
v___jp_3019_:
{
uint8_t v___x_3027_; 
v___x_3027_ = l_Lean_Exception_isInterrupt(v_a_3026_);
if (v___x_3027_ == 0)
{
uint8_t v___x_3028_; 
lean_inc_ref(v_a_3026_);
v___x_3028_ = l_Lean_Exception_isRuntime(v_a_3026_);
if (v___x_3028_ == 0)
{
lean_dec_ref(v_a_3026_);
v___y_2997_ = v___y_3022_;
v___y_2998_ = v___y_3023_;
v___y_2999_ = v___y_3025_;
v___y_3000_ = v___y_3024_;
v___y_3001_ = v___y_3021_;
v___y_3002_ = v___y_3020_;
goto v___jp_2996_;
}
else
{
lean_object* v___x_3029_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v___x_3029_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3029_, 0, v_a_3026_);
return v___x_3029_;
}
}
else
{
lean_object* v___x_3030_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v___x_3030_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3030_, 0, v_a_3026_);
return v___x_3030_;
}
}
v___jp_3031_:
{
lean_object* v___x_3041_; lean_object* v___x_3042_; lean_object* v___x_3043_; 
v___x_3041_ = lean_array_push(v___y_3040_, v___y_3034_);
lean_inc_ref(v___y_3033_);
v___x_3042_ = l_Lean_mkAppN(v___y_3033_, v___x_3041_);
lean_dec_ref(v___x_3041_);
lean_inc(v_mvarId_2931_);
v___x_3043_ = l_Lean_MVarId_getType(v_mvarId_2931_, v___y_3039_, v___y_3038_, v___y_3035_, v___y_3032_);
if (lean_ptr_tag(v___x_3043_) == 0)
{
lean_object* v_a_3044_; lean_object* v___x_3045_; lean_object* v___x_3046_; 
v_a_3044_ = lean_ctor_get(v___x_3043_, 0);
lean_inc(v_a_3044_);
lean_dec_ref_known(v___x_3043_, 1);
lean_inc(v_val_2962_);
v___x_3045_ = l_Lean_LocalDecl_toExpr(v_val_2962_);
v___x_3046_ = l_Lean_Meta_mkAbsurd(v_a_3044_, v___x_3045_, v___x_3042_, v___y_3039_, v___y_3038_, v___y_3035_, v___y_3032_);
if (lean_ptr_tag(v___x_3046_) == 0)
{
lean_object* v_a_3047_; lean_object* v___x_3048_; 
v_a_3047_ = lean_ctor_get(v___x_3046_, 0);
lean_inc(v_a_3047_);
lean_dec_ref_known(v___x_3046_, 1);
lean_inc(v_mvarId_2931_);
v___x_3048_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2931_, v_a_3047_, v___y_3038_);
if (lean_ptr_tag(v___x_3048_) == 0)
{
lean_object* v___x_3050_; uint8_t v_isShared_3051_; uint8_t v_isSharedCheck_3057_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_isSharedCheck_3057_ = !lean_is_exclusive(v___x_3048_);
if (v_isSharedCheck_3057_ == 0)
{
lean_object* v_unused_3058_; 
v_unused_3058_ = lean_ctor_get(v___x_3048_, 0);
lean_dec(v_unused_3058_);
v___x_3050_ = v___x_3048_;
v_isShared_3051_ = v_isSharedCheck_3057_;
goto v_resetjp_3049_;
}
else
{
lean_dec(v___x_3048_);
v___x_3050_ = lean_box(0);
v_isShared_3051_ = v_isSharedCheck_3057_;
goto v_resetjp_3049_;
}
v_resetjp_3049_:
{
lean_object* v___x_3052_; lean_object* v___x_3054_; 
v___x_3052_ = lean_box(v___x_2941_);
if (v_isShared_3051_ == 0)
{
lean_ctor_set_tag(v___x_3050_, 1);
lean_ctor_set(v___x_3050_, 0, v___x_3052_);
v___x_3054_ = v___x_3050_;
goto v_reusejp_3053_;
}
else
{
lean_object* v_reuseFailAlloc_3056_; 
v_reuseFailAlloc_3056_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3056_, 0, v___x_3052_);
v___x_3054_ = v_reuseFailAlloc_3056_;
goto v_reusejp_3053_;
}
v_reusejp_3053_:
{
lean_object* v___x_3055_; 
v___x_3055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3055_, 0, v___x_3054_);
lean_ctor_set(v___x_3055_, 1, v___x_2966_);
v_a_2948_ = v___x_3055_;
goto v___jp_2947_;
}
}
}
else
{
lean_object* v_a_3059_; 
v_a_3059_ = lean_ctor_get(v___x_3048_, 0);
lean_inc(v_a_3059_);
lean_dec_ref_known(v___x_3048_, 1);
v___y_3020_ = v___y_3032_;
v___y_3021_ = v___y_3035_;
v___y_3022_ = v___y_3036_;
v___y_3023_ = v___y_3037_;
v___y_3024_ = v___y_3038_;
v___y_3025_ = v___y_3039_;
v_a_3026_ = v_a_3059_;
goto v___jp_3019_;
}
}
else
{
lean_object* v_a_3060_; 
v_a_3060_ = lean_ctor_get(v___x_3046_, 0);
lean_inc(v_a_3060_);
lean_dec_ref_known(v___x_3046_, 1);
v___y_3020_ = v___y_3032_;
v___y_3021_ = v___y_3035_;
v___y_3022_ = v___y_3036_;
v___y_3023_ = v___y_3037_;
v___y_3024_ = v___y_3038_;
v___y_3025_ = v___y_3039_;
v_a_3026_ = v_a_3060_;
goto v___jp_3019_;
}
}
else
{
lean_object* v_a_3061_; 
lean_dec_ref(v___x_3042_);
v_a_3061_ = lean_ctor_get(v___x_3043_, 0);
lean_inc(v_a_3061_);
lean_dec_ref_known(v___x_3043_, 1);
v___y_3020_ = v___y_3032_;
v___y_3021_ = v___y_3035_;
v___y_3022_ = v___y_3036_;
v___y_3023_ = v___y_3037_;
v___y_3024_ = v___y_3038_;
v___y_3025_ = v___y_3039_;
v_a_3026_ = v_a_3061_;
goto v___jp_3019_;
}
}
v___jp_3062_:
{
if (lean_ptr_tag(v___y_3070_) == 0)
{
lean_object* v_a_3071_; lean_object* v___x_3072_; uint8_t v___x_3073_; 
v_a_3071_ = lean_ctor_get(v___y_3070_, 0);
lean_inc(v_a_3071_);
lean_dec_ref_known(v___y_3070_, 1);
v___x_3072_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3));
v___x_3073_ = l_Lean_Expr_isConstOf(v_a_3071_, v___x_3072_);
lean_dec(v_a_3071_);
if (v___x_3073_ == 0)
{
lean_dec_ref(v___y_3066_);
v___y_2997_ = v___y_3065_;
v___y_2998_ = v___y_3067_;
v___y_2999_ = v___y_3069_;
v___y_3000_ = v___y_3068_;
v___y_3001_ = v___y_3064_;
v___y_3002_ = v___y_3063_;
goto v___jp_2996_;
}
else
{
lean_object* v___x_3074_; 
lean_inc_ref(v___y_3066_);
v___x_3074_ = l_Lean_Meta_mkEqRefl(v___y_3066_, v___y_3069_, v___y_3068_, v___y_3064_, v___y_3063_);
if (lean_ptr_tag(v___x_3074_) == 0)
{
lean_object* v_a_3075_; lean_object* v___x_3076_; uint8_t v___x_3077_; 
v_a_3075_ = lean_ctor_get(v___x_3074_, 0);
lean_inc(v_a_3075_);
lean_dec_ref_known(v___x_3074_, 1);
v___x_3076_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6);
v___x_3077_ = l_Lean_Expr_isApp(v___y_3066_);
if (v___x_3077_ == 0)
{
lean_object* v___x_3078_; 
lean_dec_ref(v___y_3066_);
v___x_3078_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7));
v___y_3032_ = v___y_3063_;
v___y_3033_ = v___x_3076_;
v___y_3034_ = v_a_3075_;
v___y_3035_ = v___y_3064_;
v___y_3036_ = v___y_3065_;
v___y_3037_ = v___y_3067_;
v___y_3038_ = v___y_3068_;
v___y_3039_ = v___y_3069_;
v___y_3040_ = v___x_3078_;
goto v___jp_3031_;
}
else
{
lean_object* v___x_3079_; lean_object* v___x_3080_; 
v___x_3079_ = l_Lean_Expr_getAppNumArgs(v___y_3066_);
v___x_3080_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3079_, v___y_3066_);
lean_dec_ref(v___y_3066_);
lean_dec(v___x_3079_);
v___y_3032_ = v___y_3063_;
v___y_3033_ = v___x_3076_;
v___y_3034_ = v_a_3075_;
v___y_3035_ = v___y_3064_;
v___y_3036_ = v___y_3065_;
v___y_3037_ = v___y_3067_;
v___y_3038_ = v___y_3068_;
v___y_3039_ = v___y_3069_;
v___y_3040_ = v___x_3080_;
goto v___jp_3031_;
}
}
else
{
lean_object* v_a_3081_; 
lean_dec_ref(v___y_3066_);
v_a_3081_ = lean_ctor_get(v___x_3074_, 0);
lean_inc(v_a_3081_);
lean_dec_ref_known(v___x_3074_, 1);
v___y_3020_ = v___y_3063_;
v___y_3021_ = v___y_3064_;
v___y_3022_ = v___y_3065_;
v___y_3023_ = v___y_3067_;
v___y_3024_ = v___y_3068_;
v___y_3025_ = v___y_3069_;
v_a_3026_ = v_a_3081_;
goto v___jp_3019_;
}
}
}
else
{
lean_object* v_a_3082_; 
lean_dec_ref(v___y_3066_);
v_a_3082_ = lean_ctor_get(v___y_3070_, 0);
lean_inc(v_a_3082_);
lean_dec_ref_known(v___y_3070_, 1);
v___y_3020_ = v___y_3063_;
v___y_3021_ = v___y_3064_;
v___y_3022_ = v___y_3065_;
v___y_3023_ = v___y_3067_;
v___y_3024_ = v___y_3068_;
v___y_3025_ = v___y_3069_;
v_a_3026_ = v_a_3082_;
goto v___jp_3019_;
}
}
v___jp_3083_:
{
uint8_t v_useDecide_3090_; 
v_useDecide_3090_ = lean_ctor_get_uint8(v_config_2930_, sizeof(void*)*1);
if (v_useDecide_3090_ == 0)
{
v___y_2997_ = v_isHEq_3085_;
v___y_2998_ = v___y_3084_;
v___y_2999_ = v___y_3086_;
v___y_3000_ = v___y_3087_;
v___y_3001_ = v___y_3088_;
v___y_3002_ = v___y_3089_;
goto v___jp_2996_;
}
else
{
uint8_t v___x_3091_; 
v___x_3091_ = l_Lean_Expr_hasFVar(v___x_2995_);
if (v___x_3091_ == 0)
{
lean_object* v___x_3092_; 
lean_inc_ref(v___x_2995_);
v___x_3092_ = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_2995_, v___y_3087_);
if (lean_ptr_tag(v___x_3092_) == 0)
{
lean_object* v_a_3093_; uint8_t v___x_3094_; 
v_a_3093_ = lean_ctor_get(v___x_3092_, 0);
lean_inc(v_a_3093_);
lean_dec_ref_known(v___x_3092_, 1);
v___x_3094_ = l_Lean_Expr_hasMVar(v_a_3093_);
if (v___x_3094_ == 0)
{
uint8_t v___x_3095_; 
v___x_3095_ = l_Lean_Expr_hasFVar(v_a_3093_);
lean_dec(v_a_3093_);
if (v___x_3095_ == 0)
{
lean_object* v___x_3096_; 
lean_inc_ref(v___x_2995_);
v___x_3096_ = l_Lean_Meta_mkDecide(v___x_2995_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_);
if (lean_ptr_tag(v___x_3096_) == 0)
{
lean_object* v_a_3097_; lean_object* v___x_3098_; uint8_t v_transparency_3099_; uint8_t v___x_3100_; uint8_t v___x_3101_; 
v_a_3097_ = lean_ctor_get(v___x_3096_, 0);
lean_inc(v_a_3097_);
lean_dec_ref_known(v___x_3096_, 1);
v___x_3098_ = l_Lean_Meta_Context_config(v___y_3086_);
v_transparency_3099_ = lean_ctor_get_uint8(v___x_3098_, 9);
lean_dec_ref(v___x_3098_);
v___x_3100_ = 1;
v___x_3101_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3099_, v___x_3100_);
if (v___x_3101_ == 0)
{
lean_object* v_keyedConfig_3102_; uint8_t v_trackZetaDelta_3103_; lean_object* v_zetaDeltaSet_3104_; lean_object* v_lctx_3105_; lean_object* v_localInstances_3106_; lean_object* v_defEqCtx_x3f_3107_; lean_object* v_synthPendingDepth_3108_; lean_object* v_customCanUnfoldPredicate_x3f_3109_; uint8_t v_univApprox_3110_; uint8_t v_inTypeClassResolution_3111_; uint8_t v_cacheInferType_3112_; lean_object* v___x_3113_; lean_object* v___x_3114_; lean_object* v___x_3115_; 
v_keyedConfig_3102_ = lean_ctor_get(v___y_3086_, 0);
v_trackZetaDelta_3103_ = lean_ctor_get_uint8(v___y_3086_, sizeof(void*)*7);
v_zetaDeltaSet_3104_ = lean_ctor_get(v___y_3086_, 1);
v_lctx_3105_ = lean_ctor_get(v___y_3086_, 2);
v_localInstances_3106_ = lean_ctor_get(v___y_3086_, 3);
v_defEqCtx_x3f_3107_ = lean_ctor_get(v___y_3086_, 4);
v_synthPendingDepth_3108_ = lean_ctor_get(v___y_3086_, 5);
v_customCanUnfoldPredicate_x3f_3109_ = lean_ctor_get(v___y_3086_, 6);
v_univApprox_3110_ = lean_ctor_get_uint8(v___y_3086_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3111_ = lean_ctor_get_uint8(v___y_3086_, sizeof(void*)*7 + 2);
v_cacheInferType_3112_ = lean_ctor_get_uint8(v___y_3086_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3102_);
v___x_3113_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3100_, v_keyedConfig_3102_);
lean_inc(v_customCanUnfoldPredicate_x3f_3109_);
lean_inc(v_synthPendingDepth_3108_);
lean_inc(v_defEqCtx_x3f_3107_);
lean_inc_ref(v_localInstances_3106_);
lean_inc_ref(v_lctx_3105_);
lean_inc(v_zetaDeltaSet_3104_);
v___x_3114_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3114_, 0, v___x_3113_);
lean_ctor_set(v___x_3114_, 1, v_zetaDeltaSet_3104_);
lean_ctor_set(v___x_3114_, 2, v_lctx_3105_);
lean_ctor_set(v___x_3114_, 3, v_localInstances_3106_);
lean_ctor_set(v___x_3114_, 4, v_defEqCtx_x3f_3107_);
lean_ctor_set(v___x_3114_, 5, v_synthPendingDepth_3108_);
lean_ctor_set(v___x_3114_, 6, v_customCanUnfoldPredicate_x3f_3109_);
lean_ctor_set_uint8(v___x_3114_, sizeof(void*)*7, v_trackZetaDelta_3103_);
lean_ctor_set_uint8(v___x_3114_, sizeof(void*)*7 + 1, v_univApprox_3110_);
lean_ctor_set_uint8(v___x_3114_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3111_);
lean_ctor_set_uint8(v___x_3114_, sizeof(void*)*7 + 3, v_cacheInferType_3112_);
lean_inc(v_a_3097_);
v___x_3115_ = lean_whnf(v_a_3097_, v___x_3114_, v___y_3087_, v___y_3088_, v___y_3089_);
lean_dec_ref_known(v___x_3114_, 7);
v___y_3063_ = v___y_3089_;
v___y_3064_ = v___y_3088_;
v___y_3065_ = v_isHEq_3085_;
v___y_3066_ = v_a_3097_;
v___y_3067_ = v___y_3084_;
v___y_3068_ = v___y_3087_;
v___y_3069_ = v___y_3086_;
v___y_3070_ = v___x_3115_;
goto v___jp_3062_;
}
else
{
lean_object* v___x_3116_; 
lean_inc(v_a_3097_);
v___x_3116_ = lean_whnf(v_a_3097_, v___y_3086_, v___y_3087_, v___y_3088_, v___y_3089_);
v___y_3063_ = v___y_3089_;
v___y_3064_ = v___y_3088_;
v___y_3065_ = v_isHEq_3085_;
v___y_3066_ = v_a_3097_;
v___y_3067_ = v___y_3084_;
v___y_3068_ = v___y_3087_;
v___y_3069_ = v___y_3086_;
v___y_3070_ = v___x_3116_;
goto v___jp_3062_;
}
}
else
{
lean_object* v_a_3117_; 
v_a_3117_ = lean_ctor_get(v___x_3096_, 0);
lean_inc(v_a_3117_);
lean_dec_ref_known(v___x_3096_, 1);
v___y_3020_ = v___y_3089_;
v___y_3021_ = v___y_3088_;
v___y_3022_ = v_isHEq_3085_;
v___y_3023_ = v___y_3084_;
v___y_3024_ = v___y_3087_;
v___y_3025_ = v___y_3086_;
v_a_3026_ = v_a_3117_;
goto v___jp_3019_;
}
}
else
{
v___y_2997_ = v_isHEq_3085_;
v___y_2998_ = v___y_3084_;
v___y_2999_ = v___y_3086_;
v___y_3000_ = v___y_3087_;
v___y_3001_ = v___y_3088_;
v___y_3002_ = v___y_3089_;
goto v___jp_2996_;
}
}
else
{
lean_dec(v_a_3093_);
v___y_2997_ = v_isHEq_3085_;
v___y_2998_ = v___y_3084_;
v___y_2999_ = v___y_3086_;
v___y_3000_ = v___y_3087_;
v___y_3001_ = v___y_3088_;
v___y_3002_ = v___y_3089_;
goto v___jp_2996_;
}
}
else
{
lean_object* v_a_3118_; lean_object* v___x_3120_; uint8_t v_isShared_3121_; uint8_t v_isSharedCheck_3125_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3118_ = lean_ctor_get(v___x_3092_, 0);
v_isSharedCheck_3125_ = !lean_is_exclusive(v___x_3092_);
if (v_isSharedCheck_3125_ == 0)
{
v___x_3120_ = v___x_3092_;
v_isShared_3121_ = v_isSharedCheck_3125_;
goto v_resetjp_3119_;
}
else
{
lean_inc(v_a_3118_);
lean_dec(v___x_3092_);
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
else
{
v___y_2997_ = v_isHEq_3085_;
v___y_2998_ = v___y_3084_;
v___y_2999_ = v___y_3086_;
v___y_3000_ = v___y_3087_;
v___y_3001_ = v___y_3088_;
v___y_3002_ = v___y_3089_;
goto v___jp_2996_;
}
}
}
v___jp_3126_:
{
lean_object* v___x_3132_; 
lean_inc_ref(v___x_2995_);
v___x_3132_ = l_Lean_Meta_matchHEq_x3f(v___x_2995_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
if (lean_ptr_tag(v___x_3132_) == 0)
{
lean_object* v_a_3133_; 
v_a_3133_ = lean_ctor_get(v___x_3132_, 0);
lean_inc(v_a_3133_);
lean_dec_ref_known(v___x_3132_, 1);
if (lean_obj_tag(v_a_3133_) == 1)
{
lean_object* v_val_3134_; lean_object* v_snd_3135_; lean_object* v_snd_3136_; lean_object* v_fst_3137_; lean_object* v_fst_3138_; lean_object* v_fst_3139_; lean_object* v_snd_3140_; lean_object* v___x_3142_; uint8_t v_isShared_3143_; uint8_t v_isSharedCheck_3245_; 
v_val_3134_ = lean_ctor_get(v_a_3133_, 0);
lean_inc(v_val_3134_);
lean_dec_ref_known(v_a_3133_, 1);
v_snd_3135_ = lean_ctor_get(v_val_3134_, 1);
lean_inc(v_snd_3135_);
v_snd_3136_ = lean_ctor_get(v_snd_3135_, 1);
lean_inc(v_snd_3136_);
v_fst_3137_ = lean_ctor_get(v_val_3134_, 0);
lean_inc(v_fst_3137_);
lean_dec(v_val_3134_);
v_fst_3138_ = lean_ctor_get(v_snd_3135_, 0);
lean_inc(v_fst_3138_);
lean_dec(v_snd_3135_);
v_fst_3139_ = lean_ctor_get(v_snd_3136_, 0);
v_snd_3140_ = lean_ctor_get(v_snd_3136_, 1);
v_isSharedCheck_3245_ = !lean_is_exclusive(v_snd_3136_);
if (v_isSharedCheck_3245_ == 0)
{
v___x_3142_ = v_snd_3136_;
v_isShared_3143_ = v_isSharedCheck_3245_;
goto v_resetjp_3141_;
}
else
{
lean_inc(v_snd_3140_);
lean_inc(v_fst_3139_);
lean_dec(v_snd_3136_);
v___x_3142_ = lean_box(0);
v_isShared_3143_ = v_isSharedCheck_3245_;
goto v_resetjp_3141_;
}
v_resetjp_3141_:
{
lean_object* v___x_3144_; 
v___x_3144_ = l_Lean_Meta_matchConstructorApp_x3f(v_fst_3138_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
if (lean_ptr_tag(v___x_3144_) == 0)
{
lean_object* v_a_3145_; 
v_a_3145_ = lean_ctor_get(v___x_3144_, 0);
lean_inc(v_a_3145_);
lean_dec_ref_known(v___x_3144_, 1);
if (lean_obj_tag(v_a_3145_) == 1)
{
lean_object* v_val_3146_; lean_object* v___x_3147_; 
v_val_3146_ = lean_ctor_get(v_a_3145_, 0);
lean_inc(v_val_3146_);
lean_dec_ref_known(v_a_3145_, 1);
v___x_3147_ = l_Lean_Meta_matchConstructorApp_x3f(v_snd_3140_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
if (lean_ptr_tag(v___x_3147_) == 0)
{
lean_object* v_a_3148_; 
v_a_3148_ = lean_ctor_get(v___x_3147_, 0);
lean_inc(v_a_3148_);
lean_dec_ref_known(v___x_3147_, 1);
if (lean_obj_tag(v_a_3148_) == 1)
{
lean_object* v_val_3149_; lean_object* v___x_3151_; uint8_t v_isShared_3152_; uint8_t v_isSharedCheck_3228_; 
v_val_3149_ = lean_ctor_get(v_a_3148_, 0);
v_isSharedCheck_3228_ = !lean_is_exclusive(v_a_3148_);
if (v_isSharedCheck_3228_ == 0)
{
v___x_3151_ = v_a_3148_;
v_isShared_3152_ = v_isSharedCheck_3228_;
goto v_resetjp_3150_;
}
else
{
lean_inc(v_val_3149_);
lean_dec(v_a_3148_);
v___x_3151_ = lean_box(0);
v_isShared_3152_ = v_isSharedCheck_3228_;
goto v_resetjp_3150_;
}
v_resetjp_3150_:
{
lean_object* v_toConstantVal_3153_; lean_object* v_induct_3154_; lean_object* v___x_3155_; 
v_toConstantVal_3153_ = lean_ctor_get(v_val_3146_, 0);
lean_inc_ref(v_toConstantVal_3153_);
v_induct_3154_ = lean_ctor_get(v_val_3146_, 1);
lean_inc(v_induct_3154_);
lean_dec(v_val_3146_);
v___x_3155_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_3154_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
if (lean_ptr_tag(v___x_3155_) == 0)
{
lean_object* v_toConstantVal_3156_; lean_object* v_a_3157_; lean_object* v_name_3158_; lean_object* v_name_3159_; uint8_t v___x_3160_; 
v_toConstantVal_3156_ = lean_ctor_get(v_val_3149_, 0);
lean_inc_ref(v_toConstantVal_3156_);
lean_dec(v_val_3149_);
v_a_3157_ = lean_ctor_get(v___x_3155_, 0);
lean_inc(v_a_3157_);
lean_dec_ref_known(v___x_3155_, 1);
v_name_3158_ = lean_ctor_get(v_toConstantVal_3153_, 0);
lean_inc(v_name_3158_);
lean_dec_ref(v_toConstantVal_3153_);
v_name_3159_ = lean_ctor_get(v_toConstantVal_3156_, 0);
lean_inc(v_name_3159_);
lean_dec_ref(v_toConstantVal_3156_);
v___x_3160_ = lean_name_eq(v_name_3158_, v_name_3159_);
lean_dec(v_name_3159_);
lean_dec(v_name_3158_);
if (v___x_3160_ == 0)
{
uint8_t v___x_3161_; 
v___x_3161_ = lean_unbox(v_a_3157_);
lean_dec(v_a_3157_);
if (v___x_3161_ == 0)
{
lean_del_object(v___x_3151_);
lean_del_object(v___x_3142_);
lean_dec(v_fst_3139_);
lean_dec(v_fst_3137_);
v___y_3084_ = v_isEq_3127_;
v_isHEq_3085_ = v___x_2941_;
v___y_3086_ = v___y_3128_;
v___y_3087_ = v___y_3129_;
v___y_3088_ = v___y_3130_;
v___y_3089_ = v___y_3131_;
goto v___jp_3083_;
}
else
{
lean_object* v___x_3162_; 
v___x_3162_ = l_Lean_Meta_isExprDefEq(v_fst_3137_, v_fst_3139_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
if (lean_ptr_tag(v___x_3162_) == 0)
{
lean_object* v_a_3163_; uint8_t v___x_3164_; 
v_a_3163_ = lean_ctor_get(v___x_3162_, 0);
lean_inc(v_a_3163_);
lean_dec_ref_known(v___x_3162_, 1);
v___x_3164_ = lean_unbox(v_a_3163_);
lean_dec(v_a_3163_);
if (v___x_3164_ == 0)
{
lean_del_object(v___x_3151_);
lean_del_object(v___x_3142_);
v___y_3084_ = v_isEq_3127_;
v_isHEq_3085_ = v___x_2941_;
v___y_3086_ = v___y_3128_;
v___y_3087_ = v___y_3129_;
v___y_3088_ = v___y_3130_;
v___y_3089_ = v___y_3131_;
goto v___jp_3083_;
}
else
{
lean_object* v___x_3165_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec_ref(v_config_2930_);
lean_inc(v_mvarId_2931_);
v___x_3165_ = l_Lean_MVarId_getType(v_mvarId_2931_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
if (lean_ptr_tag(v___x_3165_) == 0)
{
lean_object* v_a_3166_; lean_object* v___x_3167_; lean_object* v___x_3168_; 
v_a_3166_ = lean_ctor_get(v___x_3165_, 0);
lean_inc(v_a_3166_);
lean_dec_ref_known(v___x_3165_, 1);
v___x_3167_ = l_Lean_LocalDecl_toExpr(v_val_2962_);
v___x_3168_ = l_Lean_Meta_mkEqOfHEq(v___x_3167_, v___x_2941_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
if (lean_ptr_tag(v___x_3168_) == 0)
{
lean_object* v_a_3169_; lean_object* v___x_3170_; 
v_a_3169_ = lean_ctor_get(v___x_3168_, 0);
lean_inc(v_a_3169_);
lean_dec_ref_known(v___x_3168_, 1);
v___x_3170_ = l_Lean_Meta_mkNoConfusion(v_a_3166_, v_a_3169_, v___y_3128_, v___y_3129_, v___y_3130_, v___y_3131_);
if (lean_ptr_tag(v___x_3170_) == 0)
{
lean_object* v_a_3171_; lean_object* v___x_3172_; 
v_a_3171_ = lean_ctor_get(v___x_3170_, 0);
lean_inc(v_a_3171_);
lean_dec_ref_known(v___x_3170_, 1);
v___x_3172_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2931_, v_a_3171_, v___y_3129_);
if (lean_ptr_tag(v___x_3172_) == 0)
{
lean_object* v___x_3173_; lean_object* v___x_3175_; 
lean_dec_ref_known(v___x_3172_, 1);
v___x_3173_ = lean_box(v___x_2941_);
if (v_isShared_3152_ == 0)
{
lean_ctor_set(v___x_3151_, 0, v___x_3173_);
v___x_3175_ = v___x_3151_;
goto v_reusejp_3174_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v___x_3173_);
v___x_3175_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3174_;
}
v_reusejp_3174_:
{
lean_object* v___x_3177_; 
if (v_isShared_3143_ == 0)
{
lean_ctor_set(v___x_3142_, 1, v___x_2966_);
lean_ctor_set(v___x_3142_, 0, v___x_3175_);
v___x_3177_ = v___x_3142_;
goto v_reusejp_3176_;
}
else
{
lean_object* v_reuseFailAlloc_3178_; 
v_reuseFailAlloc_3178_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3178_, 0, v___x_3175_);
lean_ctor_set(v_reuseFailAlloc_3178_, 1, v___x_2966_);
v___x_3177_ = v_reuseFailAlloc_3178_;
goto v_reusejp_3176_;
}
v_reusejp_3176_:
{
v_a_2948_ = v___x_3177_;
goto v___jp_2947_;
}
}
}
else
{
lean_object* v_a_3180_; lean_object* v___x_3182_; uint8_t v_isShared_3183_; uint8_t v_isSharedCheck_3187_; 
lean_del_object(v___x_3151_);
lean_del_object(v___x_3142_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_3180_ = lean_ctor_get(v___x_3172_, 0);
v_isSharedCheck_3187_ = !lean_is_exclusive(v___x_3172_);
if (v_isSharedCheck_3187_ == 0)
{
v___x_3182_ = v___x_3172_;
v_isShared_3183_ = v_isSharedCheck_3187_;
goto v_resetjp_3181_;
}
else
{
lean_inc(v_a_3180_);
lean_dec(v___x_3172_);
v___x_3182_ = lean_box(0);
v_isShared_3183_ = v_isSharedCheck_3187_;
goto v_resetjp_3181_;
}
v_resetjp_3181_:
{
lean_object* v___x_3185_; 
if (v_isShared_3183_ == 0)
{
v___x_3185_ = v___x_3182_;
goto v_reusejp_3184_;
}
else
{
lean_object* v_reuseFailAlloc_3186_; 
v_reuseFailAlloc_3186_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3186_, 0, v_a_3180_);
v___x_3185_ = v_reuseFailAlloc_3186_;
goto v_reusejp_3184_;
}
v_reusejp_3184_:
{
return v___x_3185_;
}
}
}
}
else
{
lean_object* v_a_3188_; lean_object* v___x_3190_; uint8_t v_isShared_3191_; uint8_t v_isSharedCheck_3195_; 
lean_del_object(v___x_3151_);
lean_del_object(v___x_3142_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3188_ = lean_ctor_get(v___x_3170_, 0);
v_isSharedCheck_3195_ = !lean_is_exclusive(v___x_3170_);
if (v_isSharedCheck_3195_ == 0)
{
v___x_3190_ = v___x_3170_;
v_isShared_3191_ = v_isSharedCheck_3195_;
goto v_resetjp_3189_;
}
else
{
lean_inc(v_a_3188_);
lean_dec(v___x_3170_);
v___x_3190_ = lean_box(0);
v_isShared_3191_ = v_isSharedCheck_3195_;
goto v_resetjp_3189_;
}
v_resetjp_3189_:
{
lean_object* v___x_3193_; 
if (v_isShared_3191_ == 0)
{
v___x_3193_ = v___x_3190_;
goto v_reusejp_3192_;
}
else
{
lean_object* v_reuseFailAlloc_3194_; 
v_reuseFailAlloc_3194_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3194_, 0, v_a_3188_);
v___x_3193_ = v_reuseFailAlloc_3194_;
goto v_reusejp_3192_;
}
v_reusejp_3192_:
{
return v___x_3193_;
}
}
}
}
else
{
lean_object* v_a_3196_; lean_object* v___x_3198_; uint8_t v_isShared_3199_; uint8_t v_isSharedCheck_3203_; 
lean_dec(v_a_3166_);
lean_del_object(v___x_3151_);
lean_del_object(v___x_3142_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3196_ = lean_ctor_get(v___x_3168_, 0);
v_isSharedCheck_3203_ = !lean_is_exclusive(v___x_3168_);
if (v_isSharedCheck_3203_ == 0)
{
v___x_3198_ = v___x_3168_;
v_isShared_3199_ = v_isSharedCheck_3203_;
goto v_resetjp_3197_;
}
else
{
lean_inc(v_a_3196_);
lean_dec(v___x_3168_);
v___x_3198_ = lean_box(0);
v_isShared_3199_ = v_isSharedCheck_3203_;
goto v_resetjp_3197_;
}
v_resetjp_3197_:
{
lean_object* v___x_3201_; 
if (v_isShared_3199_ == 0)
{
v___x_3201_ = v___x_3198_;
goto v_reusejp_3200_;
}
else
{
lean_object* v_reuseFailAlloc_3202_; 
v_reuseFailAlloc_3202_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3202_, 0, v_a_3196_);
v___x_3201_ = v_reuseFailAlloc_3202_;
goto v_reusejp_3200_;
}
v_reusejp_3200_:
{
return v___x_3201_;
}
}
}
}
else
{
lean_object* v_a_3204_; lean_object* v___x_3206_; uint8_t v_isShared_3207_; uint8_t v_isSharedCheck_3211_; 
lean_del_object(v___x_3151_);
lean_del_object(v___x_3142_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3204_ = lean_ctor_get(v___x_3165_, 0);
v_isSharedCheck_3211_ = !lean_is_exclusive(v___x_3165_);
if (v_isSharedCheck_3211_ == 0)
{
v___x_3206_ = v___x_3165_;
v_isShared_3207_ = v_isSharedCheck_3211_;
goto v_resetjp_3205_;
}
else
{
lean_inc(v_a_3204_);
lean_dec(v___x_3165_);
v___x_3206_ = lean_box(0);
v_isShared_3207_ = v_isSharedCheck_3211_;
goto v_resetjp_3205_;
}
v_resetjp_3205_:
{
lean_object* v___x_3209_; 
if (v_isShared_3207_ == 0)
{
v___x_3209_ = v___x_3206_;
goto v_reusejp_3208_;
}
else
{
lean_object* v_reuseFailAlloc_3210_; 
v_reuseFailAlloc_3210_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3210_, 0, v_a_3204_);
v___x_3209_ = v_reuseFailAlloc_3210_;
goto v_reusejp_3208_;
}
v_reusejp_3208_:
{
return v___x_3209_;
}
}
}
}
}
else
{
lean_object* v_a_3212_; lean_object* v___x_3214_; uint8_t v_isShared_3215_; uint8_t v_isSharedCheck_3219_; 
lean_del_object(v___x_3151_);
lean_del_object(v___x_3142_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3212_ = lean_ctor_get(v___x_3162_, 0);
v_isSharedCheck_3219_ = !lean_is_exclusive(v___x_3162_);
if (v_isSharedCheck_3219_ == 0)
{
v___x_3214_ = v___x_3162_;
v_isShared_3215_ = v_isSharedCheck_3219_;
goto v_resetjp_3213_;
}
else
{
lean_inc(v_a_3212_);
lean_dec(v___x_3162_);
v___x_3214_ = lean_box(0);
v_isShared_3215_ = v_isSharedCheck_3219_;
goto v_resetjp_3213_;
}
v_resetjp_3213_:
{
lean_object* v___x_3217_; 
if (v_isShared_3215_ == 0)
{
v___x_3217_ = v___x_3214_;
goto v_reusejp_3216_;
}
else
{
lean_object* v_reuseFailAlloc_3218_; 
v_reuseFailAlloc_3218_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3218_, 0, v_a_3212_);
v___x_3217_ = v_reuseFailAlloc_3218_;
goto v_reusejp_3216_;
}
v_reusejp_3216_:
{
return v___x_3217_;
}
}
}
}
}
else
{
lean_dec(v_a_3157_);
lean_del_object(v___x_3151_);
lean_del_object(v___x_3142_);
lean_dec(v_fst_3139_);
lean_dec(v_fst_3137_);
v___y_3084_ = v_isEq_3127_;
v_isHEq_3085_ = v___x_2941_;
v___y_3086_ = v___y_3128_;
v___y_3087_ = v___y_3129_;
v___y_3088_ = v___y_3130_;
v___y_3089_ = v___y_3131_;
goto v___jp_3083_;
}
}
else
{
lean_object* v_a_3220_; lean_object* v___x_3222_; uint8_t v_isShared_3223_; uint8_t v_isSharedCheck_3227_; 
lean_dec_ref(v_toConstantVal_3153_);
lean_del_object(v___x_3151_);
lean_dec(v_val_3149_);
lean_del_object(v___x_3142_);
lean_dec(v_fst_3139_);
lean_dec(v_fst_3137_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3220_ = lean_ctor_get(v___x_3155_, 0);
v_isSharedCheck_3227_ = !lean_is_exclusive(v___x_3155_);
if (v_isSharedCheck_3227_ == 0)
{
v___x_3222_ = v___x_3155_;
v_isShared_3223_ = v_isSharedCheck_3227_;
goto v_resetjp_3221_;
}
else
{
lean_inc(v_a_3220_);
lean_dec(v___x_3155_);
v___x_3222_ = lean_box(0);
v_isShared_3223_ = v_isSharedCheck_3227_;
goto v_resetjp_3221_;
}
v_resetjp_3221_:
{
lean_object* v___x_3225_; 
if (v_isShared_3223_ == 0)
{
v___x_3225_ = v___x_3222_;
goto v_reusejp_3224_;
}
else
{
lean_object* v_reuseFailAlloc_3226_; 
v_reuseFailAlloc_3226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3226_, 0, v_a_3220_);
v___x_3225_ = v_reuseFailAlloc_3226_;
goto v_reusejp_3224_;
}
v_reusejp_3224_:
{
return v___x_3225_;
}
}
}
}
}
else
{
lean_dec(v_a_3148_);
lean_dec(v_val_3146_);
lean_del_object(v___x_3142_);
lean_dec(v_fst_3139_);
lean_dec(v_fst_3137_);
v___y_3084_ = v_isEq_3127_;
v_isHEq_3085_ = v___x_2941_;
v___y_3086_ = v___y_3128_;
v___y_3087_ = v___y_3129_;
v___y_3088_ = v___y_3130_;
v___y_3089_ = v___y_3131_;
goto v___jp_3083_;
}
}
else
{
lean_object* v_a_3229_; lean_object* v___x_3231_; uint8_t v_isShared_3232_; uint8_t v_isSharedCheck_3236_; 
lean_dec(v_val_3146_);
lean_del_object(v___x_3142_);
lean_dec(v_fst_3139_);
lean_dec(v_fst_3137_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3229_ = lean_ctor_get(v___x_3147_, 0);
v_isSharedCheck_3236_ = !lean_is_exclusive(v___x_3147_);
if (v_isSharedCheck_3236_ == 0)
{
v___x_3231_ = v___x_3147_;
v_isShared_3232_ = v_isSharedCheck_3236_;
goto v_resetjp_3230_;
}
else
{
lean_inc(v_a_3229_);
lean_dec(v___x_3147_);
v___x_3231_ = lean_box(0);
v_isShared_3232_ = v_isSharedCheck_3236_;
goto v_resetjp_3230_;
}
v_resetjp_3230_:
{
lean_object* v___x_3234_; 
if (v_isShared_3232_ == 0)
{
v___x_3234_ = v___x_3231_;
goto v_reusejp_3233_;
}
else
{
lean_object* v_reuseFailAlloc_3235_; 
v_reuseFailAlloc_3235_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3235_, 0, v_a_3229_);
v___x_3234_ = v_reuseFailAlloc_3235_;
goto v_reusejp_3233_;
}
v_reusejp_3233_:
{
return v___x_3234_;
}
}
}
}
else
{
lean_dec(v_a_3145_);
lean_del_object(v___x_3142_);
lean_dec(v_snd_3140_);
lean_dec(v_fst_3139_);
lean_dec(v_fst_3137_);
v___y_3084_ = v_isEq_3127_;
v_isHEq_3085_ = v___x_2941_;
v___y_3086_ = v___y_3128_;
v___y_3087_ = v___y_3129_;
v___y_3088_ = v___y_3130_;
v___y_3089_ = v___y_3131_;
goto v___jp_3083_;
}
}
else
{
lean_object* v_a_3237_; lean_object* v___x_3239_; uint8_t v_isShared_3240_; uint8_t v_isSharedCheck_3244_; 
lean_del_object(v___x_3142_);
lean_dec(v_snd_3140_);
lean_dec(v_fst_3139_);
lean_dec(v_fst_3137_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3237_ = lean_ctor_get(v___x_3144_, 0);
v_isSharedCheck_3244_ = !lean_is_exclusive(v___x_3144_);
if (v_isSharedCheck_3244_ == 0)
{
v___x_3239_ = v___x_3144_;
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
else
{
lean_inc(v_a_3237_);
lean_dec(v___x_3144_);
v___x_3239_ = lean_box(0);
v_isShared_3240_ = v_isSharedCheck_3244_;
goto v_resetjp_3238_;
}
v_resetjp_3238_:
{
lean_object* v___x_3242_; 
if (v_isShared_3240_ == 0)
{
v___x_3242_ = v___x_3239_;
goto v_reusejp_3241_;
}
else
{
lean_object* v_reuseFailAlloc_3243_; 
v_reuseFailAlloc_3243_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3243_, 0, v_a_3237_);
v___x_3242_ = v_reuseFailAlloc_3243_;
goto v_reusejp_3241_;
}
v_reusejp_3241_:
{
return v___x_3242_;
}
}
}
}
}
else
{
lean_dec(v_a_3133_);
v___y_3084_ = v_isEq_3127_;
v_isHEq_3085_ = v___x_2994_;
v___y_3086_ = v___y_3128_;
v___y_3087_ = v___y_3129_;
v___y_3088_ = v___y_3130_;
v___y_3089_ = v___y_3131_;
goto v___jp_3083_;
}
}
else
{
lean_object* v_a_3246_; lean_object* v___x_3248_; uint8_t v_isShared_3249_; uint8_t v_isSharedCheck_3253_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3246_ = lean_ctor_get(v___x_3132_, 0);
v_isSharedCheck_3253_ = !lean_is_exclusive(v___x_3132_);
if (v_isSharedCheck_3253_ == 0)
{
v___x_3248_ = v___x_3132_;
v_isShared_3249_ = v_isSharedCheck_3253_;
goto v_resetjp_3247_;
}
else
{
lean_inc(v_a_3246_);
lean_dec(v___x_3132_);
v___x_3248_ = lean_box(0);
v_isShared_3249_ = v_isSharedCheck_3253_;
goto v_resetjp_3247_;
}
v_resetjp_3247_:
{
lean_object* v___x_3251_; 
if (v_isShared_3249_ == 0)
{
v___x_3251_ = v___x_3248_;
goto v_reusejp_3250_;
}
else
{
lean_object* v_reuseFailAlloc_3252_; 
v_reuseFailAlloc_3252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3252_, 0, v_a_3246_);
v___x_3251_ = v_reuseFailAlloc_3252_;
goto v_reusejp_3250_;
}
v_reusejp_3250_:
{
return v___x_3251_;
}
}
}
}
v___jp_3254_:
{
lean_object* v___x_3259_; 
lean_inc_ref(v___x_2995_);
v___x_3259_ = l_Lean_Meta_matchEq_x3f(v___x_2995_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_);
if (lean_ptr_tag(v___x_3259_) == 0)
{
lean_object* v_a_3260_; 
v_a_3260_ = lean_ctor_get(v___x_3259_, 0);
lean_inc(v_a_3260_);
lean_dec_ref_known(v___x_3259_, 1);
if (lean_obj_tag(v_a_3260_) == 1)
{
lean_object* v_val_3261_; lean_object* v_snd_3262_; lean_object* v_fst_3263_; lean_object* v_snd_3264_; lean_object* v___x_3266_; uint8_t v_isShared_3267_; uint8_t v_isSharedCheck_3348_; 
v_val_3261_ = lean_ctor_get(v_a_3260_, 0);
lean_inc(v_val_3261_);
lean_dec_ref_known(v_a_3260_, 1);
v_snd_3262_ = lean_ctor_get(v_val_3261_, 1);
lean_inc(v_snd_3262_);
lean_dec(v_val_3261_);
v_fst_3263_ = lean_ctor_get(v_snd_3262_, 0);
v_snd_3264_ = lean_ctor_get(v_snd_3262_, 1);
v_isSharedCheck_3348_ = !lean_is_exclusive(v_snd_3262_);
if (v_isSharedCheck_3348_ == 0)
{
v___x_3266_ = v_snd_3262_;
v_isShared_3267_ = v_isSharedCheck_3348_;
goto v_resetjp_3265_;
}
else
{
lean_inc(v_snd_3264_);
lean_inc(v_fst_3263_);
lean_dec(v_snd_3262_);
v___x_3266_ = lean_box(0);
v_isShared_3267_ = v_isSharedCheck_3348_;
goto v_resetjp_3265_;
}
v_resetjp_3265_:
{
lean_object* v___x_3268_; 
v___x_3268_ = l_Lean_Meta_matchConstructorApp_x3f(v_fst_3263_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_);
if (lean_ptr_tag(v___x_3268_) == 0)
{
lean_object* v_a_3269_; 
v_a_3269_ = lean_ctor_get(v___x_3268_, 0);
lean_inc(v_a_3269_);
lean_dec_ref_known(v___x_3268_, 1);
if (lean_obj_tag(v_a_3269_) == 1)
{
lean_object* v_val_3270_; lean_object* v___x_3271_; 
v_val_3270_ = lean_ctor_get(v_a_3269_, 0);
lean_inc(v_val_3270_);
lean_dec_ref_known(v_a_3269_, 1);
v___x_3271_ = l_Lean_Meta_matchConstructorApp_x3f(v_snd_3264_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_);
if (lean_ptr_tag(v___x_3271_) == 0)
{
lean_object* v_a_3272_; 
v_a_3272_ = lean_ctor_get(v___x_3271_, 0);
lean_inc(v_a_3272_);
lean_dec_ref_known(v___x_3271_, 1);
if (lean_obj_tag(v_a_3272_) == 1)
{
lean_object* v_val_3273_; lean_object* v___x_3275_; uint8_t v_isShared_3276_; uint8_t v_isSharedCheck_3331_; 
v_val_3273_ = lean_ctor_get(v_a_3272_, 0);
v_isSharedCheck_3331_ = !lean_is_exclusive(v_a_3272_);
if (v_isSharedCheck_3331_ == 0)
{
v___x_3275_ = v_a_3272_;
v_isShared_3276_ = v_isSharedCheck_3331_;
goto v_resetjp_3274_;
}
else
{
lean_inc(v_val_3273_);
lean_dec(v_a_3272_);
v___x_3275_ = lean_box(0);
v_isShared_3276_ = v_isSharedCheck_3331_;
goto v_resetjp_3274_;
}
v_resetjp_3274_:
{
lean_object* v_toConstantVal_3277_; lean_object* v_induct_3278_; lean_object* v___x_3279_; 
v_toConstantVal_3277_ = lean_ctor_get(v_val_3270_, 0);
lean_inc_ref(v_toConstantVal_3277_);
v_induct_3278_ = lean_ctor_get(v_val_3270_, 1);
lean_inc(v_induct_3278_);
lean_dec(v_val_3270_);
v___x_3279_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_3278_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_);
if (lean_ptr_tag(v___x_3279_) == 0)
{
lean_object* v_toConstantVal_3280_; lean_object* v_a_3281_; lean_object* v_name_3282_; lean_object* v_name_3283_; uint8_t v___x_3284_; 
v_toConstantVal_3280_ = lean_ctor_get(v_val_3273_, 0);
lean_inc_ref(v_toConstantVal_3280_);
lean_dec(v_val_3273_);
v_a_3281_ = lean_ctor_get(v___x_3279_, 0);
lean_inc(v_a_3281_);
lean_dec_ref_known(v___x_3279_, 1);
v_name_3282_ = lean_ctor_get(v_toConstantVal_3277_, 0);
lean_inc(v_name_3282_);
lean_dec_ref(v_toConstantVal_3277_);
v_name_3283_ = lean_ctor_get(v_toConstantVal_3280_, 0);
lean_inc(v_name_3283_);
lean_dec_ref(v_toConstantVal_3280_);
v___x_3284_ = lean_name_eq(v_name_3282_, v_name_3283_);
lean_dec(v_name_3283_);
lean_dec(v_name_3282_);
if (v___x_3284_ == 0)
{
uint8_t v___x_3285_; 
v___x_3285_ = lean_unbox(v_a_3281_);
lean_dec(v_a_3281_);
if (v___x_3285_ == 0)
{
lean_del_object(v___x_3275_);
lean_del_object(v___x_3266_);
v_isEq_3127_ = v___x_2941_;
v___y_3128_ = v___y_3255_;
v___y_3129_ = v___y_3256_;
v___y_3130_ = v___y_3257_;
v___y_3131_ = v___y_3258_;
goto v___jp_3126_;
}
else
{
lean_object* v___x_3286_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec_ref(v_config_2930_);
lean_inc(v_mvarId_2931_);
v___x_3286_ = l_Lean_MVarId_getType(v_mvarId_2931_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_);
if (lean_ptr_tag(v___x_3286_) == 0)
{
lean_object* v_a_3287_; lean_object* v___x_3288_; lean_object* v___x_3289_; 
v_a_3287_ = lean_ctor_get(v___x_3286_, 0);
lean_inc(v_a_3287_);
lean_dec_ref_known(v___x_3286_, 1);
v___x_3288_ = l_Lean_LocalDecl_toExpr(v_val_2962_);
v___x_3289_ = l_Lean_Meta_mkNoConfusion(v_a_3287_, v___x_3288_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_);
if (lean_ptr_tag(v___x_3289_) == 0)
{
lean_object* v_a_3290_; lean_object* v___x_3291_; 
v_a_3290_ = lean_ctor_get(v___x_3289_, 0);
lean_inc(v_a_3290_);
lean_dec_ref_known(v___x_3289_, 1);
v___x_3291_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2931_, v_a_3290_, v___y_3256_);
if (lean_ptr_tag(v___x_3291_) == 0)
{
lean_object* v___x_3292_; lean_object* v___x_3294_; 
lean_dec_ref_known(v___x_3291_, 1);
v___x_3292_ = lean_box(v___x_2941_);
if (v_isShared_3276_ == 0)
{
lean_ctor_set(v___x_3275_, 0, v___x_3292_);
v___x_3294_ = v___x_3275_;
goto v_reusejp_3293_;
}
else
{
lean_object* v_reuseFailAlloc_3298_; 
v_reuseFailAlloc_3298_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3298_, 0, v___x_3292_);
v___x_3294_ = v_reuseFailAlloc_3298_;
goto v_reusejp_3293_;
}
v_reusejp_3293_:
{
lean_object* v___x_3296_; 
if (v_isShared_3267_ == 0)
{
lean_ctor_set(v___x_3266_, 1, v___x_2966_);
lean_ctor_set(v___x_3266_, 0, v___x_3294_);
v___x_3296_ = v___x_3266_;
goto v_reusejp_3295_;
}
else
{
lean_object* v_reuseFailAlloc_3297_; 
v_reuseFailAlloc_3297_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3297_, 0, v___x_3294_);
lean_ctor_set(v_reuseFailAlloc_3297_, 1, v___x_2966_);
v___x_3296_ = v_reuseFailAlloc_3297_;
goto v_reusejp_3295_;
}
v_reusejp_3295_:
{
v_a_2948_ = v___x_3296_;
goto v___jp_2947_;
}
}
}
else
{
lean_object* v_a_3299_; lean_object* v___x_3301_; uint8_t v_isShared_3302_; uint8_t v_isSharedCheck_3306_; 
lean_del_object(v___x_3275_);
lean_del_object(v___x_3266_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_3299_ = lean_ctor_get(v___x_3291_, 0);
v_isSharedCheck_3306_ = !lean_is_exclusive(v___x_3291_);
if (v_isSharedCheck_3306_ == 0)
{
v___x_3301_ = v___x_3291_;
v_isShared_3302_ = v_isSharedCheck_3306_;
goto v_resetjp_3300_;
}
else
{
lean_inc(v_a_3299_);
lean_dec(v___x_3291_);
v___x_3301_ = lean_box(0);
v_isShared_3302_ = v_isSharedCheck_3306_;
goto v_resetjp_3300_;
}
v_resetjp_3300_:
{
lean_object* v___x_3304_; 
if (v_isShared_3302_ == 0)
{
v___x_3304_ = v___x_3301_;
goto v_reusejp_3303_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v_a_3299_);
v___x_3304_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3303_;
}
v_reusejp_3303_:
{
return v___x_3304_;
}
}
}
}
else
{
lean_object* v_a_3307_; lean_object* v___x_3309_; uint8_t v_isShared_3310_; uint8_t v_isSharedCheck_3314_; 
lean_del_object(v___x_3275_);
lean_del_object(v___x_3266_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3307_ = lean_ctor_get(v___x_3289_, 0);
v_isSharedCheck_3314_ = !lean_is_exclusive(v___x_3289_);
if (v_isSharedCheck_3314_ == 0)
{
v___x_3309_ = v___x_3289_;
v_isShared_3310_ = v_isSharedCheck_3314_;
goto v_resetjp_3308_;
}
else
{
lean_inc(v_a_3307_);
lean_dec(v___x_3289_);
v___x_3309_ = lean_box(0);
v_isShared_3310_ = v_isSharedCheck_3314_;
goto v_resetjp_3308_;
}
v_resetjp_3308_:
{
lean_object* v___x_3312_; 
if (v_isShared_3310_ == 0)
{
v___x_3312_ = v___x_3309_;
goto v_reusejp_3311_;
}
else
{
lean_object* v_reuseFailAlloc_3313_; 
v_reuseFailAlloc_3313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3313_, 0, v_a_3307_);
v___x_3312_ = v_reuseFailAlloc_3313_;
goto v_reusejp_3311_;
}
v_reusejp_3311_:
{
return v___x_3312_;
}
}
}
}
else
{
lean_object* v_a_3315_; lean_object* v___x_3317_; uint8_t v_isShared_3318_; uint8_t v_isSharedCheck_3322_; 
lean_del_object(v___x_3275_);
lean_del_object(v___x_3266_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3315_ = lean_ctor_get(v___x_3286_, 0);
v_isSharedCheck_3322_ = !lean_is_exclusive(v___x_3286_);
if (v_isSharedCheck_3322_ == 0)
{
v___x_3317_ = v___x_3286_;
v_isShared_3318_ = v_isSharedCheck_3322_;
goto v_resetjp_3316_;
}
else
{
lean_inc(v_a_3315_);
lean_dec(v___x_3286_);
v___x_3317_ = lean_box(0);
v_isShared_3318_ = v_isSharedCheck_3322_;
goto v_resetjp_3316_;
}
v_resetjp_3316_:
{
lean_object* v___x_3320_; 
if (v_isShared_3318_ == 0)
{
v___x_3320_ = v___x_3317_;
goto v_reusejp_3319_;
}
else
{
lean_object* v_reuseFailAlloc_3321_; 
v_reuseFailAlloc_3321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3321_, 0, v_a_3315_);
v___x_3320_ = v_reuseFailAlloc_3321_;
goto v_reusejp_3319_;
}
v_reusejp_3319_:
{
return v___x_3320_;
}
}
}
}
}
else
{
lean_dec(v_a_3281_);
lean_del_object(v___x_3275_);
lean_del_object(v___x_3266_);
v_isEq_3127_ = v___x_2941_;
v___y_3128_ = v___y_3255_;
v___y_3129_ = v___y_3256_;
v___y_3130_ = v___y_3257_;
v___y_3131_ = v___y_3258_;
goto v___jp_3126_;
}
}
else
{
lean_object* v_a_3323_; lean_object* v___x_3325_; uint8_t v_isShared_3326_; uint8_t v_isSharedCheck_3330_; 
lean_dec_ref(v_toConstantVal_3277_);
lean_del_object(v___x_3275_);
lean_dec(v_val_3273_);
lean_del_object(v___x_3266_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3323_ = lean_ctor_get(v___x_3279_, 0);
v_isSharedCheck_3330_ = !lean_is_exclusive(v___x_3279_);
if (v_isSharedCheck_3330_ == 0)
{
v___x_3325_ = v___x_3279_;
v_isShared_3326_ = v_isSharedCheck_3330_;
goto v_resetjp_3324_;
}
else
{
lean_inc(v_a_3323_);
lean_dec(v___x_3279_);
v___x_3325_ = lean_box(0);
v_isShared_3326_ = v_isSharedCheck_3330_;
goto v_resetjp_3324_;
}
v_resetjp_3324_:
{
lean_object* v___x_3328_; 
if (v_isShared_3326_ == 0)
{
v___x_3328_ = v___x_3325_;
goto v_reusejp_3327_;
}
else
{
lean_object* v_reuseFailAlloc_3329_; 
v_reuseFailAlloc_3329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3329_, 0, v_a_3323_);
v___x_3328_ = v_reuseFailAlloc_3329_;
goto v_reusejp_3327_;
}
v_reusejp_3327_:
{
return v___x_3328_;
}
}
}
}
}
else
{
lean_dec(v_a_3272_);
lean_dec(v_val_3270_);
lean_del_object(v___x_3266_);
v_isEq_3127_ = v___x_2941_;
v___y_3128_ = v___y_3255_;
v___y_3129_ = v___y_3256_;
v___y_3130_ = v___y_3257_;
v___y_3131_ = v___y_3258_;
goto v___jp_3126_;
}
}
else
{
lean_object* v_a_3332_; lean_object* v___x_3334_; uint8_t v_isShared_3335_; uint8_t v_isSharedCheck_3339_; 
lean_dec(v_val_3270_);
lean_del_object(v___x_3266_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3332_ = lean_ctor_get(v___x_3271_, 0);
v_isSharedCheck_3339_ = !lean_is_exclusive(v___x_3271_);
if (v_isSharedCheck_3339_ == 0)
{
v___x_3334_ = v___x_3271_;
v_isShared_3335_ = v_isSharedCheck_3339_;
goto v_resetjp_3333_;
}
else
{
lean_inc(v_a_3332_);
lean_dec(v___x_3271_);
v___x_3334_ = lean_box(0);
v_isShared_3335_ = v_isSharedCheck_3339_;
goto v_resetjp_3333_;
}
v_resetjp_3333_:
{
lean_object* v___x_3337_; 
if (v_isShared_3335_ == 0)
{
v___x_3337_ = v___x_3334_;
goto v_reusejp_3336_;
}
else
{
lean_object* v_reuseFailAlloc_3338_; 
v_reuseFailAlloc_3338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3338_, 0, v_a_3332_);
v___x_3337_ = v_reuseFailAlloc_3338_;
goto v_reusejp_3336_;
}
v_reusejp_3336_:
{
return v___x_3337_;
}
}
}
}
else
{
lean_dec(v_a_3269_);
lean_del_object(v___x_3266_);
lean_dec(v_snd_3264_);
v_isEq_3127_ = v___x_2941_;
v___y_3128_ = v___y_3255_;
v___y_3129_ = v___y_3256_;
v___y_3130_ = v___y_3257_;
v___y_3131_ = v___y_3258_;
goto v___jp_3126_;
}
}
else
{
lean_object* v_a_3340_; lean_object* v___x_3342_; uint8_t v_isShared_3343_; uint8_t v_isSharedCheck_3347_; 
lean_del_object(v___x_3266_);
lean_dec(v_snd_3264_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3340_ = lean_ctor_get(v___x_3268_, 0);
v_isSharedCheck_3347_ = !lean_is_exclusive(v___x_3268_);
if (v_isSharedCheck_3347_ == 0)
{
v___x_3342_ = v___x_3268_;
v_isShared_3343_ = v_isSharedCheck_3347_;
goto v_resetjp_3341_;
}
else
{
lean_inc(v_a_3340_);
lean_dec(v___x_3268_);
v___x_3342_ = lean_box(0);
v_isShared_3343_ = v_isSharedCheck_3347_;
goto v_resetjp_3341_;
}
v_resetjp_3341_:
{
lean_object* v___x_3345_; 
if (v_isShared_3343_ == 0)
{
v___x_3345_ = v___x_3342_;
goto v_reusejp_3344_;
}
else
{
lean_object* v_reuseFailAlloc_3346_; 
v_reuseFailAlloc_3346_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3346_, 0, v_a_3340_);
v___x_3345_ = v_reuseFailAlloc_3346_;
goto v_reusejp_3344_;
}
v_reusejp_3344_:
{
return v___x_3345_;
}
}
}
}
}
else
{
lean_dec(v_a_3260_);
v_isEq_3127_ = v___x_2994_;
v___y_3128_ = v___y_3255_;
v___y_3129_ = v___y_3256_;
v___y_3130_ = v___y_3257_;
v___y_3131_ = v___y_3258_;
goto v___jp_3126_;
}
}
else
{
lean_object* v_a_3349_; lean_object* v___x_3351_; uint8_t v_isShared_3352_; uint8_t v_isSharedCheck_3356_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3349_ = lean_ctor_get(v___x_3259_, 0);
v_isSharedCheck_3356_ = !lean_is_exclusive(v___x_3259_);
if (v_isSharedCheck_3356_ == 0)
{
v___x_3351_ = v___x_3259_;
v_isShared_3352_ = v_isSharedCheck_3356_;
goto v_resetjp_3350_;
}
else
{
lean_inc(v_a_3349_);
lean_dec(v___x_3259_);
v___x_3351_ = lean_box(0);
v_isShared_3352_ = v_isSharedCheck_3356_;
goto v_resetjp_3350_;
}
v_resetjp_3350_:
{
lean_object* v___x_3354_; 
if (v_isShared_3352_ == 0)
{
v___x_3354_ = v___x_3351_;
goto v_reusejp_3353_;
}
else
{
lean_object* v_reuseFailAlloc_3355_; 
v_reuseFailAlloc_3355_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3355_, 0, v_a_3349_);
v___x_3354_ = v_reuseFailAlloc_3355_;
goto v_reusejp_3353_;
}
v_reusejp_3353_:
{
return v___x_3354_;
}
}
}
}
v___jp_3357_:
{
lean_object* v___x_3362_; 
lean_inc_ref(v___x_2995_);
v___x_3362_ = l_Lean_refutableHasNotBit_x3f(v___x_2995_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
if (lean_ptr_tag(v___x_3362_) == 0)
{
lean_object* v_a_3363_; 
v_a_3363_ = lean_ctor_get(v___x_3362_, 0);
lean_inc(v_a_3363_);
lean_dec_ref_known(v___x_3362_, 1);
if (lean_obj_tag(v_a_3363_) == 1)
{
lean_object* v_val_3364_; lean_object* v___x_3366_; uint8_t v_isShared_3367_; uint8_t v_isSharedCheck_3403_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec_ref(v_config_2930_);
v_val_3364_ = lean_ctor_get(v_a_3363_, 0);
v_isSharedCheck_3403_ = !lean_is_exclusive(v_a_3363_);
if (v_isSharedCheck_3403_ == 0)
{
v___x_3366_ = v_a_3363_;
v_isShared_3367_ = v_isSharedCheck_3403_;
goto v_resetjp_3365_;
}
else
{
lean_inc(v_val_3364_);
lean_dec(v_a_3363_);
v___x_3366_ = lean_box(0);
v_isShared_3367_ = v_isSharedCheck_3403_;
goto v_resetjp_3365_;
}
v_resetjp_3365_:
{
lean_object* v___x_3368_; 
lean_inc(v_mvarId_2931_);
v___x_3368_ = l_Lean_MVarId_getType(v_mvarId_2931_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
if (lean_ptr_tag(v___x_3368_) == 0)
{
lean_object* v_a_3369_; lean_object* v___x_3370_; lean_object* v___x_3371_; 
v_a_3369_ = lean_ctor_get(v___x_3368_, 0);
lean_inc(v_a_3369_);
lean_dec_ref_known(v___x_3368_, 1);
v___x_3370_ = l_Lean_LocalDecl_toExpr(v_val_2962_);
v___x_3371_ = l_Lean_Meta_mkAbsurd(v_a_3369_, v_val_3364_, v___x_3370_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
if (lean_ptr_tag(v___x_3371_) == 0)
{
lean_object* v_a_3372_; lean_object* v___x_3373_; 
v_a_3372_ = lean_ctor_get(v___x_3371_, 0);
lean_inc(v_a_3372_);
lean_dec_ref_known(v___x_3371_, 1);
v___x_3373_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2931_, v_a_3372_, v___y_3359_);
if (lean_ptr_tag(v___x_3373_) == 0)
{
lean_object* v___x_3374_; lean_object* v___x_3376_; 
lean_dec_ref_known(v___x_3373_, 1);
v___x_3374_ = lean_box(v___x_2941_);
if (v_isShared_3367_ == 0)
{
lean_ctor_set(v___x_3366_, 0, v___x_3374_);
v___x_3376_ = v___x_3366_;
goto v_reusejp_3375_;
}
else
{
lean_object* v_reuseFailAlloc_3378_; 
v_reuseFailAlloc_3378_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3378_, 0, v___x_3374_);
v___x_3376_ = v_reuseFailAlloc_3378_;
goto v_reusejp_3375_;
}
v_reusejp_3375_:
{
lean_object* v___x_3377_; 
v___x_3377_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3377_, 0, v___x_3376_);
lean_ctor_set(v___x_3377_, 1, v___x_2966_);
v_a_2948_ = v___x_3377_;
goto v___jp_2947_;
}
}
else
{
lean_object* v_a_3379_; lean_object* v___x_3381_; uint8_t v_isShared_3382_; uint8_t v_isSharedCheck_3386_; 
lean_del_object(v___x_3366_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_3379_ = lean_ctor_get(v___x_3373_, 0);
v_isSharedCheck_3386_ = !lean_is_exclusive(v___x_3373_);
if (v_isSharedCheck_3386_ == 0)
{
v___x_3381_ = v___x_3373_;
v_isShared_3382_ = v_isSharedCheck_3386_;
goto v_resetjp_3380_;
}
else
{
lean_inc(v_a_3379_);
lean_dec(v___x_3373_);
v___x_3381_ = lean_box(0);
v_isShared_3382_ = v_isSharedCheck_3386_;
goto v_resetjp_3380_;
}
v_resetjp_3380_:
{
lean_object* v___x_3384_; 
if (v_isShared_3382_ == 0)
{
v___x_3384_ = v___x_3381_;
goto v_reusejp_3383_;
}
else
{
lean_object* v_reuseFailAlloc_3385_; 
v_reuseFailAlloc_3385_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3385_, 0, v_a_3379_);
v___x_3384_ = v_reuseFailAlloc_3385_;
goto v_reusejp_3383_;
}
v_reusejp_3383_:
{
return v___x_3384_;
}
}
}
}
else
{
lean_object* v_a_3387_; lean_object* v___x_3389_; uint8_t v_isShared_3390_; uint8_t v_isSharedCheck_3394_; 
lean_del_object(v___x_3366_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3387_ = lean_ctor_get(v___x_3371_, 0);
v_isSharedCheck_3394_ = !lean_is_exclusive(v___x_3371_);
if (v_isSharedCheck_3394_ == 0)
{
v___x_3389_ = v___x_3371_;
v_isShared_3390_ = v_isSharedCheck_3394_;
goto v_resetjp_3388_;
}
else
{
lean_inc(v_a_3387_);
lean_dec(v___x_3371_);
v___x_3389_ = lean_box(0);
v_isShared_3390_ = v_isSharedCheck_3394_;
goto v_resetjp_3388_;
}
v_resetjp_3388_:
{
lean_object* v___x_3392_; 
if (v_isShared_3390_ == 0)
{
v___x_3392_ = v___x_3389_;
goto v_reusejp_3391_;
}
else
{
lean_object* v_reuseFailAlloc_3393_; 
v_reuseFailAlloc_3393_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3393_, 0, v_a_3387_);
v___x_3392_ = v_reuseFailAlloc_3393_;
goto v_reusejp_3391_;
}
v_reusejp_3391_:
{
return v___x_3392_;
}
}
}
}
else
{
lean_object* v_a_3395_; lean_object* v___x_3397_; uint8_t v_isShared_3398_; uint8_t v_isSharedCheck_3402_; 
lean_del_object(v___x_3366_);
lean_dec(v_val_3364_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3395_ = lean_ctor_get(v___x_3368_, 0);
v_isSharedCheck_3402_ = !lean_is_exclusive(v___x_3368_);
if (v_isSharedCheck_3402_ == 0)
{
v___x_3397_ = v___x_3368_;
v_isShared_3398_ = v_isSharedCheck_3402_;
goto v_resetjp_3396_;
}
else
{
lean_inc(v_a_3395_);
lean_dec(v___x_3368_);
v___x_3397_ = lean_box(0);
v_isShared_3398_ = v_isSharedCheck_3402_;
goto v_resetjp_3396_;
}
v_resetjp_3396_:
{
lean_object* v___x_3400_; 
if (v_isShared_3398_ == 0)
{
v___x_3400_ = v___x_3397_;
goto v_reusejp_3399_;
}
else
{
lean_object* v_reuseFailAlloc_3401_; 
v_reuseFailAlloc_3401_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3401_, 0, v_a_3395_);
v___x_3400_ = v_reuseFailAlloc_3401_;
goto v_reusejp_3399_;
}
v_reusejp_3399_:
{
return v___x_3400_;
}
}
}
}
}
else
{
lean_object* v___x_3404_; 
lean_dec(v_a_3363_);
lean_inc_ref(v___x_2995_);
v___x_3404_ = l_Lean_Meta_matchNe_x3f(v___x_2995_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
if (lean_ptr_tag(v___x_3404_) == 0)
{
lean_object* v_a_3405_; 
v_a_3405_ = lean_ctor_get(v___x_3404_, 0);
lean_inc(v_a_3405_);
lean_dec_ref_known(v___x_3404_, 1);
if (lean_obj_tag(v_a_3405_) == 1)
{
lean_object* v_val_3406_; lean_object* v___x_3408_; uint8_t v_isShared_3409_; uint8_t v_isSharedCheck_3475_; 
v_val_3406_ = lean_ctor_get(v_a_3405_, 0);
v_isSharedCheck_3475_ = !lean_is_exclusive(v_a_3405_);
if (v_isSharedCheck_3475_ == 0)
{
v___x_3408_ = v_a_3405_;
v_isShared_3409_ = v_isSharedCheck_3475_;
goto v_resetjp_3407_;
}
else
{
lean_inc(v_val_3406_);
lean_dec(v_a_3405_);
v___x_3408_ = lean_box(0);
v_isShared_3409_ = v_isSharedCheck_3475_;
goto v_resetjp_3407_;
}
v_resetjp_3407_:
{
lean_object* v_snd_3410_; lean_object* v_fst_3411_; lean_object* v_snd_3412_; lean_object* v___x_3414_; uint8_t v_isShared_3415_; uint8_t v_isSharedCheck_3474_; 
v_snd_3410_ = lean_ctor_get(v_val_3406_, 1);
lean_inc(v_snd_3410_);
lean_dec(v_val_3406_);
v_fst_3411_ = lean_ctor_get(v_snd_3410_, 0);
v_snd_3412_ = lean_ctor_get(v_snd_3410_, 1);
v_isSharedCheck_3474_ = !lean_is_exclusive(v_snd_3410_);
if (v_isSharedCheck_3474_ == 0)
{
v___x_3414_ = v_snd_3410_;
v_isShared_3415_ = v_isSharedCheck_3474_;
goto v_resetjp_3413_;
}
else
{
lean_inc(v_snd_3412_);
lean_inc(v_fst_3411_);
lean_dec(v_snd_3410_);
v___x_3414_ = lean_box(0);
v_isShared_3415_ = v_isSharedCheck_3474_;
goto v_resetjp_3413_;
}
v_resetjp_3413_:
{
lean_object* v___x_3416_; 
lean_inc(v_fst_3411_);
v___x_3416_ = l_Lean_Meta_isExprDefEq(v_fst_3411_, v_snd_3412_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
if (lean_ptr_tag(v___x_3416_) == 0)
{
lean_object* v_a_3417_; uint8_t v___x_3418_; 
v_a_3417_ = lean_ctor_get(v___x_3416_, 0);
lean_inc(v_a_3417_);
lean_dec_ref_known(v___x_3416_, 1);
v___x_3418_ = lean_unbox(v_a_3417_);
lean_dec(v_a_3417_);
if (v___x_3418_ == 0)
{
lean_del_object(v___x_3414_);
lean_dec(v_fst_3411_);
lean_del_object(v___x_3408_);
v___y_3255_ = v___y_3358_;
v___y_3256_ = v___y_3359_;
v___y_3257_ = v___y_3360_;
v___y_3258_ = v___y_3361_;
goto v___jp_3254_;
}
else
{
lean_object* v___x_3419_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec_ref(v_config_2930_);
lean_inc(v_mvarId_2931_);
v___x_3419_ = l_Lean_MVarId_getType(v_mvarId_2931_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
if (lean_ptr_tag(v___x_3419_) == 0)
{
lean_object* v_a_3420_; lean_object* v___x_3421_; 
v_a_3420_ = lean_ctor_get(v___x_3419_, 0);
lean_inc(v_a_3420_);
lean_dec_ref_known(v___x_3419_, 1);
v___x_3421_ = l_Lean_Meta_mkEqRefl(v_fst_3411_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
if (lean_ptr_tag(v___x_3421_) == 0)
{
lean_object* v_a_3422_; lean_object* v___x_3423_; lean_object* v___x_3424_; 
v_a_3422_ = lean_ctor_get(v___x_3421_, 0);
lean_inc(v_a_3422_);
lean_dec_ref_known(v___x_3421_, 1);
v___x_3423_ = l_Lean_LocalDecl_toExpr(v_val_2962_);
v___x_3424_ = l_Lean_Meta_mkAbsurd(v_a_3420_, v_a_3422_, v___x_3423_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_);
if (lean_ptr_tag(v___x_3424_) == 0)
{
lean_object* v_a_3425_; lean_object* v___x_3426_; 
v_a_3425_ = lean_ctor_get(v___x_3424_, 0);
lean_inc(v_a_3425_);
lean_dec_ref_known(v___x_3424_, 1);
v___x_3426_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_2931_, v_a_3425_, v___y_3359_);
if (lean_ptr_tag(v___x_3426_) == 0)
{
lean_object* v___x_3427_; lean_object* v___x_3429_; 
lean_dec_ref_known(v___x_3426_, 1);
v___x_3427_ = lean_box(v___x_2941_);
if (v_isShared_3409_ == 0)
{
lean_ctor_set(v___x_3408_, 0, v___x_3427_);
v___x_3429_ = v___x_3408_;
goto v_reusejp_3428_;
}
else
{
lean_object* v_reuseFailAlloc_3433_; 
v_reuseFailAlloc_3433_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3433_, 0, v___x_3427_);
v___x_3429_ = v_reuseFailAlloc_3433_;
goto v_reusejp_3428_;
}
v_reusejp_3428_:
{
lean_object* v___x_3431_; 
if (v_isShared_3415_ == 0)
{
lean_ctor_set(v___x_3414_, 1, v___x_2966_);
lean_ctor_set(v___x_3414_, 0, v___x_3429_);
v___x_3431_ = v___x_3414_;
goto v_reusejp_3430_;
}
else
{
lean_object* v_reuseFailAlloc_3432_; 
v_reuseFailAlloc_3432_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3432_, 0, v___x_3429_);
lean_ctor_set(v_reuseFailAlloc_3432_, 1, v___x_2966_);
v___x_3431_ = v_reuseFailAlloc_3432_;
goto v_reusejp_3430_;
}
v_reusejp_3430_:
{
v_a_2948_ = v___x_3431_;
goto v___jp_2947_;
}
}
}
else
{
lean_object* v_a_3434_; lean_object* v___x_3436_; uint8_t v_isShared_3437_; uint8_t v_isSharedCheck_3441_; 
lean_del_object(v___x_3414_);
lean_del_object(v___x_3408_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_3434_ = lean_ctor_get(v___x_3426_, 0);
v_isSharedCheck_3441_ = !lean_is_exclusive(v___x_3426_);
if (v_isSharedCheck_3441_ == 0)
{
v___x_3436_ = v___x_3426_;
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
else
{
lean_inc(v_a_3434_);
lean_dec(v___x_3426_);
v___x_3436_ = lean_box(0);
v_isShared_3437_ = v_isSharedCheck_3441_;
goto v_resetjp_3435_;
}
v_resetjp_3435_:
{
lean_object* v___x_3439_; 
if (v_isShared_3437_ == 0)
{
v___x_3439_ = v___x_3436_;
goto v_reusejp_3438_;
}
else
{
lean_object* v_reuseFailAlloc_3440_; 
v_reuseFailAlloc_3440_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3440_, 0, v_a_3434_);
v___x_3439_ = v_reuseFailAlloc_3440_;
goto v_reusejp_3438_;
}
v_reusejp_3438_:
{
return v___x_3439_;
}
}
}
}
else
{
lean_object* v_a_3442_; lean_object* v___x_3444_; uint8_t v_isShared_3445_; uint8_t v_isSharedCheck_3449_; 
lean_del_object(v___x_3414_);
lean_del_object(v___x_3408_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3442_ = lean_ctor_get(v___x_3424_, 0);
v_isSharedCheck_3449_ = !lean_is_exclusive(v___x_3424_);
if (v_isSharedCheck_3449_ == 0)
{
v___x_3444_ = v___x_3424_;
v_isShared_3445_ = v_isSharedCheck_3449_;
goto v_resetjp_3443_;
}
else
{
lean_inc(v_a_3442_);
lean_dec(v___x_3424_);
v___x_3444_ = lean_box(0);
v_isShared_3445_ = v_isSharedCheck_3449_;
goto v_resetjp_3443_;
}
v_resetjp_3443_:
{
lean_object* v___x_3447_; 
if (v_isShared_3445_ == 0)
{
v___x_3447_ = v___x_3444_;
goto v_reusejp_3446_;
}
else
{
lean_object* v_reuseFailAlloc_3448_; 
v_reuseFailAlloc_3448_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3448_, 0, v_a_3442_);
v___x_3447_ = v_reuseFailAlloc_3448_;
goto v_reusejp_3446_;
}
v_reusejp_3446_:
{
return v___x_3447_;
}
}
}
}
else
{
lean_object* v_a_3450_; lean_object* v___x_3452_; uint8_t v_isShared_3453_; uint8_t v_isSharedCheck_3457_; 
lean_dec(v_a_3420_);
lean_del_object(v___x_3414_);
lean_del_object(v___x_3408_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3450_ = lean_ctor_get(v___x_3421_, 0);
v_isSharedCheck_3457_ = !lean_is_exclusive(v___x_3421_);
if (v_isSharedCheck_3457_ == 0)
{
v___x_3452_ = v___x_3421_;
v_isShared_3453_ = v_isSharedCheck_3457_;
goto v_resetjp_3451_;
}
else
{
lean_inc(v_a_3450_);
lean_dec(v___x_3421_);
v___x_3452_ = lean_box(0);
v_isShared_3453_ = v_isSharedCheck_3457_;
goto v_resetjp_3451_;
}
v_resetjp_3451_:
{
lean_object* v___x_3455_; 
if (v_isShared_3453_ == 0)
{
v___x_3455_ = v___x_3452_;
goto v_reusejp_3454_;
}
else
{
lean_object* v_reuseFailAlloc_3456_; 
v_reuseFailAlloc_3456_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3456_, 0, v_a_3450_);
v___x_3455_ = v_reuseFailAlloc_3456_;
goto v_reusejp_3454_;
}
v_reusejp_3454_:
{
return v___x_3455_;
}
}
}
}
else
{
lean_object* v_a_3458_; lean_object* v___x_3460_; uint8_t v_isShared_3461_; uint8_t v_isSharedCheck_3465_; 
lean_del_object(v___x_3414_);
lean_dec(v_fst_3411_);
lean_del_object(v___x_3408_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
v_a_3458_ = lean_ctor_get(v___x_3419_, 0);
v_isSharedCheck_3465_ = !lean_is_exclusive(v___x_3419_);
if (v_isSharedCheck_3465_ == 0)
{
v___x_3460_ = v___x_3419_;
v_isShared_3461_ = v_isSharedCheck_3465_;
goto v_resetjp_3459_;
}
else
{
lean_inc(v_a_3458_);
lean_dec(v___x_3419_);
v___x_3460_ = lean_box(0);
v_isShared_3461_ = v_isSharedCheck_3465_;
goto v_resetjp_3459_;
}
v_resetjp_3459_:
{
lean_object* v___x_3463_; 
if (v_isShared_3461_ == 0)
{
v___x_3463_ = v___x_3460_;
goto v_reusejp_3462_;
}
else
{
lean_object* v_reuseFailAlloc_3464_; 
v_reuseFailAlloc_3464_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3464_, 0, v_a_3458_);
v___x_3463_ = v_reuseFailAlloc_3464_;
goto v_reusejp_3462_;
}
v_reusejp_3462_:
{
return v___x_3463_;
}
}
}
}
}
else
{
lean_object* v_a_3466_; lean_object* v___x_3468_; uint8_t v_isShared_3469_; uint8_t v_isSharedCheck_3473_; 
lean_del_object(v___x_3414_);
lean_dec(v_fst_3411_);
lean_del_object(v___x_3408_);
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3466_ = lean_ctor_get(v___x_3416_, 0);
v_isSharedCheck_3473_ = !lean_is_exclusive(v___x_3416_);
if (v_isSharedCheck_3473_ == 0)
{
v___x_3468_ = v___x_3416_;
v_isShared_3469_ = v_isSharedCheck_3473_;
goto v_resetjp_3467_;
}
else
{
lean_inc(v_a_3466_);
lean_dec(v___x_3416_);
v___x_3468_ = lean_box(0);
v_isShared_3469_ = v_isSharedCheck_3473_;
goto v_resetjp_3467_;
}
v_resetjp_3467_:
{
lean_object* v___x_3471_; 
if (v_isShared_3469_ == 0)
{
v___x_3471_ = v___x_3468_;
goto v_reusejp_3470_;
}
else
{
lean_object* v_reuseFailAlloc_3472_; 
v_reuseFailAlloc_3472_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3472_, 0, v_a_3466_);
v___x_3471_ = v_reuseFailAlloc_3472_;
goto v_reusejp_3470_;
}
v_reusejp_3470_:
{
return v___x_3471_;
}
}
}
}
}
}
else
{
lean_dec(v_a_3405_);
v___y_3255_ = v___y_3358_;
v___y_3256_ = v___y_3359_;
v___y_3257_ = v___y_3360_;
v___y_3258_ = v___y_3361_;
goto v___jp_3254_;
}
}
else
{
lean_object* v_a_3476_; lean_object* v___x_3478_; uint8_t v_isShared_3479_; uint8_t v_isSharedCheck_3483_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3476_ = lean_ctor_get(v___x_3404_, 0);
v_isSharedCheck_3483_ = !lean_is_exclusive(v___x_3404_);
if (v_isSharedCheck_3483_ == 0)
{
v___x_3478_ = v___x_3404_;
v_isShared_3479_ = v_isSharedCheck_3483_;
goto v_resetjp_3477_;
}
else
{
lean_inc(v_a_3476_);
lean_dec(v___x_3404_);
v___x_3478_ = lean_box(0);
v_isShared_3479_ = v_isSharedCheck_3483_;
goto v_resetjp_3477_;
}
v_resetjp_3477_:
{
lean_object* v___x_3481_; 
if (v_isShared_3479_ == 0)
{
v___x_3481_ = v___x_3478_;
goto v_reusejp_3480_;
}
else
{
lean_object* v_reuseFailAlloc_3482_; 
v_reuseFailAlloc_3482_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3482_, 0, v_a_3476_);
v___x_3481_ = v_reuseFailAlloc_3482_;
goto v_reusejp_3480_;
}
v_reusejp_3480_:
{
return v___x_3481_;
}
}
}
}
}
else
{
lean_object* v_a_3484_; lean_object* v___x_3486_; uint8_t v_isShared_3487_; uint8_t v_isSharedCheck_3491_; 
lean_dec_ref(v___x_2995_);
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_3484_ = lean_ctor_get(v___x_3362_, 0);
v_isSharedCheck_3491_ = !lean_is_exclusive(v___x_3362_);
if (v_isSharedCheck_3491_ == 0)
{
v___x_3486_ = v___x_3362_;
v_isShared_3487_ = v_isSharedCheck_3491_;
goto v_resetjp_3485_;
}
else
{
lean_inc(v_a_3484_);
lean_dec(v___x_3362_);
v___x_3486_ = lean_box(0);
v_isShared_3487_ = v_isSharedCheck_3491_;
goto v_resetjp_3485_;
}
v_resetjp_3485_:
{
lean_object* v___x_3489_; 
if (v_isShared_3487_ == 0)
{
v___x_3489_ = v___x_3486_;
goto v_reusejp_3488_;
}
else
{
lean_object* v_reuseFailAlloc_3490_; 
v_reuseFailAlloc_3490_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3490_, 0, v_a_3484_);
v___x_3489_ = v_reuseFailAlloc_3490_;
goto v_reusejp_3488_;
}
v_reusejp_3488_:
{
return v___x_3489_;
}
}
}
}
}
else
{
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_2956_ = v___x_2967_;
goto v___jp_2955_;
}
v___jp_2968_:
{
uint8_t v_emptyType_2975_; 
v_emptyType_2975_ = lean_ctor_get_uint8(v_config_2930_, sizeof(void*)*1 + 1);
if (v_emptyType_2975_ == 0)
{
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_2956_ = v___x_2967_;
goto v___jp_2955_;
}
else
{
if (v___y_2970_ == 0)
{
if (v___y_2969_ == 0)
{
lean_object* v_searchFuel_2976_; lean_object* v___x_2977_; lean_object* v___x_2978_; 
v_searchFuel_2976_ = lean_ctor_get(v_config_2930_, 0);
v___x_2977_ = l_Lean_LocalDecl_fvarId(v_val_2962_);
lean_dec(v_val_2962_);
lean_inc(v_searchFuel_2976_);
lean_inc(v_mvarId_2931_);
v___x_2978_ = l_Lean_Meta_elimEmptyInductive(v_mvarId_2931_, v___x_2977_, v_searchFuel_2976_, v___y_2971_, v___y_2972_, v___y_2973_, v___y_2974_);
if (lean_ptr_tag(v___x_2978_) == 0)
{
lean_object* v_a_2979_; uint8_t v___x_2980_; 
v_a_2979_ = lean_ctor_get(v___x_2978_, 0);
lean_inc(v_a_2979_);
lean_dec_ref_known(v___x_2978_, 1);
v___x_2980_ = lean_unbox(v_a_2979_);
lean_dec(v_a_2979_);
if (v___x_2980_ == 0)
{
lean_del_object(v___x_2964_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_2956_ = v___x_2967_;
goto v___jp_2955_;
}
else
{
lean_object* v___x_2981_; lean_object* v___x_2983_; 
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v___x_2981_ = lean_box(v___x_2941_);
if (v_isShared_2965_ == 0)
{
lean_ctor_set(v___x_2964_, 0, v___x_2981_);
v___x_2983_ = v___x_2964_;
goto v_reusejp_2982_;
}
else
{
lean_object* v_reuseFailAlloc_2985_; 
v_reuseFailAlloc_2985_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2985_, 0, v___x_2981_);
v___x_2983_ = v_reuseFailAlloc_2985_;
goto v_reusejp_2982_;
}
v_reusejp_2982_:
{
lean_object* v___x_2984_; 
v___x_2984_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2984_, 0, v___x_2983_);
lean_ctor_set(v___x_2984_, 1, v___x_2966_);
v_a_2948_ = v___x_2984_;
goto v___jp_2947_;
}
}
}
else
{
lean_object* v_a_2986_; lean_object* v___x_2988_; uint8_t v_isShared_2989_; uint8_t v_isSharedCheck_2993_; 
lean_del_object(v___x_2964_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
lean_dec(v_mvarId_2931_);
lean_dec_ref(v_config_2930_);
v_a_2986_ = lean_ctor_get(v___x_2978_, 0);
v_isSharedCheck_2993_ = !lean_is_exclusive(v___x_2978_);
if (v_isSharedCheck_2993_ == 0)
{
v___x_2988_ = v___x_2978_;
v_isShared_2989_ = v_isSharedCheck_2993_;
goto v_resetjp_2987_;
}
else
{
lean_inc(v_a_2986_);
lean_dec(v___x_2978_);
v___x_2988_ = lean_box(0);
v_isShared_2989_ = v_isSharedCheck_2993_;
goto v_resetjp_2987_;
}
v_resetjp_2987_:
{
lean_object* v___x_2991_; 
if (v_isShared_2989_ == 0)
{
v___x_2991_ = v___x_2988_;
goto v_reusejp_2990_;
}
else
{
lean_object* v_reuseFailAlloc_2992_; 
v_reuseFailAlloc_2992_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2992_, 0, v_a_2986_);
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
else
{
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_2956_ = v___x_2967_;
goto v___jp_2955_;
}
}
else
{
lean_del_object(v___x_2964_);
lean_dec(v_val_2962_);
lean_del_object(v___x_2945_);
lean_dec(v_snd_2943_);
v_a_2956_ = v___x_2967_;
goto v___jp_2955_;
}
}
}
}
}
else
{
lean_del_object(v___x_2945_);
v_a_2956_ = v_snd_2943_;
goto v___jp_2955_;
}
v___jp_2947_:
{
lean_object* v___x_2949_; lean_object* v___x_2951_; 
v___x_2949_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2949_, 0, v_a_2948_);
if (v_isShared_2946_ == 0)
{
lean_ctor_set(v___x_2945_, 0, v___x_2949_);
v___x_2951_ = v___x_2945_;
goto v_reusejp_2950_;
}
else
{
lean_object* v_reuseFailAlloc_2953_; 
v_reuseFailAlloc_2953_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2953_, 0, v___x_2949_);
lean_ctor_set(v_reuseFailAlloc_2953_, 1, v_snd_2943_);
v___x_2951_ = v_reuseFailAlloc_2953_;
goto v_reusejp_2950_;
}
v_reusejp_2950_:
{
lean_object* v___x_2952_; 
v___x_2952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2952_, 0, v___x_2951_);
return v___x_2952_;
}
}
v___jp_2955_:
{
lean_object* v___x_2957_; size_t v___x_2958_; size_t v___x_2959_; lean_object* v___x_2960_; 
v___x_2957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2957_, 0, v___x_2954_);
lean_ctor_set(v___x_2957_, 1, v_a_2956_);
v___x_2958_ = ((size_t)1ULL);
v___x_2959_ = lean_usize_add(v_i_2934_, v___x_2958_);
v___x_2960_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7(v_config_2930_, v_mvarId_2931_, v_as_2932_, v_sz_2933_, v___x_2959_, v___x_2957_, v___y_2936_, v___y_2937_, v___y_2938_, v___y_2939_);
return v___x_2960_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3___boxed(lean_object* v_config_3558_, lean_object* v_mvarId_3559_, lean_object* v_as_3560_, lean_object* v_sz_3561_, lean_object* v_i_3562_, lean_object* v_b_3563_, lean_object* v___y_3564_, lean_object* v___y_3565_, lean_object* v___y_3566_, lean_object* v___y_3567_, lean_object* v___y_3568_){
_start:
{
size_t v_sz_boxed_3569_; size_t v_i_boxed_3570_; lean_object* v_res_3571_; 
v_sz_boxed_3569_ = lean_unbox_usize(v_sz_3561_);
lean_dec(v_sz_3561_);
v_i_boxed_3570_ = lean_unbox_usize(v_i_3562_);
lean_dec(v_i_3562_);
v_res_3571_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3(v_config_3558_, v_mvarId_3559_, v_as_3560_, v_sz_boxed_3569_, v_i_boxed_3570_, v_b_3563_, v___y_3564_, v___y_3565_, v___y_3566_, v___y_3567_);
lean_dec(v___y_3567_);
lean_dec_ref(v___y_3566_);
lean_dec(v___y_3565_);
lean_dec_ref(v___y_3564_);
lean_dec_ref(v_as_3560_);
return v_res_3571_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7(lean_object* v_config_3575_, lean_object* v_mvarId_3576_, lean_object* v_as_3577_, size_t v_sz_3578_, size_t v_i_3579_, lean_object* v_b_3580_, lean_object* v___y_3581_, lean_object* v___y_3582_, lean_object* v___y_3583_, lean_object* v___y_3584_){
_start:
{
uint8_t v___x_3586_; 
v___x_3586_ = lean_usize_dec_lt(v_i_3579_, v_sz_3578_);
if (v___x_3586_ == 0)
{
lean_object* v___x_3587_; 
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v___x_3587_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3587_, 0, v_b_3580_);
return v___x_3587_;
}
else
{
lean_object* v_snd_3588_; lean_object* v___x_3590_; uint8_t v_isShared_3591_; uint8_t v_isSharedCheck_4233_; 
v_snd_3588_ = lean_ctor_get(v_b_3580_, 1);
v_isSharedCheck_4233_ = !lean_is_exclusive(v_b_3580_);
if (v_isSharedCheck_4233_ == 0)
{
lean_object* v_unused_4234_; 
v_unused_4234_ = lean_ctor_get(v_b_3580_, 0);
lean_dec(v_unused_4234_);
v___x_3590_ = v_b_3580_;
v_isShared_3591_ = v_isSharedCheck_4233_;
goto v_resetjp_3589_;
}
else
{
lean_inc(v_snd_3588_);
lean_dec(v_b_3580_);
v___x_3590_ = lean_box(0);
v_isShared_3591_ = v_isSharedCheck_4233_;
goto v_resetjp_3589_;
}
v_resetjp_3589_:
{
lean_object* v_a_3593_; lean_object* v___x_3599_; lean_object* v_a_3601_; lean_object* v_a_3606_; 
v___x_3599_ = lean_box(0);
v_a_3606_ = lean_array_uget(v_as_3577_, v_i_3579_);
if (!lean_is_scalar(v_a_3606_))
{
lean_object* v_val_3607_; lean_object* v___x_3609_; uint8_t v_isShared_3610_; uint8_t v_isSharedCheck_4232_; 
v_val_3607_ = lean_ctor_get(v_a_3606_, 0);
v_isSharedCheck_4232_ = !lean_is_exclusive(v_a_3606_);
if (v_isSharedCheck_4232_ == 0)
{
v___x_3609_ = v_a_3606_;
v_isShared_3610_ = v_isSharedCheck_4232_;
goto v_resetjp_3608_;
}
else
{
lean_inc(v_val_3607_);
lean_dec(v_a_3606_);
v___x_3609_ = lean_box(0);
v_isShared_3610_ = v_isSharedCheck_4232_;
goto v_resetjp_3608_;
}
v_resetjp_3608_:
{
lean_object* v___x_3611_; lean_object* v___x_3612_; uint8_t v___y_3614_; uint8_t v___y_3615_; lean_object* v___y_3616_; lean_object* v___y_3617_; lean_object* v___y_3618_; lean_object* v___y_3619_; uint8_t v___x_3640_; 
v___x_3611_ = lean_box(0);
v___x_3612_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0));
v___x_3640_ = l_Lean_LocalDecl_isImplementationDetail(v_val_3607_);
if (v___x_3640_ == 0)
{
lean_object* v___x_3641_; uint8_t v___y_3643_; uint8_t v___y_3644_; lean_object* v___y_3645_; lean_object* v___y_3646_; lean_object* v___y_3647_; lean_object* v___y_3648_; lean_object* v___y_3667_; uint8_t v___y_3668_; lean_object* v___y_3669_; lean_object* v___y_3670_; uint8_t v___y_3671_; lean_object* v___y_3672_; lean_object* v_a_3673_; lean_object* v___y_3679_; uint8_t v___y_3680_; lean_object* v___y_3681_; lean_object* v___y_3682_; lean_object* v___y_3683_; uint8_t v___y_3684_; lean_object* v___y_3685_; lean_object* v___y_3686_; lean_object* v___y_3687_; lean_object* v___y_3717_; uint8_t v___y_3718_; lean_object* v___y_3719_; lean_object* v___y_3720_; lean_object* v___y_3721_; uint8_t v___y_3722_; lean_object* v___y_3723_; lean_object* v___y_3724_; uint8_t v___y_3738_; uint8_t v_isHEq_3739_; lean_object* v___y_3740_; lean_object* v___y_3741_; lean_object* v___y_3742_; lean_object* v___y_3743_; uint8_t v_isEq_3781_; lean_object* v___y_3782_; lean_object* v___y_3783_; lean_object* v___y_3784_; lean_object* v___y_3785_; lean_object* v___y_3916_; lean_object* v___y_3917_; lean_object* v___y_3918_; lean_object* v___y_3919_; lean_object* v___y_4026_; lean_object* v___y_4027_; lean_object* v___y_4028_; lean_object* v___y_4029_; lean_object* v___x_4162_; 
v___x_3641_ = l_Lean_LocalDecl_type(v_val_3607_);
lean_inc_ref(v___x_3641_);
v___x_4162_ = l_Lean_Meta_matchNot_x3f(v___x_3641_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_);
if (lean_ptr_tag(v___x_4162_) == 0)
{
lean_object* v_a_4163_; 
v_a_4163_ = lean_ctor_get(v___x_4162_, 0);
lean_inc(v_a_4163_);
lean_dec_ref_known(v___x_4162_, 1);
if (lean_obj_tag(v_a_4163_) == 1)
{
lean_object* v_val_4164_; lean_object* v___x_4166_; uint8_t v_isShared_4167_; uint8_t v_isSharedCheck_4223_; 
v_val_4164_ = lean_ctor_get(v_a_4163_, 0);
v_isSharedCheck_4223_ = !lean_is_exclusive(v_a_4163_);
if (v_isSharedCheck_4223_ == 0)
{
v___x_4166_ = v_a_4163_;
v_isShared_4167_ = v_isSharedCheck_4223_;
goto v_resetjp_4165_;
}
else
{
lean_inc(v_val_4164_);
lean_dec(v_a_4163_);
v___x_4166_ = lean_box(0);
v_isShared_4167_ = v_isSharedCheck_4223_;
goto v_resetjp_4165_;
}
v_resetjp_4165_:
{
lean_object* v___x_4168_; 
v___x_4168_ = l_Lean_Meta_findLocalDeclWithType_x3f(v_val_4164_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_);
if (lean_ptr_tag(v___x_4168_) == 0)
{
lean_object* v_a_4169_; 
v_a_4169_ = lean_ctor_get(v___x_4168_, 0);
lean_inc(v_a_4169_);
lean_dec_ref_known(v___x_4168_, 1);
if (lean_obj_tag(v_a_4169_) == 1)
{
lean_object* v_val_4170_; lean_object* v___x_4172_; uint8_t v_isShared_4173_; uint8_t v_isSharedCheck_4214_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec_ref(v_config_3575_);
v_val_4170_ = lean_ctor_get(v_a_4169_, 0);
v_isSharedCheck_4214_ = !lean_is_exclusive(v_a_4169_);
if (v_isSharedCheck_4214_ == 0)
{
v___x_4172_ = v_a_4169_;
v_isShared_4173_ = v_isSharedCheck_4214_;
goto v_resetjp_4171_;
}
else
{
lean_inc(v_val_4170_);
lean_dec(v_a_4169_);
v___x_4172_ = lean_box(0);
v_isShared_4173_ = v_isSharedCheck_4214_;
goto v_resetjp_4171_;
}
v_resetjp_4171_:
{
lean_object* v___x_4174_; 
lean_inc(v_mvarId_3576_);
v___x_4174_ = l_Lean_MVarId_getType(v_mvarId_3576_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_);
if (lean_ptr_tag(v___x_4174_) == 0)
{
lean_object* v_a_4175_; lean_object* v___x_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; lean_object* v___x_4179_; 
v_a_4175_ = lean_ctor_get(v___x_4174_, 0);
lean_inc(v_a_4175_);
lean_dec_ref_known(v___x_4174_, 1);
v___x_4176_ = l_Lean_LocalDecl_toExpr(v_val_3607_);
v___x_4177_ = l_Lean_mkFVar(v_val_4170_);
v___x_4178_ = l_Lean_Expr_app___override(v___x_4176_, v___x_4177_);
v___x_4179_ = l_Lean_Meta_mkFalseElim(v_a_4175_, v___x_4178_, v___y_3581_, v___y_3582_, v___y_3583_, v___y_3584_);
if (lean_ptr_tag(v___x_4179_) == 0)
{
lean_object* v_a_4180_; lean_object* v___x_4181_; 
v_a_4180_ = lean_ctor_get(v___x_4179_, 0);
lean_inc(v_a_4180_);
lean_dec_ref_known(v___x_4179_, 1);
v___x_4181_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3576_, v_a_4180_, v___y_3582_);
if (lean_ptr_tag(v___x_4181_) == 0)
{
lean_object* v___x_4182_; lean_object* v___x_4184_; 
lean_dec_ref_known(v___x_4181_, 1);
v___x_4182_ = lean_box(v___x_3586_);
if (v_isShared_4173_ == 0)
{
lean_ctor_set(v___x_4172_, 0, v___x_4182_);
v___x_4184_ = v___x_4172_;
goto v_reusejp_4183_;
}
else
{
lean_object* v_reuseFailAlloc_4189_; 
v_reuseFailAlloc_4189_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4189_, 0, v___x_4182_);
v___x_4184_ = v_reuseFailAlloc_4189_;
goto v_reusejp_4183_;
}
v_reusejp_4183_:
{
lean_object* v___x_4185_; lean_object* v___x_4187_; 
v___x_4185_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4185_, 0, v___x_4184_);
lean_ctor_set(v___x_4185_, 1, v___x_3611_);
if (v_isShared_4167_ == 0)
{
lean_ctor_set_tag(v___x_4166_, 0);
lean_ctor_set(v___x_4166_, 0, v___x_4185_);
v___x_4187_ = v___x_4166_;
goto v_reusejp_4186_;
}
else
{
lean_object* v_reuseFailAlloc_4188_; 
v_reuseFailAlloc_4188_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4188_, 0, v___x_4185_);
v___x_4187_ = v_reuseFailAlloc_4188_;
goto v_reusejp_4186_;
}
v_reusejp_4186_:
{
v_a_3593_ = v___x_4187_;
goto v___jp_3592_;
}
}
}
else
{
lean_object* v_a_4190_; lean_object* v___x_4192_; uint8_t v_isShared_4193_; uint8_t v_isSharedCheck_4197_; 
lean_del_object(v___x_4172_);
lean_del_object(v___x_4166_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_4190_ = lean_ctor_get(v___x_4181_, 0);
v_isSharedCheck_4197_ = !lean_is_exclusive(v___x_4181_);
if (v_isSharedCheck_4197_ == 0)
{
v___x_4192_ = v___x_4181_;
v_isShared_4193_ = v_isSharedCheck_4197_;
goto v_resetjp_4191_;
}
else
{
lean_inc(v_a_4190_);
lean_dec(v___x_4181_);
v___x_4192_ = lean_box(0);
v_isShared_4193_ = v_isSharedCheck_4197_;
goto v_resetjp_4191_;
}
v_resetjp_4191_:
{
lean_object* v___x_4195_; 
if (v_isShared_4193_ == 0)
{
v___x_4195_ = v___x_4192_;
goto v_reusejp_4194_;
}
else
{
lean_object* v_reuseFailAlloc_4196_; 
v_reuseFailAlloc_4196_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4196_, 0, v_a_4190_);
v___x_4195_ = v_reuseFailAlloc_4196_;
goto v_reusejp_4194_;
}
v_reusejp_4194_:
{
return v___x_4195_;
}
}
}
}
else
{
lean_object* v_a_4198_; lean_object* v___x_4200_; uint8_t v_isShared_4201_; uint8_t v_isSharedCheck_4205_; 
lean_del_object(v___x_4172_);
lean_del_object(v___x_4166_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_4198_ = lean_ctor_get(v___x_4179_, 0);
v_isSharedCheck_4205_ = !lean_is_exclusive(v___x_4179_);
if (v_isSharedCheck_4205_ == 0)
{
v___x_4200_ = v___x_4179_;
v_isShared_4201_ = v_isSharedCheck_4205_;
goto v_resetjp_4199_;
}
else
{
lean_inc(v_a_4198_);
lean_dec(v___x_4179_);
v___x_4200_ = lean_box(0);
v_isShared_4201_ = v_isSharedCheck_4205_;
goto v_resetjp_4199_;
}
v_resetjp_4199_:
{
lean_object* v___x_4203_; 
if (v_isShared_4201_ == 0)
{
v___x_4203_ = v___x_4200_;
goto v_reusejp_4202_;
}
else
{
lean_object* v_reuseFailAlloc_4204_; 
v_reuseFailAlloc_4204_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4204_, 0, v_a_4198_);
v___x_4203_ = v_reuseFailAlloc_4204_;
goto v_reusejp_4202_;
}
v_reusejp_4202_:
{
return v___x_4203_;
}
}
}
}
else
{
lean_object* v_a_4206_; lean_object* v___x_4208_; uint8_t v_isShared_4209_; uint8_t v_isSharedCheck_4213_; 
lean_del_object(v___x_4172_);
lean_dec(v_val_4170_);
lean_del_object(v___x_4166_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_4206_ = lean_ctor_get(v___x_4174_, 0);
v_isSharedCheck_4213_ = !lean_is_exclusive(v___x_4174_);
if (v_isSharedCheck_4213_ == 0)
{
v___x_4208_ = v___x_4174_;
v_isShared_4209_ = v_isSharedCheck_4213_;
goto v_resetjp_4207_;
}
else
{
lean_inc(v_a_4206_);
lean_dec(v___x_4174_);
v___x_4208_ = lean_box(0);
v_isShared_4209_ = v_isSharedCheck_4213_;
goto v_resetjp_4207_;
}
v_resetjp_4207_:
{
lean_object* v___x_4211_; 
if (v_isShared_4209_ == 0)
{
v___x_4211_ = v___x_4208_;
goto v_reusejp_4210_;
}
else
{
lean_object* v_reuseFailAlloc_4212_; 
v_reuseFailAlloc_4212_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4212_, 0, v_a_4206_);
v___x_4211_ = v_reuseFailAlloc_4212_;
goto v_reusejp_4210_;
}
v_reusejp_4210_:
{
return v___x_4211_;
}
}
}
}
}
else
{
lean_dec(v_a_4169_);
lean_del_object(v___x_4166_);
v___y_4026_ = v___y_3581_;
v___y_4027_ = v___y_3582_;
v___y_4028_ = v___y_3583_;
v___y_4029_ = v___y_3584_;
goto v___jp_4025_;
}
}
else
{
lean_object* v_a_4215_; lean_object* v___x_4217_; uint8_t v_isShared_4218_; uint8_t v_isSharedCheck_4222_; 
lean_del_object(v___x_4166_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_4215_ = lean_ctor_get(v___x_4168_, 0);
v_isSharedCheck_4222_ = !lean_is_exclusive(v___x_4168_);
if (v_isSharedCheck_4222_ == 0)
{
v___x_4217_ = v___x_4168_;
v_isShared_4218_ = v_isSharedCheck_4222_;
goto v_resetjp_4216_;
}
else
{
lean_inc(v_a_4215_);
lean_dec(v___x_4168_);
v___x_4217_ = lean_box(0);
v_isShared_4218_ = v_isSharedCheck_4222_;
goto v_resetjp_4216_;
}
v_resetjp_4216_:
{
lean_object* v___x_4220_; 
if (v_isShared_4218_ == 0)
{
v___x_4220_ = v___x_4217_;
goto v_reusejp_4219_;
}
else
{
lean_object* v_reuseFailAlloc_4221_; 
v_reuseFailAlloc_4221_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4221_, 0, v_a_4215_);
v___x_4220_ = v_reuseFailAlloc_4221_;
goto v_reusejp_4219_;
}
v_reusejp_4219_:
{
return v___x_4220_;
}
}
}
}
}
else
{
lean_dec(v_a_4163_);
v___y_4026_ = v___y_3581_;
v___y_4027_ = v___y_3582_;
v___y_4028_ = v___y_3583_;
v___y_4029_ = v___y_3584_;
goto v___jp_4025_;
}
}
else
{
lean_object* v_a_4224_; lean_object* v___x_4226_; uint8_t v_isShared_4227_; uint8_t v_isSharedCheck_4231_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_4224_ = lean_ctor_get(v___x_4162_, 0);
v_isSharedCheck_4231_ = !lean_is_exclusive(v___x_4162_);
if (v_isSharedCheck_4231_ == 0)
{
v___x_4226_ = v___x_4162_;
v_isShared_4227_ = v_isSharedCheck_4231_;
goto v_resetjp_4225_;
}
else
{
lean_inc(v_a_4224_);
lean_dec(v___x_4162_);
v___x_4226_ = lean_box(0);
v_isShared_4227_ = v_isSharedCheck_4231_;
goto v_resetjp_4225_;
}
v_resetjp_4225_:
{
lean_object* v___x_4229_; 
if (v_isShared_4227_ == 0)
{
v___x_4229_ = v___x_4226_;
goto v_reusejp_4228_;
}
else
{
lean_object* v_reuseFailAlloc_4230_; 
v_reuseFailAlloc_4230_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4230_, 0, v_a_4224_);
v___x_4229_ = v_reuseFailAlloc_4230_;
goto v_reusejp_4228_;
}
v_reusejp_4228_:
{
return v___x_4229_;
}
}
}
v___jp_3642_:
{
uint8_t v_genDiseq_3649_; 
v_genDiseq_3649_ = lean_ctor_get_uint8(v_config_3575_, sizeof(void*)*1 + 2);
if (v_genDiseq_3649_ == 0)
{
lean_dec_ref(v___x_3641_);
v___y_3614_ = v___y_3643_;
v___y_3615_ = v___y_3644_;
v___y_3616_ = v___y_3645_;
v___y_3617_ = v___y_3646_;
v___y_3618_ = v___y_3647_;
v___y_3619_ = v___y_3648_;
goto v___jp_3613_;
}
else
{
uint8_t v___x_3650_; 
v___x_3650_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___x_3641_);
lean_dec_ref(v___x_3641_);
if (v___x_3650_ == 0)
{
v___y_3614_ = v___y_3643_;
v___y_3615_ = v___y_3644_;
v___y_3616_ = v___y_3645_;
v___y_3617_ = v___y_3646_;
v___y_3618_ = v___y_3647_;
v___y_3619_ = v___y_3648_;
goto v___jp_3613_;
}
else
{
lean_object* v___x_3651_; 
lean_inc(v_val_3607_);
lean_inc(v_mvarId_3576_);
v___x_3651_ = l_Lean_Meta_processGenDiseq(v_mvarId_3576_, v_val_3607_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_);
if (lean_ptr_tag(v___x_3651_) == 0)
{
lean_object* v_a_3652_; uint8_t v___x_3653_; 
v_a_3652_ = lean_ctor_get(v___x_3651_, 0);
lean_inc(v_a_3652_);
lean_dec_ref_known(v___x_3651_, 1);
v___x_3653_ = lean_unbox(v_a_3652_);
lean_dec(v_a_3652_);
if (v___x_3653_ == 0)
{
v___y_3614_ = v___y_3643_;
v___y_3615_ = v___y_3644_;
v___y_3616_ = v___y_3645_;
v___y_3617_ = v___y_3646_;
v___y_3618_ = v___y_3647_;
v___y_3619_ = v___y_3648_;
goto v___jp_3613_;
}
else
{
lean_object* v___x_3654_; lean_object* v___x_3655_; lean_object* v___x_3656_; lean_object* v___x_3657_; 
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v___x_3654_ = lean_box(v___x_3586_);
v___x_3655_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3655_, 0, v___x_3654_);
v___x_3656_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3656_, 0, v___x_3655_);
lean_ctor_set(v___x_3656_, 1, v___x_3611_);
v___x_3657_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3657_, 0, v___x_3656_);
v_a_3593_ = v___x_3657_;
goto v___jp_3592_;
}
}
else
{
lean_object* v_a_3658_; lean_object* v___x_3660_; uint8_t v_isShared_3661_; uint8_t v_isSharedCheck_3665_; 
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3658_ = lean_ctor_get(v___x_3651_, 0);
v_isSharedCheck_3665_ = !lean_is_exclusive(v___x_3651_);
if (v_isSharedCheck_3665_ == 0)
{
v___x_3660_ = v___x_3651_;
v_isShared_3661_ = v_isSharedCheck_3665_;
goto v_resetjp_3659_;
}
else
{
lean_inc(v_a_3658_);
lean_dec(v___x_3651_);
v___x_3660_ = lean_box(0);
v_isShared_3661_ = v_isSharedCheck_3665_;
goto v_resetjp_3659_;
}
v_resetjp_3659_:
{
lean_object* v___x_3663_; 
if (v_isShared_3661_ == 0)
{
v___x_3663_ = v___x_3660_;
goto v_reusejp_3662_;
}
else
{
lean_object* v_reuseFailAlloc_3664_; 
v_reuseFailAlloc_3664_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3664_, 0, v_a_3658_);
v___x_3663_ = v_reuseFailAlloc_3664_;
goto v_reusejp_3662_;
}
v_reusejp_3662_:
{
return v___x_3663_;
}
}
}
}
}
}
v___jp_3666_:
{
uint8_t v___x_3674_; 
v___x_3674_ = l_Lean_Exception_isInterrupt(v_a_3673_);
if (v___x_3674_ == 0)
{
uint8_t v___x_3675_; 
lean_inc_ref(v_a_3673_);
v___x_3675_ = l_Lean_Exception_isRuntime(v_a_3673_);
if (v___x_3675_ == 0)
{
lean_dec_ref(v_a_3673_);
v___y_3643_ = v___y_3668_;
v___y_3644_ = v___y_3671_;
v___y_3645_ = v___y_3667_;
v___y_3646_ = v___y_3670_;
v___y_3647_ = v___y_3672_;
v___y_3648_ = v___y_3669_;
goto v___jp_3642_;
}
else
{
lean_object* v___x_3676_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v___x_3676_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3676_, 0, v_a_3673_);
return v___x_3676_;
}
}
else
{
lean_object* v___x_3677_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v___x_3677_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3677_, 0, v_a_3673_);
return v___x_3677_;
}
}
v___jp_3678_:
{
lean_object* v___x_3688_; lean_object* v___x_3689_; lean_object* v___x_3690_; 
v___x_3688_ = lean_array_push(v___y_3687_, v___y_3686_);
lean_inc_ref(v___y_3681_);
v___x_3689_ = l_Lean_mkAppN(v___y_3681_, v___x_3688_);
lean_dec_ref(v___x_3688_);
lean_inc(v_mvarId_3576_);
v___x_3690_ = l_Lean_MVarId_getType(v_mvarId_3576_, v___y_3679_, v___y_3683_, v___y_3685_, v___y_3682_);
if (lean_ptr_tag(v___x_3690_) == 0)
{
lean_object* v_a_3691_; lean_object* v___x_3692_; lean_object* v___x_3693_; 
v_a_3691_ = lean_ctor_get(v___x_3690_, 0);
lean_inc(v_a_3691_);
lean_dec_ref_known(v___x_3690_, 1);
lean_inc(v_val_3607_);
v___x_3692_ = l_Lean_LocalDecl_toExpr(v_val_3607_);
v___x_3693_ = l_Lean_Meta_mkAbsurd(v_a_3691_, v___x_3692_, v___x_3689_, v___y_3679_, v___y_3683_, v___y_3685_, v___y_3682_);
if (lean_ptr_tag(v___x_3693_) == 0)
{
lean_object* v_a_3694_; lean_object* v___x_3696_; uint8_t v_isShared_3697_; uint8_t v_isSharedCheck_3713_; 
v_a_3694_ = lean_ctor_get(v___x_3693_, 0);
v_isSharedCheck_3713_ = !lean_is_exclusive(v___x_3693_);
if (v_isSharedCheck_3713_ == 0)
{
v___x_3696_ = v___x_3693_;
v_isShared_3697_ = v_isSharedCheck_3713_;
goto v_resetjp_3695_;
}
else
{
lean_inc(v_a_3694_);
lean_dec(v___x_3693_);
v___x_3696_ = lean_box(0);
v_isShared_3697_ = v_isSharedCheck_3713_;
goto v_resetjp_3695_;
}
v_resetjp_3695_:
{
lean_object* v___x_3698_; 
lean_inc(v_mvarId_3576_);
v___x_3698_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3576_, v_a_3694_, v___y_3683_);
if (lean_ptr_tag(v___x_3698_) == 0)
{
lean_object* v___x_3700_; uint8_t v_isShared_3701_; uint8_t v_isSharedCheck_3710_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_isSharedCheck_3710_ = !lean_is_exclusive(v___x_3698_);
if (v_isSharedCheck_3710_ == 0)
{
lean_object* v_unused_3711_; 
v_unused_3711_ = lean_ctor_get(v___x_3698_, 0);
lean_dec(v_unused_3711_);
v___x_3700_ = v___x_3698_;
v_isShared_3701_ = v_isSharedCheck_3710_;
goto v_resetjp_3699_;
}
else
{
lean_dec(v___x_3698_);
v___x_3700_ = lean_box(0);
v_isShared_3701_ = v_isSharedCheck_3710_;
goto v_resetjp_3699_;
}
v_resetjp_3699_:
{
lean_object* v___x_3702_; lean_object* v___x_3704_; 
v___x_3702_ = lean_box(v___x_3586_);
if (v_isShared_3701_ == 0)
{
lean_ctor_set_tag(v___x_3700_, 1);
lean_ctor_set(v___x_3700_, 0, v___x_3702_);
v___x_3704_ = v___x_3700_;
goto v_reusejp_3703_;
}
else
{
lean_object* v_reuseFailAlloc_3709_; 
v_reuseFailAlloc_3709_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3709_, 0, v___x_3702_);
v___x_3704_ = v_reuseFailAlloc_3709_;
goto v_reusejp_3703_;
}
v_reusejp_3703_:
{
lean_object* v___x_3705_; lean_object* v___x_3707_; 
v___x_3705_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3705_, 0, v___x_3704_);
lean_ctor_set(v___x_3705_, 1, v___x_3611_);
if (v_isShared_3697_ == 0)
{
lean_ctor_set(v___x_3696_, 0, v___x_3705_);
v___x_3707_ = v___x_3696_;
goto v_reusejp_3706_;
}
else
{
lean_object* v_reuseFailAlloc_3708_; 
v_reuseFailAlloc_3708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3708_, 0, v___x_3705_);
v___x_3707_ = v_reuseFailAlloc_3708_;
goto v_reusejp_3706_;
}
v_reusejp_3706_:
{
v_a_3593_ = v___x_3707_;
goto v___jp_3592_;
}
}
}
}
else
{
lean_object* v_a_3712_; 
lean_del_object(v___x_3696_);
v_a_3712_ = lean_ctor_get(v___x_3698_, 0);
lean_inc(v_a_3712_);
lean_dec_ref_known(v___x_3698_, 1);
v___y_3667_ = v___y_3679_;
v___y_3668_ = v___y_3680_;
v___y_3669_ = v___y_3682_;
v___y_3670_ = v___y_3683_;
v___y_3671_ = v___y_3684_;
v___y_3672_ = v___y_3685_;
v_a_3673_ = v_a_3712_;
goto v___jp_3666_;
}
}
}
else
{
lean_object* v_a_3714_; 
v_a_3714_ = lean_ctor_get(v___x_3693_, 0);
lean_inc(v_a_3714_);
lean_dec_ref_known(v___x_3693_, 1);
v___y_3667_ = v___y_3679_;
v___y_3668_ = v___y_3680_;
v___y_3669_ = v___y_3682_;
v___y_3670_ = v___y_3683_;
v___y_3671_ = v___y_3684_;
v___y_3672_ = v___y_3685_;
v_a_3673_ = v_a_3714_;
goto v___jp_3666_;
}
}
else
{
lean_object* v_a_3715_; 
lean_dec_ref(v___x_3689_);
v_a_3715_ = lean_ctor_get(v___x_3690_, 0);
lean_inc(v_a_3715_);
lean_dec_ref_known(v___x_3690_, 1);
v___y_3667_ = v___y_3679_;
v___y_3668_ = v___y_3680_;
v___y_3669_ = v___y_3682_;
v___y_3670_ = v___y_3683_;
v___y_3671_ = v___y_3684_;
v___y_3672_ = v___y_3685_;
v_a_3673_ = v_a_3715_;
goto v___jp_3666_;
}
}
v___jp_3716_:
{
if (lean_ptr_tag(v___y_3724_) == 0)
{
lean_object* v_a_3725_; lean_object* v___x_3726_; uint8_t v___x_3727_; 
v_a_3725_ = lean_ctor_get(v___y_3724_, 0);
lean_inc(v_a_3725_);
lean_dec_ref_known(v___y_3724_, 1);
v___x_3726_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3));
v___x_3727_ = l_Lean_Expr_isConstOf(v_a_3725_, v___x_3726_);
lean_dec(v_a_3725_);
if (v___x_3727_ == 0)
{
lean_dec_ref(v___y_3720_);
v___y_3643_ = v___y_3718_;
v___y_3644_ = v___y_3722_;
v___y_3645_ = v___y_3717_;
v___y_3646_ = v___y_3721_;
v___y_3647_ = v___y_3723_;
v___y_3648_ = v___y_3719_;
goto v___jp_3642_;
}
else
{
lean_object* v___x_3728_; 
lean_inc_ref(v___y_3720_);
v___x_3728_ = l_Lean_Meta_mkEqRefl(v___y_3720_, v___y_3717_, v___y_3721_, v___y_3723_, v___y_3719_);
if (lean_ptr_tag(v___x_3728_) == 0)
{
lean_object* v_a_3729_; lean_object* v___x_3730_; uint8_t v___x_3731_; 
v_a_3729_ = lean_ctor_get(v___x_3728_, 0);
lean_inc(v_a_3729_);
lean_dec_ref_known(v___x_3728_, 1);
v___x_3730_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6);
v___x_3731_ = l_Lean_Expr_isApp(v___y_3720_);
if (v___x_3731_ == 0)
{
lean_object* v___x_3732_; 
lean_dec_ref(v___y_3720_);
v___x_3732_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7));
v___y_3679_ = v___y_3717_;
v___y_3680_ = v___y_3718_;
v___y_3681_ = v___x_3730_;
v___y_3682_ = v___y_3719_;
v___y_3683_ = v___y_3721_;
v___y_3684_ = v___y_3722_;
v___y_3685_ = v___y_3723_;
v___y_3686_ = v_a_3729_;
v___y_3687_ = v___x_3732_;
goto v___jp_3678_;
}
else
{
lean_object* v___x_3733_; lean_object* v___x_3734_; 
v___x_3733_ = l_Lean_Expr_getAppNumArgs(v___y_3720_);
v___x_3734_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_3733_, v___y_3720_);
lean_dec_ref(v___y_3720_);
lean_dec(v___x_3733_);
v___y_3679_ = v___y_3717_;
v___y_3680_ = v___y_3718_;
v___y_3681_ = v___x_3730_;
v___y_3682_ = v___y_3719_;
v___y_3683_ = v___y_3721_;
v___y_3684_ = v___y_3722_;
v___y_3685_ = v___y_3723_;
v___y_3686_ = v_a_3729_;
v___y_3687_ = v___x_3734_;
goto v___jp_3678_;
}
}
else
{
lean_object* v_a_3735_; 
lean_dec_ref(v___y_3720_);
v_a_3735_ = lean_ctor_get(v___x_3728_, 0);
lean_inc(v_a_3735_);
lean_dec_ref_known(v___x_3728_, 1);
v___y_3667_ = v___y_3717_;
v___y_3668_ = v___y_3718_;
v___y_3669_ = v___y_3719_;
v___y_3670_ = v___y_3721_;
v___y_3671_ = v___y_3722_;
v___y_3672_ = v___y_3723_;
v_a_3673_ = v_a_3735_;
goto v___jp_3666_;
}
}
}
else
{
lean_object* v_a_3736_; 
lean_dec_ref(v___y_3720_);
v_a_3736_ = lean_ctor_get(v___y_3724_, 0);
lean_inc(v_a_3736_);
lean_dec_ref_known(v___y_3724_, 1);
v___y_3667_ = v___y_3717_;
v___y_3668_ = v___y_3718_;
v___y_3669_ = v___y_3719_;
v___y_3670_ = v___y_3721_;
v___y_3671_ = v___y_3722_;
v___y_3672_ = v___y_3723_;
v_a_3673_ = v_a_3736_;
goto v___jp_3666_;
}
}
v___jp_3737_:
{
uint8_t v_useDecide_3744_; 
v_useDecide_3744_ = lean_ctor_get_uint8(v_config_3575_, sizeof(void*)*1);
if (v_useDecide_3744_ == 0)
{
v___y_3643_ = v___y_3738_;
v___y_3644_ = v_isHEq_3739_;
v___y_3645_ = v___y_3740_;
v___y_3646_ = v___y_3741_;
v___y_3647_ = v___y_3742_;
v___y_3648_ = v___y_3743_;
goto v___jp_3642_;
}
else
{
uint8_t v___x_3745_; 
v___x_3745_ = l_Lean_Expr_hasFVar(v___x_3641_);
if (v___x_3745_ == 0)
{
lean_object* v___x_3746_; 
lean_inc_ref(v___x_3641_);
v___x_3746_ = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_3641_, v___y_3741_);
if (lean_ptr_tag(v___x_3746_) == 0)
{
lean_object* v_a_3747_; uint8_t v___x_3748_; 
v_a_3747_ = lean_ctor_get(v___x_3746_, 0);
lean_inc(v_a_3747_);
lean_dec_ref_known(v___x_3746_, 1);
v___x_3748_ = l_Lean_Expr_hasMVar(v_a_3747_);
if (v___x_3748_ == 0)
{
uint8_t v___x_3749_; 
v___x_3749_ = l_Lean_Expr_hasFVar(v_a_3747_);
lean_dec(v_a_3747_);
if (v___x_3749_ == 0)
{
lean_object* v___x_3750_; 
lean_inc_ref(v___x_3641_);
v___x_3750_ = l_Lean_Meta_mkDecide(v___x_3641_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_);
if (lean_ptr_tag(v___x_3750_) == 0)
{
lean_object* v_a_3751_; lean_object* v___x_3752_; uint8_t v_transparency_3753_; uint8_t v___x_3754_; uint8_t v___x_3755_; 
v_a_3751_ = lean_ctor_get(v___x_3750_, 0);
lean_inc(v_a_3751_);
lean_dec_ref_known(v___x_3750_, 1);
v___x_3752_ = l_Lean_Meta_Context_config(v___y_3740_);
v_transparency_3753_ = lean_ctor_get_uint8(v___x_3752_, 9);
lean_dec_ref(v___x_3752_);
v___x_3754_ = 1;
v___x_3755_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_3753_, v___x_3754_);
if (v___x_3755_ == 0)
{
lean_object* v_keyedConfig_3756_; uint8_t v_trackZetaDelta_3757_; lean_object* v_zetaDeltaSet_3758_; lean_object* v_lctx_3759_; lean_object* v_localInstances_3760_; lean_object* v_defEqCtx_x3f_3761_; lean_object* v_synthPendingDepth_3762_; lean_object* v_customCanUnfoldPredicate_x3f_3763_; uint8_t v_univApprox_3764_; uint8_t v_inTypeClassResolution_3765_; uint8_t v_cacheInferType_3766_; lean_object* v___x_3767_; lean_object* v___x_3768_; lean_object* v___x_3769_; 
v_keyedConfig_3756_ = lean_ctor_get(v___y_3740_, 0);
v_trackZetaDelta_3757_ = lean_ctor_get_uint8(v___y_3740_, sizeof(void*)*7);
v_zetaDeltaSet_3758_ = lean_ctor_get(v___y_3740_, 1);
v_lctx_3759_ = lean_ctor_get(v___y_3740_, 2);
v_localInstances_3760_ = lean_ctor_get(v___y_3740_, 3);
v_defEqCtx_x3f_3761_ = lean_ctor_get(v___y_3740_, 4);
v_synthPendingDepth_3762_ = lean_ctor_get(v___y_3740_, 5);
v_customCanUnfoldPredicate_x3f_3763_ = lean_ctor_get(v___y_3740_, 6);
v_univApprox_3764_ = lean_ctor_get_uint8(v___y_3740_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_3765_ = lean_ctor_get_uint8(v___y_3740_, sizeof(void*)*7 + 2);
v_cacheInferType_3766_ = lean_ctor_get_uint8(v___y_3740_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_3756_);
v___x_3767_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_3754_, v_keyedConfig_3756_);
lean_inc(v_customCanUnfoldPredicate_x3f_3763_);
lean_inc(v_synthPendingDepth_3762_);
lean_inc(v_defEqCtx_x3f_3761_);
lean_inc_ref(v_localInstances_3760_);
lean_inc_ref(v_lctx_3759_);
lean_inc(v_zetaDeltaSet_3758_);
v___x_3768_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_3768_, 0, v___x_3767_);
lean_ctor_set(v___x_3768_, 1, v_zetaDeltaSet_3758_);
lean_ctor_set(v___x_3768_, 2, v_lctx_3759_);
lean_ctor_set(v___x_3768_, 3, v_localInstances_3760_);
lean_ctor_set(v___x_3768_, 4, v_defEqCtx_x3f_3761_);
lean_ctor_set(v___x_3768_, 5, v_synthPendingDepth_3762_);
lean_ctor_set(v___x_3768_, 6, v_customCanUnfoldPredicate_x3f_3763_);
lean_ctor_set_uint8(v___x_3768_, sizeof(void*)*7, v_trackZetaDelta_3757_);
lean_ctor_set_uint8(v___x_3768_, sizeof(void*)*7 + 1, v_univApprox_3764_);
lean_ctor_set_uint8(v___x_3768_, sizeof(void*)*7 + 2, v_inTypeClassResolution_3765_);
lean_ctor_set_uint8(v___x_3768_, sizeof(void*)*7 + 3, v_cacheInferType_3766_);
lean_inc(v_a_3751_);
v___x_3769_ = lean_whnf(v_a_3751_, v___x_3768_, v___y_3741_, v___y_3742_, v___y_3743_);
lean_dec_ref_known(v___x_3768_, 7);
v___y_3717_ = v___y_3740_;
v___y_3718_ = v___y_3738_;
v___y_3719_ = v___y_3743_;
v___y_3720_ = v_a_3751_;
v___y_3721_ = v___y_3741_;
v___y_3722_ = v_isHEq_3739_;
v___y_3723_ = v___y_3742_;
v___y_3724_ = v___x_3769_;
goto v___jp_3716_;
}
else
{
lean_object* v___x_3770_; 
lean_inc(v_a_3751_);
v___x_3770_ = lean_whnf(v_a_3751_, v___y_3740_, v___y_3741_, v___y_3742_, v___y_3743_);
v___y_3717_ = v___y_3740_;
v___y_3718_ = v___y_3738_;
v___y_3719_ = v___y_3743_;
v___y_3720_ = v_a_3751_;
v___y_3721_ = v___y_3741_;
v___y_3722_ = v_isHEq_3739_;
v___y_3723_ = v___y_3742_;
v___y_3724_ = v___x_3770_;
goto v___jp_3716_;
}
}
else
{
lean_object* v_a_3771_; 
v_a_3771_ = lean_ctor_get(v___x_3750_, 0);
lean_inc(v_a_3771_);
lean_dec_ref_known(v___x_3750_, 1);
v___y_3667_ = v___y_3740_;
v___y_3668_ = v___y_3738_;
v___y_3669_ = v___y_3743_;
v___y_3670_ = v___y_3741_;
v___y_3671_ = v_isHEq_3739_;
v___y_3672_ = v___y_3742_;
v_a_3673_ = v_a_3771_;
goto v___jp_3666_;
}
}
else
{
v___y_3643_ = v___y_3738_;
v___y_3644_ = v_isHEq_3739_;
v___y_3645_ = v___y_3740_;
v___y_3646_ = v___y_3741_;
v___y_3647_ = v___y_3742_;
v___y_3648_ = v___y_3743_;
goto v___jp_3642_;
}
}
else
{
lean_dec(v_a_3747_);
v___y_3643_ = v___y_3738_;
v___y_3644_ = v_isHEq_3739_;
v___y_3645_ = v___y_3740_;
v___y_3646_ = v___y_3741_;
v___y_3647_ = v___y_3742_;
v___y_3648_ = v___y_3743_;
goto v___jp_3642_;
}
}
else
{
lean_object* v_a_3772_; lean_object* v___x_3774_; uint8_t v_isShared_3775_; uint8_t v_isSharedCheck_3779_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3772_ = lean_ctor_get(v___x_3746_, 0);
v_isSharedCheck_3779_ = !lean_is_exclusive(v___x_3746_);
if (v_isSharedCheck_3779_ == 0)
{
v___x_3774_ = v___x_3746_;
v_isShared_3775_ = v_isSharedCheck_3779_;
goto v_resetjp_3773_;
}
else
{
lean_inc(v_a_3772_);
lean_dec(v___x_3746_);
v___x_3774_ = lean_box(0);
v_isShared_3775_ = v_isSharedCheck_3779_;
goto v_resetjp_3773_;
}
v_resetjp_3773_:
{
lean_object* v___x_3777_; 
if (v_isShared_3775_ == 0)
{
v___x_3777_ = v___x_3774_;
goto v_reusejp_3776_;
}
else
{
lean_object* v_reuseFailAlloc_3778_; 
v_reuseFailAlloc_3778_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3778_, 0, v_a_3772_);
v___x_3777_ = v_reuseFailAlloc_3778_;
goto v_reusejp_3776_;
}
v_reusejp_3776_:
{
return v___x_3777_;
}
}
}
}
else
{
v___y_3643_ = v___y_3738_;
v___y_3644_ = v_isHEq_3739_;
v___y_3645_ = v___y_3740_;
v___y_3646_ = v___y_3741_;
v___y_3647_ = v___y_3742_;
v___y_3648_ = v___y_3743_;
goto v___jp_3642_;
}
}
}
v___jp_3780_:
{
lean_object* v___x_3786_; 
lean_inc_ref(v___x_3641_);
v___x_3786_ = l_Lean_Meta_matchHEq_x3f(v___x_3641_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
if (lean_ptr_tag(v___x_3786_) == 0)
{
lean_object* v_a_3787_; 
v_a_3787_ = lean_ctor_get(v___x_3786_, 0);
lean_inc(v_a_3787_);
lean_dec_ref_known(v___x_3786_, 1);
if (lean_obj_tag(v_a_3787_) == 1)
{
lean_object* v_val_3788_; lean_object* v_snd_3789_; lean_object* v_snd_3790_; lean_object* v_fst_3791_; lean_object* v_fst_3792_; lean_object* v_fst_3793_; lean_object* v_snd_3794_; lean_object* v___x_3796_; uint8_t v_isShared_3797_; uint8_t v_isSharedCheck_3906_; 
v_val_3788_ = lean_ctor_get(v_a_3787_, 0);
lean_inc(v_val_3788_);
lean_dec_ref_known(v_a_3787_, 1);
v_snd_3789_ = lean_ctor_get(v_val_3788_, 1);
lean_inc(v_snd_3789_);
v_snd_3790_ = lean_ctor_get(v_snd_3789_, 1);
lean_inc(v_snd_3790_);
v_fst_3791_ = lean_ctor_get(v_val_3788_, 0);
lean_inc(v_fst_3791_);
lean_dec(v_val_3788_);
v_fst_3792_ = lean_ctor_get(v_snd_3789_, 0);
lean_inc(v_fst_3792_);
lean_dec(v_snd_3789_);
v_fst_3793_ = lean_ctor_get(v_snd_3790_, 0);
v_snd_3794_ = lean_ctor_get(v_snd_3790_, 1);
v_isSharedCheck_3906_ = !lean_is_exclusive(v_snd_3790_);
if (v_isSharedCheck_3906_ == 0)
{
v___x_3796_ = v_snd_3790_;
v_isShared_3797_ = v_isSharedCheck_3906_;
goto v_resetjp_3795_;
}
else
{
lean_inc(v_snd_3794_);
lean_inc(v_fst_3793_);
lean_dec(v_snd_3790_);
v___x_3796_ = lean_box(0);
v_isShared_3797_ = v_isSharedCheck_3906_;
goto v_resetjp_3795_;
}
v_resetjp_3795_:
{
lean_object* v___x_3798_; 
v___x_3798_ = l_Lean_Meta_matchConstructorApp_x3f(v_fst_3792_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
if (lean_ptr_tag(v___x_3798_) == 0)
{
lean_object* v_a_3799_; 
v_a_3799_ = lean_ctor_get(v___x_3798_, 0);
lean_inc(v_a_3799_);
lean_dec_ref_known(v___x_3798_, 1);
if (lean_obj_tag(v_a_3799_) == 1)
{
lean_object* v_val_3800_; lean_object* v___x_3802_; uint8_t v_isShared_3803_; uint8_t v_isSharedCheck_3897_; 
v_val_3800_ = lean_ctor_get(v_a_3799_, 0);
v_isSharedCheck_3897_ = !lean_is_exclusive(v_a_3799_);
if (v_isSharedCheck_3897_ == 0)
{
v___x_3802_ = v_a_3799_;
v_isShared_3803_ = v_isSharedCheck_3897_;
goto v_resetjp_3801_;
}
else
{
lean_inc(v_val_3800_);
lean_dec(v_a_3799_);
v___x_3802_ = lean_box(0);
v_isShared_3803_ = v_isSharedCheck_3897_;
goto v_resetjp_3801_;
}
v_resetjp_3801_:
{
lean_object* v___x_3804_; 
v___x_3804_ = l_Lean_Meta_matchConstructorApp_x3f(v_snd_3794_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
if (lean_ptr_tag(v___x_3804_) == 0)
{
lean_object* v_a_3805_; 
v_a_3805_ = lean_ctor_get(v___x_3804_, 0);
lean_inc(v_a_3805_);
lean_dec_ref_known(v___x_3804_, 1);
if (lean_obj_tag(v_a_3805_) == 1)
{
lean_object* v_val_3806_; lean_object* v___x_3808_; uint8_t v_isShared_3809_; uint8_t v_isSharedCheck_3888_; 
v_val_3806_ = lean_ctor_get(v_a_3805_, 0);
v_isSharedCheck_3888_ = !lean_is_exclusive(v_a_3805_);
if (v_isSharedCheck_3888_ == 0)
{
v___x_3808_ = v_a_3805_;
v_isShared_3809_ = v_isSharedCheck_3888_;
goto v_resetjp_3807_;
}
else
{
lean_inc(v_val_3806_);
lean_dec(v_a_3805_);
v___x_3808_ = lean_box(0);
v_isShared_3809_ = v_isSharedCheck_3888_;
goto v_resetjp_3807_;
}
v_resetjp_3807_:
{
lean_object* v_toConstantVal_3810_; lean_object* v_induct_3811_; lean_object* v___x_3812_; 
v_toConstantVal_3810_ = lean_ctor_get(v_val_3800_, 0);
lean_inc_ref(v_toConstantVal_3810_);
v_induct_3811_ = lean_ctor_get(v_val_3800_, 1);
lean_inc(v_induct_3811_);
lean_dec(v_val_3800_);
v___x_3812_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_3811_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
if (lean_ptr_tag(v___x_3812_) == 0)
{
lean_object* v_toConstantVal_3813_; lean_object* v_a_3814_; lean_object* v_name_3815_; lean_object* v_name_3816_; uint8_t v___x_3817_; 
v_toConstantVal_3813_ = lean_ctor_get(v_val_3806_, 0);
lean_inc_ref(v_toConstantVal_3813_);
lean_dec(v_val_3806_);
v_a_3814_ = lean_ctor_get(v___x_3812_, 0);
lean_inc(v_a_3814_);
lean_dec_ref_known(v___x_3812_, 1);
v_name_3815_ = lean_ctor_get(v_toConstantVal_3810_, 0);
lean_inc(v_name_3815_);
lean_dec_ref(v_toConstantVal_3810_);
v_name_3816_ = lean_ctor_get(v_toConstantVal_3813_, 0);
lean_inc(v_name_3816_);
lean_dec_ref(v_toConstantVal_3813_);
v___x_3817_ = lean_name_eq(v_name_3815_, v_name_3816_);
lean_dec(v_name_3816_);
lean_dec(v_name_3815_);
if (v___x_3817_ == 0)
{
uint8_t v___x_3818_; 
v___x_3818_ = lean_unbox(v_a_3814_);
lean_dec(v_a_3814_);
if (v___x_3818_ == 0)
{
lean_del_object(v___x_3808_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
lean_dec(v_fst_3793_);
lean_dec(v_fst_3791_);
v___y_3738_ = v_isEq_3781_;
v_isHEq_3739_ = v___x_3586_;
v___y_3740_ = v___y_3782_;
v___y_3741_ = v___y_3783_;
v___y_3742_ = v___y_3784_;
v___y_3743_ = v___y_3785_;
goto v___jp_3737_;
}
else
{
lean_object* v___x_3819_; 
v___x_3819_ = l_Lean_Meta_isExprDefEq(v_fst_3791_, v_fst_3793_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
if (lean_ptr_tag(v___x_3819_) == 0)
{
lean_object* v_a_3820_; uint8_t v___x_3821_; 
v_a_3820_ = lean_ctor_get(v___x_3819_, 0);
lean_inc(v_a_3820_);
lean_dec_ref_known(v___x_3819_, 1);
v___x_3821_ = lean_unbox(v_a_3820_);
lean_dec(v_a_3820_);
if (v___x_3821_ == 0)
{
lean_del_object(v___x_3808_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
v___y_3738_ = v_isEq_3781_;
v_isHEq_3739_ = v___x_3586_;
v___y_3740_ = v___y_3782_;
v___y_3741_ = v___y_3783_;
v___y_3742_ = v___y_3784_;
v___y_3743_ = v___y_3785_;
goto v___jp_3737_;
}
else
{
lean_object* v___x_3822_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec_ref(v_config_3575_);
lean_inc(v_mvarId_3576_);
v___x_3822_ = l_Lean_MVarId_getType(v_mvarId_3576_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
if (lean_ptr_tag(v___x_3822_) == 0)
{
lean_object* v_a_3823_; lean_object* v___x_3824_; lean_object* v___x_3825_; 
v_a_3823_ = lean_ctor_get(v___x_3822_, 0);
lean_inc(v_a_3823_);
lean_dec_ref_known(v___x_3822_, 1);
v___x_3824_ = l_Lean_LocalDecl_toExpr(v_val_3607_);
v___x_3825_ = l_Lean_Meta_mkEqOfHEq(v___x_3824_, v___x_3586_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
if (lean_ptr_tag(v___x_3825_) == 0)
{
lean_object* v_a_3826_; lean_object* v___x_3827_; 
v_a_3826_ = lean_ctor_get(v___x_3825_, 0);
lean_inc(v_a_3826_);
lean_dec_ref_known(v___x_3825_, 1);
v___x_3827_ = l_Lean_Meta_mkNoConfusion(v_a_3823_, v_a_3826_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_);
if (lean_ptr_tag(v___x_3827_) == 0)
{
lean_object* v_a_3828_; lean_object* v___x_3829_; 
v_a_3828_ = lean_ctor_get(v___x_3827_, 0);
lean_inc(v_a_3828_);
lean_dec_ref_known(v___x_3827_, 1);
v___x_3829_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3576_, v_a_3828_, v___y_3783_);
if (lean_ptr_tag(v___x_3829_) == 0)
{
lean_object* v___x_3830_; lean_object* v___x_3832_; 
lean_dec_ref_known(v___x_3829_, 1);
v___x_3830_ = lean_box(v___x_3586_);
if (v_isShared_3809_ == 0)
{
lean_ctor_set(v___x_3808_, 0, v___x_3830_);
v___x_3832_ = v___x_3808_;
goto v_reusejp_3831_;
}
else
{
lean_object* v_reuseFailAlloc_3839_; 
v_reuseFailAlloc_3839_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3839_, 0, v___x_3830_);
v___x_3832_ = v_reuseFailAlloc_3839_;
goto v_reusejp_3831_;
}
v_reusejp_3831_:
{
lean_object* v___x_3834_; 
if (v_isShared_3797_ == 0)
{
lean_ctor_set(v___x_3796_, 1, v___x_3611_);
lean_ctor_set(v___x_3796_, 0, v___x_3832_);
v___x_3834_ = v___x_3796_;
goto v_reusejp_3833_;
}
else
{
lean_object* v_reuseFailAlloc_3838_; 
v_reuseFailAlloc_3838_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3838_, 0, v___x_3832_);
lean_ctor_set(v_reuseFailAlloc_3838_, 1, v___x_3611_);
v___x_3834_ = v_reuseFailAlloc_3838_;
goto v_reusejp_3833_;
}
v_reusejp_3833_:
{
lean_object* v___x_3836_; 
if (v_isShared_3803_ == 0)
{
lean_ctor_set_tag(v___x_3802_, 0);
lean_ctor_set(v___x_3802_, 0, v___x_3834_);
v___x_3836_ = v___x_3802_;
goto v_reusejp_3835_;
}
else
{
lean_object* v_reuseFailAlloc_3837_; 
v_reuseFailAlloc_3837_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3837_, 0, v___x_3834_);
v___x_3836_ = v_reuseFailAlloc_3837_;
goto v_reusejp_3835_;
}
v_reusejp_3835_:
{
v_a_3593_ = v___x_3836_;
goto v___jp_3592_;
}
}
}
}
else
{
lean_object* v_a_3840_; lean_object* v___x_3842_; uint8_t v_isShared_3843_; uint8_t v_isSharedCheck_3847_; 
lean_del_object(v___x_3808_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_3840_ = lean_ctor_get(v___x_3829_, 0);
v_isSharedCheck_3847_ = !lean_is_exclusive(v___x_3829_);
if (v_isSharedCheck_3847_ == 0)
{
v___x_3842_ = v___x_3829_;
v_isShared_3843_ = v_isSharedCheck_3847_;
goto v_resetjp_3841_;
}
else
{
lean_inc(v_a_3840_);
lean_dec(v___x_3829_);
v___x_3842_ = lean_box(0);
v_isShared_3843_ = v_isSharedCheck_3847_;
goto v_resetjp_3841_;
}
v_resetjp_3841_:
{
lean_object* v___x_3845_; 
if (v_isShared_3843_ == 0)
{
v___x_3845_ = v___x_3842_;
goto v_reusejp_3844_;
}
else
{
lean_object* v_reuseFailAlloc_3846_; 
v_reuseFailAlloc_3846_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3846_, 0, v_a_3840_);
v___x_3845_ = v_reuseFailAlloc_3846_;
goto v_reusejp_3844_;
}
v_reusejp_3844_:
{
return v___x_3845_;
}
}
}
}
else
{
lean_object* v_a_3848_; lean_object* v___x_3850_; uint8_t v_isShared_3851_; uint8_t v_isSharedCheck_3855_; 
lean_del_object(v___x_3808_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_3848_ = lean_ctor_get(v___x_3827_, 0);
v_isSharedCheck_3855_ = !lean_is_exclusive(v___x_3827_);
if (v_isSharedCheck_3855_ == 0)
{
v___x_3850_ = v___x_3827_;
v_isShared_3851_ = v_isSharedCheck_3855_;
goto v_resetjp_3849_;
}
else
{
lean_inc(v_a_3848_);
lean_dec(v___x_3827_);
v___x_3850_ = lean_box(0);
v_isShared_3851_ = v_isSharedCheck_3855_;
goto v_resetjp_3849_;
}
v_resetjp_3849_:
{
lean_object* v___x_3853_; 
if (v_isShared_3851_ == 0)
{
v___x_3853_ = v___x_3850_;
goto v_reusejp_3852_;
}
else
{
lean_object* v_reuseFailAlloc_3854_; 
v_reuseFailAlloc_3854_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3854_, 0, v_a_3848_);
v___x_3853_ = v_reuseFailAlloc_3854_;
goto v_reusejp_3852_;
}
v_reusejp_3852_:
{
return v___x_3853_;
}
}
}
}
else
{
lean_object* v_a_3856_; lean_object* v___x_3858_; uint8_t v_isShared_3859_; uint8_t v_isSharedCheck_3863_; 
lean_dec(v_a_3823_);
lean_del_object(v___x_3808_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_3856_ = lean_ctor_get(v___x_3825_, 0);
v_isSharedCheck_3863_ = !lean_is_exclusive(v___x_3825_);
if (v_isSharedCheck_3863_ == 0)
{
v___x_3858_ = v___x_3825_;
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
else
{
lean_inc(v_a_3856_);
lean_dec(v___x_3825_);
v___x_3858_ = lean_box(0);
v_isShared_3859_ = v_isSharedCheck_3863_;
goto v_resetjp_3857_;
}
v_resetjp_3857_:
{
lean_object* v___x_3861_; 
if (v_isShared_3859_ == 0)
{
v___x_3861_ = v___x_3858_;
goto v_reusejp_3860_;
}
else
{
lean_object* v_reuseFailAlloc_3862_; 
v_reuseFailAlloc_3862_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3862_, 0, v_a_3856_);
v___x_3861_ = v_reuseFailAlloc_3862_;
goto v_reusejp_3860_;
}
v_reusejp_3860_:
{
return v___x_3861_;
}
}
}
}
else
{
lean_object* v_a_3864_; lean_object* v___x_3866_; uint8_t v_isShared_3867_; uint8_t v_isSharedCheck_3871_; 
lean_del_object(v___x_3808_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_3864_ = lean_ctor_get(v___x_3822_, 0);
v_isSharedCheck_3871_ = !lean_is_exclusive(v___x_3822_);
if (v_isSharedCheck_3871_ == 0)
{
v___x_3866_ = v___x_3822_;
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
else
{
lean_inc(v_a_3864_);
lean_dec(v___x_3822_);
v___x_3866_ = lean_box(0);
v_isShared_3867_ = v_isSharedCheck_3871_;
goto v_resetjp_3865_;
}
v_resetjp_3865_:
{
lean_object* v___x_3869_; 
if (v_isShared_3867_ == 0)
{
v___x_3869_ = v___x_3866_;
goto v_reusejp_3868_;
}
else
{
lean_object* v_reuseFailAlloc_3870_; 
v_reuseFailAlloc_3870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3870_, 0, v_a_3864_);
v___x_3869_ = v_reuseFailAlloc_3870_;
goto v_reusejp_3868_;
}
v_reusejp_3868_:
{
return v___x_3869_;
}
}
}
}
}
else
{
lean_object* v_a_3872_; lean_object* v___x_3874_; uint8_t v_isShared_3875_; uint8_t v_isSharedCheck_3879_; 
lean_del_object(v___x_3808_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3872_ = lean_ctor_get(v___x_3819_, 0);
v_isSharedCheck_3879_ = !lean_is_exclusive(v___x_3819_);
if (v_isSharedCheck_3879_ == 0)
{
v___x_3874_ = v___x_3819_;
v_isShared_3875_ = v_isSharedCheck_3879_;
goto v_resetjp_3873_;
}
else
{
lean_inc(v_a_3872_);
lean_dec(v___x_3819_);
v___x_3874_ = lean_box(0);
v_isShared_3875_ = v_isSharedCheck_3879_;
goto v_resetjp_3873_;
}
v_resetjp_3873_:
{
lean_object* v___x_3877_; 
if (v_isShared_3875_ == 0)
{
v___x_3877_ = v___x_3874_;
goto v_reusejp_3876_;
}
else
{
lean_object* v_reuseFailAlloc_3878_; 
v_reuseFailAlloc_3878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3878_, 0, v_a_3872_);
v___x_3877_ = v_reuseFailAlloc_3878_;
goto v_reusejp_3876_;
}
v_reusejp_3876_:
{
return v___x_3877_;
}
}
}
}
}
else
{
lean_dec(v_a_3814_);
lean_del_object(v___x_3808_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
lean_dec(v_fst_3793_);
lean_dec(v_fst_3791_);
v___y_3738_ = v_isEq_3781_;
v_isHEq_3739_ = v___x_3586_;
v___y_3740_ = v___y_3782_;
v___y_3741_ = v___y_3783_;
v___y_3742_ = v___y_3784_;
v___y_3743_ = v___y_3785_;
goto v___jp_3737_;
}
}
else
{
lean_object* v_a_3880_; lean_object* v___x_3882_; uint8_t v_isShared_3883_; uint8_t v_isSharedCheck_3887_; 
lean_dec_ref(v_toConstantVal_3810_);
lean_del_object(v___x_3808_);
lean_dec(v_val_3806_);
lean_del_object(v___x_3802_);
lean_del_object(v___x_3796_);
lean_dec(v_fst_3793_);
lean_dec(v_fst_3791_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3880_ = lean_ctor_get(v___x_3812_, 0);
v_isSharedCheck_3887_ = !lean_is_exclusive(v___x_3812_);
if (v_isSharedCheck_3887_ == 0)
{
v___x_3882_ = v___x_3812_;
v_isShared_3883_ = v_isSharedCheck_3887_;
goto v_resetjp_3881_;
}
else
{
lean_inc(v_a_3880_);
lean_dec(v___x_3812_);
v___x_3882_ = lean_box(0);
v_isShared_3883_ = v_isSharedCheck_3887_;
goto v_resetjp_3881_;
}
v_resetjp_3881_:
{
lean_object* v___x_3885_; 
if (v_isShared_3883_ == 0)
{
v___x_3885_ = v___x_3882_;
goto v_reusejp_3884_;
}
else
{
lean_object* v_reuseFailAlloc_3886_; 
v_reuseFailAlloc_3886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3886_, 0, v_a_3880_);
v___x_3885_ = v_reuseFailAlloc_3886_;
goto v_reusejp_3884_;
}
v_reusejp_3884_:
{
return v___x_3885_;
}
}
}
}
}
else
{
lean_dec(v_a_3805_);
lean_del_object(v___x_3802_);
lean_dec(v_val_3800_);
lean_del_object(v___x_3796_);
lean_dec(v_fst_3793_);
lean_dec(v_fst_3791_);
v___y_3738_ = v_isEq_3781_;
v_isHEq_3739_ = v___x_3586_;
v___y_3740_ = v___y_3782_;
v___y_3741_ = v___y_3783_;
v___y_3742_ = v___y_3784_;
v___y_3743_ = v___y_3785_;
goto v___jp_3737_;
}
}
else
{
lean_object* v_a_3889_; lean_object* v___x_3891_; uint8_t v_isShared_3892_; uint8_t v_isSharedCheck_3896_; 
lean_del_object(v___x_3802_);
lean_dec(v_val_3800_);
lean_del_object(v___x_3796_);
lean_dec(v_fst_3793_);
lean_dec(v_fst_3791_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3889_ = lean_ctor_get(v___x_3804_, 0);
v_isSharedCheck_3896_ = !lean_is_exclusive(v___x_3804_);
if (v_isSharedCheck_3896_ == 0)
{
v___x_3891_ = v___x_3804_;
v_isShared_3892_ = v_isSharedCheck_3896_;
goto v_resetjp_3890_;
}
else
{
lean_inc(v_a_3889_);
lean_dec(v___x_3804_);
v___x_3891_ = lean_box(0);
v_isShared_3892_ = v_isSharedCheck_3896_;
goto v_resetjp_3890_;
}
v_resetjp_3890_:
{
lean_object* v___x_3894_; 
if (v_isShared_3892_ == 0)
{
v___x_3894_ = v___x_3891_;
goto v_reusejp_3893_;
}
else
{
lean_object* v_reuseFailAlloc_3895_; 
v_reuseFailAlloc_3895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3895_, 0, v_a_3889_);
v___x_3894_ = v_reuseFailAlloc_3895_;
goto v_reusejp_3893_;
}
v_reusejp_3893_:
{
return v___x_3894_;
}
}
}
}
}
else
{
lean_dec(v_a_3799_);
lean_del_object(v___x_3796_);
lean_dec(v_snd_3794_);
lean_dec(v_fst_3793_);
lean_dec(v_fst_3791_);
v___y_3738_ = v_isEq_3781_;
v_isHEq_3739_ = v___x_3586_;
v___y_3740_ = v___y_3782_;
v___y_3741_ = v___y_3783_;
v___y_3742_ = v___y_3784_;
v___y_3743_ = v___y_3785_;
goto v___jp_3737_;
}
}
else
{
lean_object* v_a_3898_; lean_object* v___x_3900_; uint8_t v_isShared_3901_; uint8_t v_isSharedCheck_3905_; 
lean_del_object(v___x_3796_);
lean_dec(v_snd_3794_);
lean_dec(v_fst_3793_);
lean_dec(v_fst_3791_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3898_ = lean_ctor_get(v___x_3798_, 0);
v_isSharedCheck_3905_ = !lean_is_exclusive(v___x_3798_);
if (v_isSharedCheck_3905_ == 0)
{
v___x_3900_ = v___x_3798_;
v_isShared_3901_ = v_isSharedCheck_3905_;
goto v_resetjp_3899_;
}
else
{
lean_inc(v_a_3898_);
lean_dec(v___x_3798_);
v___x_3900_ = lean_box(0);
v_isShared_3901_ = v_isSharedCheck_3905_;
goto v_resetjp_3899_;
}
v_resetjp_3899_:
{
lean_object* v___x_3903_; 
if (v_isShared_3901_ == 0)
{
v___x_3903_ = v___x_3900_;
goto v_reusejp_3902_;
}
else
{
lean_object* v_reuseFailAlloc_3904_; 
v_reuseFailAlloc_3904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3904_, 0, v_a_3898_);
v___x_3903_ = v_reuseFailAlloc_3904_;
goto v_reusejp_3902_;
}
v_reusejp_3902_:
{
return v___x_3903_;
}
}
}
}
}
else
{
lean_dec(v_a_3787_);
v___y_3738_ = v_isEq_3781_;
v_isHEq_3739_ = v___x_3640_;
v___y_3740_ = v___y_3782_;
v___y_3741_ = v___y_3783_;
v___y_3742_ = v___y_3784_;
v___y_3743_ = v___y_3785_;
goto v___jp_3737_;
}
}
else
{
lean_object* v_a_3907_; lean_object* v___x_3909_; uint8_t v_isShared_3910_; uint8_t v_isSharedCheck_3914_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3907_ = lean_ctor_get(v___x_3786_, 0);
v_isSharedCheck_3914_ = !lean_is_exclusive(v___x_3786_);
if (v_isSharedCheck_3914_ == 0)
{
v___x_3909_ = v___x_3786_;
v_isShared_3910_ = v_isSharedCheck_3914_;
goto v_resetjp_3908_;
}
else
{
lean_inc(v_a_3907_);
lean_dec(v___x_3786_);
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
v___jp_3915_:
{
lean_object* v___x_3920_; 
lean_inc_ref(v___x_3641_);
v___x_3920_ = l_Lean_Meta_matchEq_x3f(v___x_3641_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
if (lean_ptr_tag(v___x_3920_) == 0)
{
lean_object* v_a_3921_; 
v_a_3921_ = lean_ctor_get(v___x_3920_, 0);
lean_inc(v_a_3921_);
lean_dec_ref_known(v___x_3920_, 1);
if (lean_obj_tag(v_a_3921_) == 1)
{
lean_object* v_val_3922_; lean_object* v_snd_3923_; lean_object* v_fst_3924_; lean_object* v_snd_3925_; lean_object* v___x_3927_; uint8_t v_isShared_3928_; uint8_t v_isSharedCheck_4016_; 
v_val_3922_ = lean_ctor_get(v_a_3921_, 0);
lean_inc(v_val_3922_);
lean_dec_ref_known(v_a_3921_, 1);
v_snd_3923_ = lean_ctor_get(v_val_3922_, 1);
lean_inc(v_snd_3923_);
lean_dec(v_val_3922_);
v_fst_3924_ = lean_ctor_get(v_snd_3923_, 0);
v_snd_3925_ = lean_ctor_get(v_snd_3923_, 1);
v_isSharedCheck_4016_ = !lean_is_exclusive(v_snd_3923_);
if (v_isSharedCheck_4016_ == 0)
{
v___x_3927_ = v_snd_3923_;
v_isShared_3928_ = v_isSharedCheck_4016_;
goto v_resetjp_3926_;
}
else
{
lean_inc(v_snd_3925_);
lean_inc(v_fst_3924_);
lean_dec(v_snd_3923_);
v___x_3927_ = lean_box(0);
v_isShared_3928_ = v_isSharedCheck_4016_;
goto v_resetjp_3926_;
}
v_resetjp_3926_:
{
lean_object* v___x_3929_; 
v___x_3929_ = l_Lean_Meta_matchConstructorApp_x3f(v_fst_3924_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
if (lean_ptr_tag(v___x_3929_) == 0)
{
lean_object* v_a_3930_; 
v_a_3930_ = lean_ctor_get(v___x_3929_, 0);
lean_inc(v_a_3930_);
lean_dec_ref_known(v___x_3929_, 1);
if (lean_obj_tag(v_a_3930_) == 1)
{
lean_object* v_val_3931_; lean_object* v___x_3933_; uint8_t v_isShared_3934_; uint8_t v_isSharedCheck_4007_; 
v_val_3931_ = lean_ctor_get(v_a_3930_, 0);
v_isSharedCheck_4007_ = !lean_is_exclusive(v_a_3930_);
if (v_isSharedCheck_4007_ == 0)
{
v___x_3933_ = v_a_3930_;
v_isShared_3934_ = v_isSharedCheck_4007_;
goto v_resetjp_3932_;
}
else
{
lean_inc(v_val_3931_);
lean_dec(v_a_3930_);
v___x_3933_ = lean_box(0);
v_isShared_3934_ = v_isSharedCheck_4007_;
goto v_resetjp_3932_;
}
v_resetjp_3932_:
{
lean_object* v___x_3935_; 
v___x_3935_ = l_Lean_Meta_matchConstructorApp_x3f(v_snd_3925_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
if (lean_ptr_tag(v___x_3935_) == 0)
{
lean_object* v_a_3936_; 
v_a_3936_ = lean_ctor_get(v___x_3935_, 0);
lean_inc(v_a_3936_);
lean_dec_ref_known(v___x_3935_, 1);
if (lean_obj_tag(v_a_3936_) == 1)
{
lean_object* v_val_3937_; lean_object* v___x_3939_; uint8_t v_isShared_3940_; uint8_t v_isSharedCheck_3998_; 
v_val_3937_ = lean_ctor_get(v_a_3936_, 0);
v_isSharedCheck_3998_ = !lean_is_exclusive(v_a_3936_);
if (v_isSharedCheck_3998_ == 0)
{
v___x_3939_ = v_a_3936_;
v_isShared_3940_ = v_isSharedCheck_3998_;
goto v_resetjp_3938_;
}
else
{
lean_inc(v_val_3937_);
lean_dec(v_a_3936_);
v___x_3939_ = lean_box(0);
v_isShared_3940_ = v_isSharedCheck_3998_;
goto v_resetjp_3938_;
}
v_resetjp_3938_:
{
lean_object* v_toConstantVal_3941_; lean_object* v_induct_3942_; lean_object* v___x_3943_; 
v_toConstantVal_3941_ = lean_ctor_get(v_val_3931_, 0);
lean_inc_ref(v_toConstantVal_3941_);
v_induct_3942_ = lean_ctor_get(v_val_3931_, 1);
lean_inc(v_induct_3942_);
lean_dec(v_val_3931_);
v___x_3943_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_3942_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
if (lean_ptr_tag(v___x_3943_) == 0)
{
lean_object* v_toConstantVal_3944_; lean_object* v_a_3945_; lean_object* v_name_3946_; lean_object* v_name_3947_; uint8_t v___x_3948_; 
v_toConstantVal_3944_ = lean_ctor_get(v_val_3937_, 0);
lean_inc_ref(v_toConstantVal_3944_);
lean_dec(v_val_3937_);
v_a_3945_ = lean_ctor_get(v___x_3943_, 0);
lean_inc(v_a_3945_);
lean_dec_ref_known(v___x_3943_, 1);
v_name_3946_ = lean_ctor_get(v_toConstantVal_3941_, 0);
lean_inc(v_name_3946_);
lean_dec_ref(v_toConstantVal_3941_);
v_name_3947_ = lean_ctor_get(v_toConstantVal_3944_, 0);
lean_inc(v_name_3947_);
lean_dec_ref(v_toConstantVal_3944_);
v___x_3948_ = lean_name_eq(v_name_3946_, v_name_3947_);
lean_dec(v_name_3947_);
lean_dec(v_name_3946_);
if (v___x_3948_ == 0)
{
uint8_t v___x_3949_; 
v___x_3949_ = lean_unbox(v_a_3945_);
lean_dec(v_a_3945_);
if (v___x_3949_ == 0)
{
lean_del_object(v___x_3939_);
lean_del_object(v___x_3933_);
lean_del_object(v___x_3927_);
v_isEq_3781_ = v___x_3586_;
v___y_3782_ = v___y_3916_;
v___y_3783_ = v___y_3917_;
v___y_3784_ = v___y_3918_;
v___y_3785_ = v___y_3919_;
goto v___jp_3780_;
}
else
{
lean_object* v___x_3950_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec_ref(v_config_3575_);
lean_inc(v_mvarId_3576_);
v___x_3950_ = l_Lean_MVarId_getType(v_mvarId_3576_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
if (lean_ptr_tag(v___x_3950_) == 0)
{
lean_object* v_a_3951_; lean_object* v___x_3952_; lean_object* v___x_3953_; 
v_a_3951_ = lean_ctor_get(v___x_3950_, 0);
lean_inc(v_a_3951_);
lean_dec_ref_known(v___x_3950_, 1);
v___x_3952_ = l_Lean_LocalDecl_toExpr(v_val_3607_);
v___x_3953_ = l_Lean_Meta_mkNoConfusion(v_a_3951_, v___x_3952_, v___y_3916_, v___y_3917_, v___y_3918_, v___y_3919_);
if (lean_ptr_tag(v___x_3953_) == 0)
{
lean_object* v_a_3954_; lean_object* v___x_3955_; 
v_a_3954_ = lean_ctor_get(v___x_3953_, 0);
lean_inc(v_a_3954_);
lean_dec_ref_known(v___x_3953_, 1);
v___x_3955_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3576_, v_a_3954_, v___y_3917_);
if (lean_ptr_tag(v___x_3955_) == 0)
{
lean_object* v___x_3956_; lean_object* v___x_3958_; 
lean_dec_ref_known(v___x_3955_, 1);
v___x_3956_ = lean_box(v___x_3586_);
if (v_isShared_3940_ == 0)
{
lean_ctor_set(v___x_3939_, 0, v___x_3956_);
v___x_3958_ = v___x_3939_;
goto v_reusejp_3957_;
}
else
{
lean_object* v_reuseFailAlloc_3965_; 
v_reuseFailAlloc_3965_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3965_, 0, v___x_3956_);
v___x_3958_ = v_reuseFailAlloc_3965_;
goto v_reusejp_3957_;
}
v_reusejp_3957_:
{
lean_object* v___x_3960_; 
if (v_isShared_3928_ == 0)
{
lean_ctor_set(v___x_3927_, 1, v___x_3611_);
lean_ctor_set(v___x_3927_, 0, v___x_3958_);
v___x_3960_ = v___x_3927_;
goto v_reusejp_3959_;
}
else
{
lean_object* v_reuseFailAlloc_3964_; 
v_reuseFailAlloc_3964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3964_, 0, v___x_3958_);
lean_ctor_set(v_reuseFailAlloc_3964_, 1, v___x_3611_);
v___x_3960_ = v_reuseFailAlloc_3964_;
goto v_reusejp_3959_;
}
v_reusejp_3959_:
{
lean_object* v___x_3962_; 
if (v_isShared_3934_ == 0)
{
lean_ctor_set_tag(v___x_3933_, 0);
lean_ctor_set(v___x_3933_, 0, v___x_3960_);
v___x_3962_ = v___x_3933_;
goto v_reusejp_3961_;
}
else
{
lean_object* v_reuseFailAlloc_3963_; 
v_reuseFailAlloc_3963_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3963_, 0, v___x_3960_);
v___x_3962_ = v_reuseFailAlloc_3963_;
goto v_reusejp_3961_;
}
v_reusejp_3961_:
{
v_a_3593_ = v___x_3962_;
goto v___jp_3592_;
}
}
}
}
else
{
lean_object* v_a_3966_; lean_object* v___x_3968_; uint8_t v_isShared_3969_; uint8_t v_isSharedCheck_3973_; 
lean_del_object(v___x_3939_);
lean_del_object(v___x_3933_);
lean_del_object(v___x_3927_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_3966_ = lean_ctor_get(v___x_3955_, 0);
v_isSharedCheck_3973_ = !lean_is_exclusive(v___x_3955_);
if (v_isSharedCheck_3973_ == 0)
{
v___x_3968_ = v___x_3955_;
v_isShared_3969_ = v_isSharedCheck_3973_;
goto v_resetjp_3967_;
}
else
{
lean_inc(v_a_3966_);
lean_dec(v___x_3955_);
v___x_3968_ = lean_box(0);
v_isShared_3969_ = v_isSharedCheck_3973_;
goto v_resetjp_3967_;
}
v_resetjp_3967_:
{
lean_object* v___x_3971_; 
if (v_isShared_3969_ == 0)
{
v___x_3971_ = v___x_3968_;
goto v_reusejp_3970_;
}
else
{
lean_object* v_reuseFailAlloc_3972_; 
v_reuseFailAlloc_3972_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3972_, 0, v_a_3966_);
v___x_3971_ = v_reuseFailAlloc_3972_;
goto v_reusejp_3970_;
}
v_reusejp_3970_:
{
return v___x_3971_;
}
}
}
}
else
{
lean_object* v_a_3974_; lean_object* v___x_3976_; uint8_t v_isShared_3977_; uint8_t v_isSharedCheck_3981_; 
lean_del_object(v___x_3939_);
lean_del_object(v___x_3933_);
lean_del_object(v___x_3927_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_3974_ = lean_ctor_get(v___x_3953_, 0);
v_isSharedCheck_3981_ = !lean_is_exclusive(v___x_3953_);
if (v_isSharedCheck_3981_ == 0)
{
v___x_3976_ = v___x_3953_;
v_isShared_3977_ = v_isSharedCheck_3981_;
goto v_resetjp_3975_;
}
else
{
lean_inc(v_a_3974_);
lean_dec(v___x_3953_);
v___x_3976_ = lean_box(0);
v_isShared_3977_ = v_isSharedCheck_3981_;
goto v_resetjp_3975_;
}
v_resetjp_3975_:
{
lean_object* v___x_3979_; 
if (v_isShared_3977_ == 0)
{
v___x_3979_ = v___x_3976_;
goto v_reusejp_3978_;
}
else
{
lean_object* v_reuseFailAlloc_3980_; 
v_reuseFailAlloc_3980_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3980_, 0, v_a_3974_);
v___x_3979_ = v_reuseFailAlloc_3980_;
goto v_reusejp_3978_;
}
v_reusejp_3978_:
{
return v___x_3979_;
}
}
}
}
else
{
lean_object* v_a_3982_; lean_object* v___x_3984_; uint8_t v_isShared_3985_; uint8_t v_isSharedCheck_3989_; 
lean_del_object(v___x_3939_);
lean_del_object(v___x_3933_);
lean_del_object(v___x_3927_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_3982_ = lean_ctor_get(v___x_3950_, 0);
v_isSharedCheck_3989_ = !lean_is_exclusive(v___x_3950_);
if (v_isSharedCheck_3989_ == 0)
{
v___x_3984_ = v___x_3950_;
v_isShared_3985_ = v_isSharedCheck_3989_;
goto v_resetjp_3983_;
}
else
{
lean_inc(v_a_3982_);
lean_dec(v___x_3950_);
v___x_3984_ = lean_box(0);
v_isShared_3985_ = v_isSharedCheck_3989_;
goto v_resetjp_3983_;
}
v_resetjp_3983_:
{
lean_object* v___x_3987_; 
if (v_isShared_3985_ == 0)
{
v___x_3987_ = v___x_3984_;
goto v_reusejp_3986_;
}
else
{
lean_object* v_reuseFailAlloc_3988_; 
v_reuseFailAlloc_3988_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3988_, 0, v_a_3982_);
v___x_3987_ = v_reuseFailAlloc_3988_;
goto v_reusejp_3986_;
}
v_reusejp_3986_:
{
return v___x_3987_;
}
}
}
}
}
else
{
lean_dec(v_a_3945_);
lean_del_object(v___x_3939_);
lean_del_object(v___x_3933_);
lean_del_object(v___x_3927_);
v_isEq_3781_ = v___x_3586_;
v___y_3782_ = v___y_3916_;
v___y_3783_ = v___y_3917_;
v___y_3784_ = v___y_3918_;
v___y_3785_ = v___y_3919_;
goto v___jp_3780_;
}
}
else
{
lean_object* v_a_3990_; lean_object* v___x_3992_; uint8_t v_isShared_3993_; uint8_t v_isSharedCheck_3997_; 
lean_dec_ref(v_toConstantVal_3941_);
lean_del_object(v___x_3939_);
lean_dec(v_val_3937_);
lean_del_object(v___x_3933_);
lean_del_object(v___x_3927_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3990_ = lean_ctor_get(v___x_3943_, 0);
v_isSharedCheck_3997_ = !lean_is_exclusive(v___x_3943_);
if (v_isSharedCheck_3997_ == 0)
{
v___x_3992_ = v___x_3943_;
v_isShared_3993_ = v_isSharedCheck_3997_;
goto v_resetjp_3991_;
}
else
{
lean_inc(v_a_3990_);
lean_dec(v___x_3943_);
v___x_3992_ = lean_box(0);
v_isShared_3993_ = v_isSharedCheck_3997_;
goto v_resetjp_3991_;
}
v_resetjp_3991_:
{
lean_object* v___x_3995_; 
if (v_isShared_3993_ == 0)
{
v___x_3995_ = v___x_3992_;
goto v_reusejp_3994_;
}
else
{
lean_object* v_reuseFailAlloc_3996_; 
v_reuseFailAlloc_3996_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3996_, 0, v_a_3990_);
v___x_3995_ = v_reuseFailAlloc_3996_;
goto v_reusejp_3994_;
}
v_reusejp_3994_:
{
return v___x_3995_;
}
}
}
}
}
else
{
lean_dec(v_a_3936_);
lean_del_object(v___x_3933_);
lean_dec(v_val_3931_);
lean_del_object(v___x_3927_);
v_isEq_3781_ = v___x_3586_;
v___y_3782_ = v___y_3916_;
v___y_3783_ = v___y_3917_;
v___y_3784_ = v___y_3918_;
v___y_3785_ = v___y_3919_;
goto v___jp_3780_;
}
}
else
{
lean_object* v_a_3999_; lean_object* v___x_4001_; uint8_t v_isShared_4002_; uint8_t v_isSharedCheck_4006_; 
lean_del_object(v___x_3933_);
lean_dec(v_val_3931_);
lean_del_object(v___x_3927_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3999_ = lean_ctor_get(v___x_3935_, 0);
v_isSharedCheck_4006_ = !lean_is_exclusive(v___x_3935_);
if (v_isSharedCheck_4006_ == 0)
{
v___x_4001_ = v___x_3935_;
v_isShared_4002_ = v_isSharedCheck_4006_;
goto v_resetjp_4000_;
}
else
{
lean_inc(v_a_3999_);
lean_dec(v___x_3935_);
v___x_4001_ = lean_box(0);
v_isShared_4002_ = v_isSharedCheck_4006_;
goto v_resetjp_4000_;
}
v_resetjp_4000_:
{
lean_object* v___x_4004_; 
if (v_isShared_4002_ == 0)
{
v___x_4004_ = v___x_4001_;
goto v_reusejp_4003_;
}
else
{
lean_object* v_reuseFailAlloc_4005_; 
v_reuseFailAlloc_4005_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4005_, 0, v_a_3999_);
v___x_4004_ = v_reuseFailAlloc_4005_;
goto v_reusejp_4003_;
}
v_reusejp_4003_:
{
return v___x_4004_;
}
}
}
}
}
else
{
lean_dec(v_a_3930_);
lean_del_object(v___x_3927_);
lean_dec(v_snd_3925_);
v_isEq_3781_ = v___x_3586_;
v___y_3782_ = v___y_3916_;
v___y_3783_ = v___y_3917_;
v___y_3784_ = v___y_3918_;
v___y_3785_ = v___y_3919_;
goto v___jp_3780_;
}
}
else
{
lean_object* v_a_4008_; lean_object* v___x_4010_; uint8_t v_isShared_4011_; uint8_t v_isSharedCheck_4015_; 
lean_del_object(v___x_3927_);
lean_dec(v_snd_3925_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_4008_ = lean_ctor_get(v___x_3929_, 0);
v_isSharedCheck_4015_ = !lean_is_exclusive(v___x_3929_);
if (v_isSharedCheck_4015_ == 0)
{
v___x_4010_ = v___x_3929_;
v_isShared_4011_ = v_isSharedCheck_4015_;
goto v_resetjp_4009_;
}
else
{
lean_inc(v_a_4008_);
lean_dec(v___x_3929_);
v___x_4010_ = lean_box(0);
v_isShared_4011_ = v_isSharedCheck_4015_;
goto v_resetjp_4009_;
}
v_resetjp_4009_:
{
lean_object* v___x_4013_; 
if (v_isShared_4011_ == 0)
{
v___x_4013_ = v___x_4010_;
goto v_reusejp_4012_;
}
else
{
lean_object* v_reuseFailAlloc_4014_; 
v_reuseFailAlloc_4014_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4014_, 0, v_a_4008_);
v___x_4013_ = v_reuseFailAlloc_4014_;
goto v_reusejp_4012_;
}
v_reusejp_4012_:
{
return v___x_4013_;
}
}
}
}
}
else
{
lean_dec(v_a_3921_);
v_isEq_3781_ = v___x_3640_;
v___y_3782_ = v___y_3916_;
v___y_3783_ = v___y_3917_;
v___y_3784_ = v___y_3918_;
v___y_3785_ = v___y_3919_;
goto v___jp_3780_;
}
}
else
{
lean_object* v_a_4017_; lean_object* v___x_4019_; uint8_t v_isShared_4020_; uint8_t v_isSharedCheck_4024_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_4017_ = lean_ctor_get(v___x_3920_, 0);
v_isSharedCheck_4024_ = !lean_is_exclusive(v___x_3920_);
if (v_isSharedCheck_4024_ == 0)
{
v___x_4019_ = v___x_3920_;
v_isShared_4020_ = v_isSharedCheck_4024_;
goto v_resetjp_4018_;
}
else
{
lean_inc(v_a_4017_);
lean_dec(v___x_3920_);
v___x_4019_ = lean_box(0);
v_isShared_4020_ = v_isSharedCheck_4024_;
goto v_resetjp_4018_;
}
v_resetjp_4018_:
{
lean_object* v___x_4022_; 
if (v_isShared_4020_ == 0)
{
v___x_4022_ = v___x_4019_;
goto v_reusejp_4021_;
}
else
{
lean_object* v_reuseFailAlloc_4023_; 
v_reuseFailAlloc_4023_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4023_, 0, v_a_4017_);
v___x_4022_ = v_reuseFailAlloc_4023_;
goto v_reusejp_4021_;
}
v_reusejp_4021_:
{
return v___x_4022_;
}
}
}
}
v___jp_4025_:
{
lean_object* v___x_4030_; 
lean_inc_ref(v___x_3641_);
v___x_4030_ = l_Lean_refutableHasNotBit_x3f(v___x_3641_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
if (lean_ptr_tag(v___x_4030_) == 0)
{
lean_object* v_a_4031_; 
v_a_4031_ = lean_ctor_get(v___x_4030_, 0);
lean_inc(v_a_4031_);
lean_dec_ref_known(v___x_4030_, 1);
if (lean_obj_tag(v_a_4031_) == 1)
{
lean_object* v_val_4032_; lean_object* v___x_4034_; uint8_t v_isShared_4035_; uint8_t v_isSharedCheck_4072_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec_ref(v_config_3575_);
v_val_4032_ = lean_ctor_get(v_a_4031_, 0);
v_isSharedCheck_4072_ = !lean_is_exclusive(v_a_4031_);
if (v_isSharedCheck_4072_ == 0)
{
v___x_4034_ = v_a_4031_;
v_isShared_4035_ = v_isSharedCheck_4072_;
goto v_resetjp_4033_;
}
else
{
lean_inc(v_val_4032_);
lean_dec(v_a_4031_);
v___x_4034_ = lean_box(0);
v_isShared_4035_ = v_isSharedCheck_4072_;
goto v_resetjp_4033_;
}
v_resetjp_4033_:
{
lean_object* v___x_4036_; 
lean_inc(v_mvarId_3576_);
v___x_4036_ = l_Lean_MVarId_getType(v_mvarId_3576_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
if (lean_ptr_tag(v___x_4036_) == 0)
{
lean_object* v_a_4037_; lean_object* v___x_4038_; lean_object* v___x_4039_; 
v_a_4037_ = lean_ctor_get(v___x_4036_, 0);
lean_inc(v_a_4037_);
lean_dec_ref_known(v___x_4036_, 1);
v___x_4038_ = l_Lean_LocalDecl_toExpr(v_val_3607_);
v___x_4039_ = l_Lean_Meta_mkAbsurd(v_a_4037_, v_val_4032_, v___x_4038_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
if (lean_ptr_tag(v___x_4039_) == 0)
{
lean_object* v_a_4040_; lean_object* v___x_4041_; 
v_a_4040_ = lean_ctor_get(v___x_4039_, 0);
lean_inc(v_a_4040_);
lean_dec_ref_known(v___x_4039_, 1);
v___x_4041_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3576_, v_a_4040_, v___y_4027_);
if (lean_ptr_tag(v___x_4041_) == 0)
{
lean_object* v___x_4042_; lean_object* v___x_4044_; 
lean_dec_ref_known(v___x_4041_, 1);
v___x_4042_ = lean_box(v___x_3586_);
if (v_isShared_4035_ == 0)
{
lean_ctor_set(v___x_4034_, 0, v___x_4042_);
v___x_4044_ = v___x_4034_;
goto v_reusejp_4043_;
}
else
{
lean_object* v_reuseFailAlloc_4047_; 
v_reuseFailAlloc_4047_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4047_, 0, v___x_4042_);
v___x_4044_ = v_reuseFailAlloc_4047_;
goto v_reusejp_4043_;
}
v_reusejp_4043_:
{
lean_object* v___x_4045_; lean_object* v___x_4046_; 
v___x_4045_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4045_, 0, v___x_4044_);
lean_ctor_set(v___x_4045_, 1, v___x_3611_);
v___x_4046_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4046_, 0, v___x_4045_);
v_a_3593_ = v___x_4046_;
goto v___jp_3592_;
}
}
else
{
lean_object* v_a_4048_; lean_object* v___x_4050_; uint8_t v_isShared_4051_; uint8_t v_isSharedCheck_4055_; 
lean_del_object(v___x_4034_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_4048_ = lean_ctor_get(v___x_4041_, 0);
v_isSharedCheck_4055_ = !lean_is_exclusive(v___x_4041_);
if (v_isSharedCheck_4055_ == 0)
{
v___x_4050_ = v___x_4041_;
v_isShared_4051_ = v_isSharedCheck_4055_;
goto v_resetjp_4049_;
}
else
{
lean_inc(v_a_4048_);
lean_dec(v___x_4041_);
v___x_4050_ = lean_box(0);
v_isShared_4051_ = v_isSharedCheck_4055_;
goto v_resetjp_4049_;
}
v_resetjp_4049_:
{
lean_object* v___x_4053_; 
if (v_isShared_4051_ == 0)
{
v___x_4053_ = v___x_4050_;
goto v_reusejp_4052_;
}
else
{
lean_object* v_reuseFailAlloc_4054_; 
v_reuseFailAlloc_4054_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4054_, 0, v_a_4048_);
v___x_4053_ = v_reuseFailAlloc_4054_;
goto v_reusejp_4052_;
}
v_reusejp_4052_:
{
return v___x_4053_;
}
}
}
}
else
{
lean_object* v_a_4056_; lean_object* v___x_4058_; uint8_t v_isShared_4059_; uint8_t v_isSharedCheck_4063_; 
lean_del_object(v___x_4034_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_4056_ = lean_ctor_get(v___x_4039_, 0);
v_isSharedCheck_4063_ = !lean_is_exclusive(v___x_4039_);
if (v_isSharedCheck_4063_ == 0)
{
v___x_4058_ = v___x_4039_;
v_isShared_4059_ = v_isSharedCheck_4063_;
goto v_resetjp_4057_;
}
else
{
lean_inc(v_a_4056_);
lean_dec(v___x_4039_);
v___x_4058_ = lean_box(0);
v_isShared_4059_ = v_isSharedCheck_4063_;
goto v_resetjp_4057_;
}
v_resetjp_4057_:
{
lean_object* v___x_4061_; 
if (v_isShared_4059_ == 0)
{
v___x_4061_ = v___x_4058_;
goto v_reusejp_4060_;
}
else
{
lean_object* v_reuseFailAlloc_4062_; 
v_reuseFailAlloc_4062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4062_, 0, v_a_4056_);
v___x_4061_ = v_reuseFailAlloc_4062_;
goto v_reusejp_4060_;
}
v_reusejp_4060_:
{
return v___x_4061_;
}
}
}
}
else
{
lean_object* v_a_4064_; lean_object* v___x_4066_; uint8_t v_isShared_4067_; uint8_t v_isSharedCheck_4071_; 
lean_del_object(v___x_4034_);
lean_dec(v_val_4032_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_4064_ = lean_ctor_get(v___x_4036_, 0);
v_isSharedCheck_4071_ = !lean_is_exclusive(v___x_4036_);
if (v_isSharedCheck_4071_ == 0)
{
v___x_4066_ = v___x_4036_;
v_isShared_4067_ = v_isSharedCheck_4071_;
goto v_resetjp_4065_;
}
else
{
lean_inc(v_a_4064_);
lean_dec(v___x_4036_);
v___x_4066_ = lean_box(0);
v_isShared_4067_ = v_isSharedCheck_4071_;
goto v_resetjp_4065_;
}
v_resetjp_4065_:
{
lean_object* v___x_4069_; 
if (v_isShared_4067_ == 0)
{
v___x_4069_ = v___x_4066_;
goto v_reusejp_4068_;
}
else
{
lean_object* v_reuseFailAlloc_4070_; 
v_reuseFailAlloc_4070_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4070_, 0, v_a_4064_);
v___x_4069_ = v_reuseFailAlloc_4070_;
goto v_reusejp_4068_;
}
v_reusejp_4068_:
{
return v___x_4069_;
}
}
}
}
}
else
{
lean_object* v___x_4073_; 
lean_dec(v_a_4031_);
lean_inc_ref(v___x_3641_);
v___x_4073_ = l_Lean_Meta_matchNe_x3f(v___x_3641_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
if (lean_ptr_tag(v___x_4073_) == 0)
{
lean_object* v_a_4074_; 
v_a_4074_ = lean_ctor_get(v___x_4073_, 0);
lean_inc(v_a_4074_);
lean_dec_ref_known(v___x_4073_, 1);
if (lean_obj_tag(v_a_4074_) == 1)
{
lean_object* v_val_4075_; lean_object* v___x_4077_; uint8_t v_isShared_4078_; uint8_t v_isSharedCheck_4145_; 
v_val_4075_ = lean_ctor_get(v_a_4074_, 0);
v_isSharedCheck_4145_ = !lean_is_exclusive(v_a_4074_);
if (v_isSharedCheck_4145_ == 0)
{
v___x_4077_ = v_a_4074_;
v_isShared_4078_ = v_isSharedCheck_4145_;
goto v_resetjp_4076_;
}
else
{
lean_inc(v_val_4075_);
lean_dec(v_a_4074_);
v___x_4077_ = lean_box(0);
v_isShared_4078_ = v_isSharedCheck_4145_;
goto v_resetjp_4076_;
}
v_resetjp_4076_:
{
lean_object* v_snd_4079_; lean_object* v_fst_4080_; lean_object* v_snd_4081_; lean_object* v___x_4083_; uint8_t v_isShared_4084_; uint8_t v_isSharedCheck_4144_; 
v_snd_4079_ = lean_ctor_get(v_val_4075_, 1);
lean_inc(v_snd_4079_);
lean_dec(v_val_4075_);
v_fst_4080_ = lean_ctor_get(v_snd_4079_, 0);
v_snd_4081_ = lean_ctor_get(v_snd_4079_, 1);
v_isSharedCheck_4144_ = !lean_is_exclusive(v_snd_4079_);
if (v_isSharedCheck_4144_ == 0)
{
v___x_4083_ = v_snd_4079_;
v_isShared_4084_ = v_isSharedCheck_4144_;
goto v_resetjp_4082_;
}
else
{
lean_inc(v_snd_4081_);
lean_inc(v_fst_4080_);
lean_dec(v_snd_4079_);
v___x_4083_ = lean_box(0);
v_isShared_4084_ = v_isSharedCheck_4144_;
goto v_resetjp_4082_;
}
v_resetjp_4082_:
{
lean_object* v___x_4085_; 
lean_inc(v_fst_4080_);
v___x_4085_ = l_Lean_Meta_isExprDefEq(v_fst_4080_, v_snd_4081_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
if (lean_ptr_tag(v___x_4085_) == 0)
{
lean_object* v_a_4086_; uint8_t v___x_4087_; 
v_a_4086_ = lean_ctor_get(v___x_4085_, 0);
lean_inc(v_a_4086_);
lean_dec_ref_known(v___x_4085_, 1);
v___x_4087_ = lean_unbox(v_a_4086_);
lean_dec(v_a_4086_);
if (v___x_4087_ == 0)
{
lean_del_object(v___x_4083_);
lean_dec(v_fst_4080_);
lean_del_object(v___x_4077_);
v___y_3916_ = v___y_4026_;
v___y_3917_ = v___y_4027_;
v___y_3918_ = v___y_4028_;
v___y_3919_ = v___y_4029_;
goto v___jp_3915_;
}
else
{
lean_object* v___x_4088_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec_ref(v_config_3575_);
lean_inc(v_mvarId_3576_);
v___x_4088_ = l_Lean_MVarId_getType(v_mvarId_3576_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
if (lean_ptr_tag(v___x_4088_) == 0)
{
lean_object* v_a_4089_; lean_object* v___x_4090_; 
v_a_4089_ = lean_ctor_get(v___x_4088_, 0);
lean_inc(v_a_4089_);
lean_dec_ref_known(v___x_4088_, 1);
v___x_4090_ = l_Lean_Meta_mkEqRefl(v_fst_4080_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
if (lean_ptr_tag(v___x_4090_) == 0)
{
lean_object* v_a_4091_; lean_object* v___x_4092_; lean_object* v___x_4093_; 
v_a_4091_ = lean_ctor_get(v___x_4090_, 0);
lean_inc(v_a_4091_);
lean_dec_ref_known(v___x_4090_, 1);
v___x_4092_ = l_Lean_LocalDecl_toExpr(v_val_3607_);
v___x_4093_ = l_Lean_Meta_mkAbsurd(v_a_4089_, v_a_4091_, v___x_4092_, v___y_4026_, v___y_4027_, v___y_4028_, v___y_4029_);
if (lean_ptr_tag(v___x_4093_) == 0)
{
lean_object* v_a_4094_; lean_object* v___x_4095_; 
v_a_4094_ = lean_ctor_get(v___x_4093_, 0);
lean_inc(v_a_4094_);
lean_dec_ref_known(v___x_4093_, 1);
v___x_4095_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_3576_, v_a_4094_, v___y_4027_);
if (lean_ptr_tag(v___x_4095_) == 0)
{
lean_object* v___x_4096_; lean_object* v___x_4098_; 
lean_dec_ref_known(v___x_4095_, 1);
v___x_4096_ = lean_box(v___x_3586_);
if (v_isShared_4078_ == 0)
{
lean_ctor_set(v___x_4077_, 0, v___x_4096_);
v___x_4098_ = v___x_4077_;
goto v_reusejp_4097_;
}
else
{
lean_object* v_reuseFailAlloc_4103_; 
v_reuseFailAlloc_4103_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4103_, 0, v___x_4096_);
v___x_4098_ = v_reuseFailAlloc_4103_;
goto v_reusejp_4097_;
}
v_reusejp_4097_:
{
lean_object* v___x_4100_; 
if (v_isShared_4084_ == 0)
{
lean_ctor_set(v___x_4083_, 1, v___x_3611_);
lean_ctor_set(v___x_4083_, 0, v___x_4098_);
v___x_4100_ = v___x_4083_;
goto v_reusejp_4099_;
}
else
{
lean_object* v_reuseFailAlloc_4102_; 
v_reuseFailAlloc_4102_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4102_, 0, v___x_4098_);
lean_ctor_set(v_reuseFailAlloc_4102_, 1, v___x_3611_);
v___x_4100_ = v_reuseFailAlloc_4102_;
goto v_reusejp_4099_;
}
v_reusejp_4099_:
{
lean_object* v___x_4101_; 
v___x_4101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4101_, 0, v___x_4100_);
v_a_3593_ = v___x_4101_;
goto v___jp_3592_;
}
}
}
else
{
lean_object* v_a_4104_; lean_object* v___x_4106_; uint8_t v_isShared_4107_; uint8_t v_isSharedCheck_4111_; 
lean_del_object(v___x_4083_);
lean_del_object(v___x_4077_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_4104_ = lean_ctor_get(v___x_4095_, 0);
v_isSharedCheck_4111_ = !lean_is_exclusive(v___x_4095_);
if (v_isSharedCheck_4111_ == 0)
{
v___x_4106_ = v___x_4095_;
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
else
{
lean_inc(v_a_4104_);
lean_dec(v___x_4095_);
v___x_4106_ = lean_box(0);
v_isShared_4107_ = v_isSharedCheck_4111_;
goto v_resetjp_4105_;
}
v_resetjp_4105_:
{
lean_object* v___x_4109_; 
if (v_isShared_4107_ == 0)
{
v___x_4109_ = v___x_4106_;
goto v_reusejp_4108_;
}
else
{
lean_object* v_reuseFailAlloc_4110_; 
v_reuseFailAlloc_4110_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4110_, 0, v_a_4104_);
v___x_4109_ = v_reuseFailAlloc_4110_;
goto v_reusejp_4108_;
}
v_reusejp_4108_:
{
return v___x_4109_;
}
}
}
}
else
{
lean_object* v_a_4112_; lean_object* v___x_4114_; uint8_t v_isShared_4115_; uint8_t v_isSharedCheck_4119_; 
lean_del_object(v___x_4083_);
lean_del_object(v___x_4077_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_4112_ = lean_ctor_get(v___x_4093_, 0);
v_isSharedCheck_4119_ = !lean_is_exclusive(v___x_4093_);
if (v_isSharedCheck_4119_ == 0)
{
v___x_4114_ = v___x_4093_;
v_isShared_4115_ = v_isSharedCheck_4119_;
goto v_resetjp_4113_;
}
else
{
lean_inc(v_a_4112_);
lean_dec(v___x_4093_);
v___x_4114_ = lean_box(0);
v_isShared_4115_ = v_isSharedCheck_4119_;
goto v_resetjp_4113_;
}
v_resetjp_4113_:
{
lean_object* v___x_4117_; 
if (v_isShared_4115_ == 0)
{
v___x_4117_ = v___x_4114_;
goto v_reusejp_4116_;
}
else
{
lean_object* v_reuseFailAlloc_4118_; 
v_reuseFailAlloc_4118_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4118_, 0, v_a_4112_);
v___x_4117_ = v_reuseFailAlloc_4118_;
goto v_reusejp_4116_;
}
v_reusejp_4116_:
{
return v___x_4117_;
}
}
}
}
else
{
lean_object* v_a_4120_; lean_object* v___x_4122_; uint8_t v_isShared_4123_; uint8_t v_isSharedCheck_4127_; 
lean_dec(v_a_4089_);
lean_del_object(v___x_4083_);
lean_del_object(v___x_4077_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_4120_ = lean_ctor_get(v___x_4090_, 0);
v_isSharedCheck_4127_ = !lean_is_exclusive(v___x_4090_);
if (v_isSharedCheck_4127_ == 0)
{
v___x_4122_ = v___x_4090_;
v_isShared_4123_ = v_isSharedCheck_4127_;
goto v_resetjp_4121_;
}
else
{
lean_inc(v_a_4120_);
lean_dec(v___x_4090_);
v___x_4122_ = lean_box(0);
v_isShared_4123_ = v_isSharedCheck_4127_;
goto v_resetjp_4121_;
}
v_resetjp_4121_:
{
lean_object* v___x_4125_; 
if (v_isShared_4123_ == 0)
{
v___x_4125_ = v___x_4122_;
goto v_reusejp_4124_;
}
else
{
lean_object* v_reuseFailAlloc_4126_; 
v_reuseFailAlloc_4126_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4126_, 0, v_a_4120_);
v___x_4125_ = v_reuseFailAlloc_4126_;
goto v_reusejp_4124_;
}
v_reusejp_4124_:
{
return v___x_4125_;
}
}
}
}
else
{
lean_object* v_a_4128_; lean_object* v___x_4130_; uint8_t v_isShared_4131_; uint8_t v_isSharedCheck_4135_; 
lean_del_object(v___x_4083_);
lean_dec(v_fst_4080_);
lean_del_object(v___x_4077_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
v_a_4128_ = lean_ctor_get(v___x_4088_, 0);
v_isSharedCheck_4135_ = !lean_is_exclusive(v___x_4088_);
if (v_isSharedCheck_4135_ == 0)
{
v___x_4130_ = v___x_4088_;
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
else
{
lean_inc(v_a_4128_);
lean_dec(v___x_4088_);
v___x_4130_ = lean_box(0);
v_isShared_4131_ = v_isSharedCheck_4135_;
goto v_resetjp_4129_;
}
v_resetjp_4129_:
{
lean_object* v___x_4133_; 
if (v_isShared_4131_ == 0)
{
v___x_4133_ = v___x_4130_;
goto v_reusejp_4132_;
}
else
{
lean_object* v_reuseFailAlloc_4134_; 
v_reuseFailAlloc_4134_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4134_, 0, v_a_4128_);
v___x_4133_ = v_reuseFailAlloc_4134_;
goto v_reusejp_4132_;
}
v_reusejp_4132_:
{
return v___x_4133_;
}
}
}
}
}
else
{
lean_object* v_a_4136_; lean_object* v___x_4138_; uint8_t v_isShared_4139_; uint8_t v_isSharedCheck_4143_; 
lean_del_object(v___x_4083_);
lean_dec(v_fst_4080_);
lean_del_object(v___x_4077_);
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_4136_ = lean_ctor_get(v___x_4085_, 0);
v_isSharedCheck_4143_ = !lean_is_exclusive(v___x_4085_);
if (v_isSharedCheck_4143_ == 0)
{
v___x_4138_ = v___x_4085_;
v_isShared_4139_ = v_isSharedCheck_4143_;
goto v_resetjp_4137_;
}
else
{
lean_inc(v_a_4136_);
lean_dec(v___x_4085_);
v___x_4138_ = lean_box(0);
v_isShared_4139_ = v_isSharedCheck_4143_;
goto v_resetjp_4137_;
}
v_resetjp_4137_:
{
lean_object* v___x_4141_; 
if (v_isShared_4139_ == 0)
{
v___x_4141_ = v___x_4138_;
goto v_reusejp_4140_;
}
else
{
lean_object* v_reuseFailAlloc_4142_; 
v_reuseFailAlloc_4142_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4142_, 0, v_a_4136_);
v___x_4141_ = v_reuseFailAlloc_4142_;
goto v_reusejp_4140_;
}
v_reusejp_4140_:
{
return v___x_4141_;
}
}
}
}
}
}
else
{
lean_dec(v_a_4074_);
v___y_3916_ = v___y_4026_;
v___y_3917_ = v___y_4027_;
v___y_3918_ = v___y_4028_;
v___y_3919_ = v___y_4029_;
goto v___jp_3915_;
}
}
else
{
lean_object* v_a_4146_; lean_object* v___x_4148_; uint8_t v_isShared_4149_; uint8_t v_isSharedCheck_4153_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_4146_ = lean_ctor_get(v___x_4073_, 0);
v_isSharedCheck_4153_ = !lean_is_exclusive(v___x_4073_);
if (v_isSharedCheck_4153_ == 0)
{
v___x_4148_ = v___x_4073_;
v_isShared_4149_ = v_isSharedCheck_4153_;
goto v_resetjp_4147_;
}
else
{
lean_inc(v_a_4146_);
lean_dec(v___x_4073_);
v___x_4148_ = lean_box(0);
v_isShared_4149_ = v_isSharedCheck_4153_;
goto v_resetjp_4147_;
}
v_resetjp_4147_:
{
lean_object* v___x_4151_; 
if (v_isShared_4149_ == 0)
{
v___x_4151_ = v___x_4148_;
goto v_reusejp_4150_;
}
else
{
lean_object* v_reuseFailAlloc_4152_; 
v_reuseFailAlloc_4152_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4152_, 0, v_a_4146_);
v___x_4151_ = v_reuseFailAlloc_4152_;
goto v_reusejp_4150_;
}
v_reusejp_4150_:
{
return v___x_4151_;
}
}
}
}
}
else
{
lean_object* v_a_4154_; lean_object* v___x_4156_; uint8_t v_isShared_4157_; uint8_t v_isSharedCheck_4161_; 
lean_dec_ref(v___x_3641_);
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_4154_ = lean_ctor_get(v___x_4030_, 0);
v_isSharedCheck_4161_ = !lean_is_exclusive(v___x_4030_);
if (v_isSharedCheck_4161_ == 0)
{
v___x_4156_ = v___x_4030_;
v_isShared_4157_ = v_isSharedCheck_4161_;
goto v_resetjp_4155_;
}
else
{
lean_inc(v_a_4154_);
lean_dec(v___x_4030_);
v___x_4156_ = lean_box(0);
v_isShared_4157_ = v_isSharedCheck_4161_;
goto v_resetjp_4155_;
}
v_resetjp_4155_:
{
lean_object* v___x_4159_; 
if (v_isShared_4157_ == 0)
{
v___x_4159_ = v___x_4156_;
goto v_reusejp_4158_;
}
else
{
lean_object* v_reuseFailAlloc_4160_; 
v_reuseFailAlloc_4160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4160_, 0, v_a_4154_);
v___x_4159_ = v_reuseFailAlloc_4160_;
goto v_reusejp_4158_;
}
v_reusejp_4158_:
{
return v___x_4159_;
}
}
}
}
}
else
{
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_3601_ = v___x_3612_;
goto v___jp_3600_;
}
v___jp_3613_:
{
uint8_t v_emptyType_3620_; 
v_emptyType_3620_ = lean_ctor_get_uint8(v_config_3575_, sizeof(void*)*1 + 1);
if (v_emptyType_3620_ == 0)
{
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_3601_ = v___x_3612_;
goto v___jp_3600_;
}
else
{
if (v___y_3614_ == 0)
{
if (v___y_3615_ == 0)
{
lean_object* v_searchFuel_3621_; lean_object* v___x_3622_; lean_object* v___x_3623_; 
v_searchFuel_3621_ = lean_ctor_get(v_config_3575_, 0);
v___x_3622_ = l_Lean_LocalDecl_fvarId(v_val_3607_);
lean_dec(v_val_3607_);
lean_inc(v_searchFuel_3621_);
lean_inc(v_mvarId_3576_);
v___x_3623_ = l_Lean_Meta_elimEmptyInductive(v_mvarId_3576_, v___x_3622_, v_searchFuel_3621_, v___y_3616_, v___y_3617_, v___y_3618_, v___y_3619_);
if (lean_ptr_tag(v___x_3623_) == 0)
{
lean_object* v_a_3624_; uint8_t v___x_3625_; 
v_a_3624_ = lean_ctor_get(v___x_3623_, 0);
lean_inc(v_a_3624_);
lean_dec_ref_known(v___x_3623_, 1);
v___x_3625_ = lean_unbox(v_a_3624_);
lean_dec(v_a_3624_);
if (v___x_3625_ == 0)
{
lean_del_object(v___x_3609_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_3601_ = v___x_3612_;
goto v___jp_3600_;
}
else
{
lean_object* v___x_3626_; lean_object* v___x_3628_; 
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v___x_3626_ = lean_box(v___x_3586_);
if (v_isShared_3610_ == 0)
{
lean_ctor_set(v___x_3609_, 0, v___x_3626_);
v___x_3628_ = v___x_3609_;
goto v_reusejp_3627_;
}
else
{
lean_object* v_reuseFailAlloc_3631_; 
v_reuseFailAlloc_3631_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3631_, 0, v___x_3626_);
v___x_3628_ = v_reuseFailAlloc_3631_;
goto v_reusejp_3627_;
}
v_reusejp_3627_:
{
lean_object* v___x_3629_; lean_object* v___x_3630_; 
v___x_3629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3629_, 0, v___x_3628_);
lean_ctor_set(v___x_3629_, 1, v___x_3611_);
v___x_3630_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3630_, 0, v___x_3629_);
v_a_3593_ = v___x_3630_;
goto v___jp_3592_;
}
}
}
else
{
lean_object* v_a_3632_; lean_object* v___x_3634_; uint8_t v_isShared_3635_; uint8_t v_isSharedCheck_3639_; 
lean_del_object(v___x_3609_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
lean_dec(v_mvarId_3576_);
lean_dec_ref(v_config_3575_);
v_a_3632_ = lean_ctor_get(v___x_3623_, 0);
v_isSharedCheck_3639_ = !lean_is_exclusive(v___x_3623_);
if (v_isSharedCheck_3639_ == 0)
{
v___x_3634_ = v___x_3623_;
v_isShared_3635_ = v_isSharedCheck_3639_;
goto v_resetjp_3633_;
}
else
{
lean_inc(v_a_3632_);
lean_dec(v___x_3623_);
v___x_3634_ = lean_box(0);
v_isShared_3635_ = v_isSharedCheck_3639_;
goto v_resetjp_3633_;
}
v_resetjp_3633_:
{
lean_object* v___x_3637_; 
if (v_isShared_3635_ == 0)
{
v___x_3637_ = v___x_3634_;
goto v_reusejp_3636_;
}
else
{
lean_object* v_reuseFailAlloc_3638_; 
v_reuseFailAlloc_3638_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3638_, 0, v_a_3632_);
v___x_3637_ = v_reuseFailAlloc_3638_;
goto v_reusejp_3636_;
}
v_reusejp_3636_:
{
return v___x_3637_;
}
}
}
}
else
{
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_3601_ = v___x_3612_;
goto v___jp_3600_;
}
}
else
{
lean_del_object(v___x_3609_);
lean_dec(v_val_3607_);
lean_del_object(v___x_3590_);
lean_dec(v_snd_3588_);
v_a_3601_ = v___x_3612_;
goto v___jp_3600_;
}
}
}
}
}
else
{
lean_del_object(v___x_3590_);
v_a_3601_ = v_snd_3588_;
goto v___jp_3600_;
}
v___jp_3592_:
{
lean_object* v___x_3594_; lean_object* v___x_3596_; 
v___x_3594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3594_, 0, v_a_3593_);
if (v_isShared_3591_ == 0)
{
lean_ctor_set(v___x_3590_, 0, v___x_3594_);
v___x_3596_ = v___x_3590_;
goto v_reusejp_3595_;
}
else
{
lean_object* v_reuseFailAlloc_3598_; 
v_reuseFailAlloc_3598_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3598_, 0, v___x_3594_);
lean_ctor_set(v_reuseFailAlloc_3598_, 1, v_snd_3588_);
v___x_3596_ = v_reuseFailAlloc_3598_;
goto v_reusejp_3595_;
}
v_reusejp_3595_:
{
lean_object* v___x_3597_; 
v___x_3597_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3597_, 0, v___x_3596_);
return v___x_3597_;
}
}
v___jp_3600_:
{
lean_object* v___x_3602_; size_t v___x_3603_; size_t v___x_3604_; 
v___x_3602_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3602_, 0, v___x_3599_);
lean_ctor_set(v___x_3602_, 1, v_a_3601_);
v___x_3603_ = ((size_t)1ULL);
v___x_3604_ = lean_usize_add(v_i_3579_, v___x_3603_);
v_i_3579_ = v___x_3604_;
v_b_3580_ = v___x_3602_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___boxed(lean_object* v_config_4235_, lean_object* v_mvarId_4236_, lean_object* v_as_4237_, lean_object* v_sz_4238_, lean_object* v_i_4239_, lean_object* v_b_4240_, lean_object* v___y_4241_, lean_object* v___y_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_){
_start:
{
size_t v_sz_boxed_4246_; size_t v_i_boxed_4247_; lean_object* v_res_4248_; 
v_sz_boxed_4246_ = lean_unbox_usize(v_sz_4238_);
lean_dec(v_sz_4238_);
v_i_boxed_4247_ = lean_unbox_usize(v_i_4239_);
lean_dec(v_i_4239_);
v_res_4248_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7(v_config_4235_, v_mvarId_4236_, v_as_4237_, v_sz_boxed_4246_, v_i_boxed_4247_, v_b_4240_, v___y_4241_, v___y_4242_, v___y_4243_, v___y_4244_);
lean_dec(v___y_4244_);
lean_dec_ref(v___y_4243_);
lean_dec(v___y_4242_);
lean_dec_ref(v___y_4241_);
lean_dec_ref(v_as_4237_);
return v_res_4248_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5(lean_object* v_config_4249_, lean_object* v_mvarId_4250_, lean_object* v_as_4251_, size_t v_sz_4252_, size_t v_i_4253_, lean_object* v_b_4254_, lean_object* v___y_4255_, lean_object* v___y_4256_, lean_object* v___y_4257_, lean_object* v___y_4258_){
_start:
{
uint8_t v___x_4260_; 
v___x_4260_ = lean_usize_dec_lt(v_i_4253_, v_sz_4252_);
if (v___x_4260_ == 0)
{
lean_object* v___x_4261_; 
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v___x_4261_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4261_, 0, v_b_4254_);
return v___x_4261_;
}
else
{
lean_object* v_snd_4262_; lean_object* v___x_4264_; uint8_t v_isShared_4265_; uint8_t v_isSharedCheck_4907_; 
v_snd_4262_ = lean_ctor_get(v_b_4254_, 1);
v_isSharedCheck_4907_ = !lean_is_exclusive(v_b_4254_);
if (v_isSharedCheck_4907_ == 0)
{
lean_object* v_unused_4908_; 
v_unused_4908_ = lean_ctor_get(v_b_4254_, 0);
lean_dec(v_unused_4908_);
v___x_4264_ = v_b_4254_;
v_isShared_4265_ = v_isSharedCheck_4907_;
goto v_resetjp_4263_;
}
else
{
lean_inc(v_snd_4262_);
lean_dec(v_b_4254_);
v___x_4264_ = lean_box(0);
v_isShared_4265_ = v_isSharedCheck_4907_;
goto v_resetjp_4263_;
}
v_resetjp_4263_:
{
lean_object* v_a_4267_; lean_object* v___x_4273_; lean_object* v_a_4275_; lean_object* v_a_4280_; 
v___x_4273_ = lean_box(0);
v_a_4280_ = lean_array_uget(v_as_4251_, v_i_4253_);
if (!lean_is_scalar(v_a_4280_))
{
lean_object* v_val_4281_; lean_object* v___x_4283_; uint8_t v_isShared_4284_; uint8_t v_isSharedCheck_4906_; 
v_val_4281_ = lean_ctor_get(v_a_4280_, 0);
v_isSharedCheck_4906_ = !lean_is_exclusive(v_a_4280_);
if (v_isSharedCheck_4906_ == 0)
{
v___x_4283_ = v_a_4280_;
v_isShared_4284_ = v_isSharedCheck_4906_;
goto v_resetjp_4282_;
}
else
{
lean_inc(v_val_4281_);
lean_dec(v_a_4280_);
v___x_4283_ = lean_box(0);
v_isShared_4284_ = v_isSharedCheck_4906_;
goto v_resetjp_4282_;
}
v_resetjp_4282_:
{
lean_object* v___x_4285_; lean_object* v___x_4286_; uint8_t v___y_4288_; uint8_t v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4291_; lean_object* v___y_4292_; lean_object* v___y_4293_; uint8_t v___x_4314_; 
v___x_4285_ = lean_box(0);
v___x_4286_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7___closed__0));
v___x_4314_ = l_Lean_LocalDecl_isImplementationDetail(v_val_4281_);
if (v___x_4314_ == 0)
{
lean_object* v___x_4315_; uint8_t v___y_4317_; uint8_t v___y_4318_; lean_object* v___y_4319_; lean_object* v___y_4320_; lean_object* v___y_4321_; lean_object* v___y_4322_; uint8_t v___y_4341_; uint8_t v___y_4342_; lean_object* v___y_4343_; lean_object* v___y_4344_; lean_object* v___y_4345_; lean_object* v___y_4346_; lean_object* v_a_4347_; uint8_t v___y_4353_; lean_object* v___y_4354_; lean_object* v___y_4355_; uint8_t v___y_4356_; lean_object* v___y_4357_; lean_object* v___y_4358_; lean_object* v___y_4359_; lean_object* v___y_4360_; lean_object* v___y_4361_; uint8_t v___y_4391_; uint8_t v___y_4392_; lean_object* v___y_4393_; lean_object* v___y_4394_; lean_object* v___y_4395_; lean_object* v___y_4396_; lean_object* v___y_4397_; lean_object* v___y_4398_; uint8_t v___y_4412_; uint8_t v_isHEq_4413_; lean_object* v___y_4414_; lean_object* v___y_4415_; lean_object* v___y_4416_; lean_object* v___y_4417_; uint8_t v_isEq_4455_; lean_object* v___y_4456_; lean_object* v___y_4457_; lean_object* v___y_4458_; lean_object* v___y_4459_; lean_object* v___y_4590_; lean_object* v___y_4591_; lean_object* v___y_4592_; lean_object* v___y_4593_; lean_object* v___y_4700_; lean_object* v___y_4701_; lean_object* v___y_4702_; lean_object* v___y_4703_; lean_object* v___x_4836_; 
v___x_4315_ = l_Lean_LocalDecl_type(v_val_4281_);
lean_inc_ref(v___x_4315_);
v___x_4836_ = l_Lean_Meta_matchNot_x3f(v___x_4315_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
if (lean_ptr_tag(v___x_4836_) == 0)
{
lean_object* v_a_4837_; 
v_a_4837_ = lean_ctor_get(v___x_4836_, 0);
lean_inc(v_a_4837_);
lean_dec_ref_known(v___x_4836_, 1);
if (lean_obj_tag(v_a_4837_) == 1)
{
lean_object* v_val_4838_; lean_object* v___x_4840_; uint8_t v_isShared_4841_; uint8_t v_isSharedCheck_4897_; 
v_val_4838_ = lean_ctor_get(v_a_4837_, 0);
v_isSharedCheck_4897_ = !lean_is_exclusive(v_a_4837_);
if (v_isSharedCheck_4897_ == 0)
{
v___x_4840_ = v_a_4837_;
v_isShared_4841_ = v_isSharedCheck_4897_;
goto v_resetjp_4839_;
}
else
{
lean_inc(v_val_4838_);
lean_dec(v_a_4837_);
v___x_4840_ = lean_box(0);
v_isShared_4841_ = v_isSharedCheck_4897_;
goto v_resetjp_4839_;
}
v_resetjp_4839_:
{
lean_object* v___x_4842_; 
v___x_4842_ = l_Lean_Meta_findLocalDeclWithType_x3f(v_val_4838_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
if (lean_ptr_tag(v___x_4842_) == 0)
{
lean_object* v_a_4843_; 
v_a_4843_ = lean_ctor_get(v___x_4842_, 0);
lean_inc(v_a_4843_);
lean_dec_ref_known(v___x_4842_, 1);
if (lean_obj_tag(v_a_4843_) == 1)
{
lean_object* v_val_4844_; lean_object* v___x_4846_; uint8_t v_isShared_4847_; uint8_t v_isSharedCheck_4888_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec_ref(v_config_4249_);
v_val_4844_ = lean_ctor_get(v_a_4843_, 0);
v_isSharedCheck_4888_ = !lean_is_exclusive(v_a_4843_);
if (v_isSharedCheck_4888_ == 0)
{
v___x_4846_ = v_a_4843_;
v_isShared_4847_ = v_isSharedCheck_4888_;
goto v_resetjp_4845_;
}
else
{
lean_inc(v_val_4844_);
lean_dec(v_a_4843_);
v___x_4846_ = lean_box(0);
v_isShared_4847_ = v_isSharedCheck_4888_;
goto v_resetjp_4845_;
}
v_resetjp_4845_:
{
lean_object* v___x_4848_; 
lean_inc(v_mvarId_4250_);
v___x_4848_ = l_Lean_MVarId_getType(v_mvarId_4250_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
if (lean_ptr_tag(v___x_4848_) == 0)
{
lean_object* v_a_4849_; lean_object* v___x_4850_; lean_object* v___x_4851_; lean_object* v___x_4852_; lean_object* v___x_4853_; 
v_a_4849_ = lean_ctor_get(v___x_4848_, 0);
lean_inc(v_a_4849_);
lean_dec_ref_known(v___x_4848_, 1);
v___x_4850_ = l_Lean_LocalDecl_toExpr(v_val_4281_);
v___x_4851_ = l_Lean_mkFVar(v_val_4844_);
v___x_4852_ = l_Lean_Expr_app___override(v___x_4850_, v___x_4851_);
v___x_4853_ = l_Lean_Meta_mkFalseElim(v_a_4849_, v___x_4852_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
if (lean_ptr_tag(v___x_4853_) == 0)
{
lean_object* v_a_4854_; lean_object* v___x_4855_; 
v_a_4854_ = lean_ctor_get(v___x_4853_, 0);
lean_inc(v_a_4854_);
lean_dec_ref_known(v___x_4853_, 1);
v___x_4855_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_4250_, v_a_4854_, v___y_4256_);
if (lean_ptr_tag(v___x_4855_) == 0)
{
lean_object* v___x_4856_; lean_object* v___x_4858_; 
lean_dec_ref_known(v___x_4855_, 1);
v___x_4856_ = lean_box(v___x_4260_);
if (v_isShared_4847_ == 0)
{
lean_ctor_set(v___x_4846_, 0, v___x_4856_);
v___x_4858_ = v___x_4846_;
goto v_reusejp_4857_;
}
else
{
lean_object* v_reuseFailAlloc_4863_; 
v_reuseFailAlloc_4863_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4863_, 0, v___x_4856_);
v___x_4858_ = v_reuseFailAlloc_4863_;
goto v_reusejp_4857_;
}
v_reusejp_4857_:
{
lean_object* v___x_4859_; lean_object* v___x_4861_; 
v___x_4859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4859_, 0, v___x_4858_);
lean_ctor_set(v___x_4859_, 1, v___x_4285_);
if (v_isShared_4841_ == 0)
{
lean_ctor_set_tag(v___x_4840_, 0);
lean_ctor_set(v___x_4840_, 0, v___x_4859_);
v___x_4861_ = v___x_4840_;
goto v_reusejp_4860_;
}
else
{
lean_object* v_reuseFailAlloc_4862_; 
v_reuseFailAlloc_4862_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4862_, 0, v___x_4859_);
v___x_4861_ = v_reuseFailAlloc_4862_;
goto v_reusejp_4860_;
}
v_reusejp_4860_:
{
v_a_4267_ = v___x_4861_;
goto v___jp_4266_;
}
}
}
else
{
lean_object* v_a_4864_; lean_object* v___x_4866_; uint8_t v_isShared_4867_; uint8_t v_isSharedCheck_4871_; 
lean_del_object(v___x_4846_);
lean_del_object(v___x_4840_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4864_ = lean_ctor_get(v___x_4855_, 0);
v_isSharedCheck_4871_ = !lean_is_exclusive(v___x_4855_);
if (v_isSharedCheck_4871_ == 0)
{
v___x_4866_ = v___x_4855_;
v_isShared_4867_ = v_isSharedCheck_4871_;
goto v_resetjp_4865_;
}
else
{
lean_inc(v_a_4864_);
lean_dec(v___x_4855_);
v___x_4866_ = lean_box(0);
v_isShared_4867_ = v_isSharedCheck_4871_;
goto v_resetjp_4865_;
}
v_resetjp_4865_:
{
lean_object* v___x_4869_; 
if (v_isShared_4867_ == 0)
{
v___x_4869_ = v___x_4866_;
goto v_reusejp_4868_;
}
else
{
lean_object* v_reuseFailAlloc_4870_; 
v_reuseFailAlloc_4870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4870_, 0, v_a_4864_);
v___x_4869_ = v_reuseFailAlloc_4870_;
goto v_reusejp_4868_;
}
v_reusejp_4868_:
{
return v___x_4869_;
}
}
}
}
else
{
lean_object* v_a_4872_; lean_object* v___x_4874_; uint8_t v_isShared_4875_; uint8_t v_isSharedCheck_4879_; 
lean_del_object(v___x_4846_);
lean_del_object(v___x_4840_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4872_ = lean_ctor_get(v___x_4853_, 0);
v_isSharedCheck_4879_ = !lean_is_exclusive(v___x_4853_);
if (v_isSharedCheck_4879_ == 0)
{
v___x_4874_ = v___x_4853_;
v_isShared_4875_ = v_isSharedCheck_4879_;
goto v_resetjp_4873_;
}
else
{
lean_inc(v_a_4872_);
lean_dec(v___x_4853_);
v___x_4874_ = lean_box(0);
v_isShared_4875_ = v_isSharedCheck_4879_;
goto v_resetjp_4873_;
}
v_resetjp_4873_:
{
lean_object* v___x_4877_; 
if (v_isShared_4875_ == 0)
{
v___x_4877_ = v___x_4874_;
goto v_reusejp_4876_;
}
else
{
lean_object* v_reuseFailAlloc_4878_; 
v_reuseFailAlloc_4878_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4878_, 0, v_a_4872_);
v___x_4877_ = v_reuseFailAlloc_4878_;
goto v_reusejp_4876_;
}
v_reusejp_4876_:
{
return v___x_4877_;
}
}
}
}
else
{
lean_object* v_a_4880_; lean_object* v___x_4882_; uint8_t v_isShared_4883_; uint8_t v_isSharedCheck_4887_; 
lean_del_object(v___x_4846_);
lean_dec(v_val_4844_);
lean_del_object(v___x_4840_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4880_ = lean_ctor_get(v___x_4848_, 0);
v_isSharedCheck_4887_ = !lean_is_exclusive(v___x_4848_);
if (v_isSharedCheck_4887_ == 0)
{
v___x_4882_ = v___x_4848_;
v_isShared_4883_ = v_isSharedCheck_4887_;
goto v_resetjp_4881_;
}
else
{
lean_inc(v_a_4880_);
lean_dec(v___x_4848_);
v___x_4882_ = lean_box(0);
v_isShared_4883_ = v_isSharedCheck_4887_;
goto v_resetjp_4881_;
}
v_resetjp_4881_:
{
lean_object* v___x_4885_; 
if (v_isShared_4883_ == 0)
{
v___x_4885_ = v___x_4882_;
goto v_reusejp_4884_;
}
else
{
lean_object* v_reuseFailAlloc_4886_; 
v_reuseFailAlloc_4886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4886_, 0, v_a_4880_);
v___x_4885_ = v_reuseFailAlloc_4886_;
goto v_reusejp_4884_;
}
v_reusejp_4884_:
{
return v___x_4885_;
}
}
}
}
}
else
{
lean_dec(v_a_4843_);
lean_del_object(v___x_4840_);
v___y_4700_ = v___y_4255_;
v___y_4701_ = v___y_4256_;
v___y_4702_ = v___y_4257_;
v___y_4703_ = v___y_4258_;
goto v___jp_4699_;
}
}
else
{
lean_object* v_a_4889_; lean_object* v___x_4891_; uint8_t v_isShared_4892_; uint8_t v_isSharedCheck_4896_; 
lean_del_object(v___x_4840_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4889_ = lean_ctor_get(v___x_4842_, 0);
v_isSharedCheck_4896_ = !lean_is_exclusive(v___x_4842_);
if (v_isSharedCheck_4896_ == 0)
{
v___x_4891_ = v___x_4842_;
v_isShared_4892_ = v_isSharedCheck_4896_;
goto v_resetjp_4890_;
}
else
{
lean_inc(v_a_4889_);
lean_dec(v___x_4842_);
v___x_4891_ = lean_box(0);
v_isShared_4892_ = v_isSharedCheck_4896_;
goto v_resetjp_4890_;
}
v_resetjp_4890_:
{
lean_object* v___x_4894_; 
if (v_isShared_4892_ == 0)
{
v___x_4894_ = v___x_4891_;
goto v_reusejp_4893_;
}
else
{
lean_object* v_reuseFailAlloc_4895_; 
v_reuseFailAlloc_4895_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4895_, 0, v_a_4889_);
v___x_4894_ = v_reuseFailAlloc_4895_;
goto v_reusejp_4893_;
}
v_reusejp_4893_:
{
return v___x_4894_;
}
}
}
}
}
else
{
lean_dec(v_a_4837_);
v___y_4700_ = v___y_4255_;
v___y_4701_ = v___y_4256_;
v___y_4702_ = v___y_4257_;
v___y_4703_ = v___y_4258_;
goto v___jp_4699_;
}
}
else
{
lean_object* v_a_4898_; lean_object* v___x_4900_; uint8_t v_isShared_4901_; uint8_t v_isSharedCheck_4905_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4898_ = lean_ctor_get(v___x_4836_, 0);
v_isSharedCheck_4905_ = !lean_is_exclusive(v___x_4836_);
if (v_isSharedCheck_4905_ == 0)
{
v___x_4900_ = v___x_4836_;
v_isShared_4901_ = v_isSharedCheck_4905_;
goto v_resetjp_4899_;
}
else
{
lean_inc(v_a_4898_);
lean_dec(v___x_4836_);
v___x_4900_ = lean_box(0);
v_isShared_4901_ = v_isSharedCheck_4905_;
goto v_resetjp_4899_;
}
v_resetjp_4899_:
{
lean_object* v___x_4903_; 
if (v_isShared_4901_ == 0)
{
v___x_4903_ = v___x_4900_;
goto v_reusejp_4902_;
}
else
{
lean_object* v_reuseFailAlloc_4904_; 
v_reuseFailAlloc_4904_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4904_, 0, v_a_4898_);
v___x_4903_ = v_reuseFailAlloc_4904_;
goto v_reusejp_4902_;
}
v_reusejp_4902_:
{
return v___x_4903_;
}
}
}
v___jp_4316_:
{
uint8_t v_genDiseq_4323_; 
v_genDiseq_4323_ = lean_ctor_get_uint8(v_config_4249_, sizeof(void*)*1 + 2);
if (v_genDiseq_4323_ == 0)
{
lean_dec_ref(v___x_4315_);
v___y_4288_ = v___y_4317_;
v___y_4289_ = v___y_4318_;
v___y_4290_ = v___y_4319_;
v___y_4291_ = v___y_4320_;
v___y_4292_ = v___y_4321_;
v___y_4293_ = v___y_4322_;
goto v___jp_4287_;
}
else
{
uint8_t v___x_4324_; 
v___x_4324_ = l_Lean_Meta_Simp_isEqnThmHypothesis(v___x_4315_);
lean_dec_ref(v___x_4315_);
if (v___x_4324_ == 0)
{
v___y_4288_ = v___y_4317_;
v___y_4289_ = v___y_4318_;
v___y_4290_ = v___y_4319_;
v___y_4291_ = v___y_4320_;
v___y_4292_ = v___y_4321_;
v___y_4293_ = v___y_4322_;
goto v___jp_4287_;
}
else
{
lean_object* v___x_4325_; 
lean_inc(v_val_4281_);
lean_inc(v_mvarId_4250_);
v___x_4325_ = l_Lean_Meta_processGenDiseq(v_mvarId_4250_, v_val_4281_, v___y_4319_, v___y_4320_, v___y_4321_, v___y_4322_);
if (lean_ptr_tag(v___x_4325_) == 0)
{
lean_object* v_a_4326_; uint8_t v___x_4327_; 
v_a_4326_ = lean_ctor_get(v___x_4325_, 0);
lean_inc(v_a_4326_);
lean_dec_ref_known(v___x_4325_, 1);
v___x_4327_ = lean_unbox(v_a_4326_);
lean_dec(v_a_4326_);
if (v___x_4327_ == 0)
{
v___y_4288_ = v___y_4317_;
v___y_4289_ = v___y_4318_;
v___y_4290_ = v___y_4319_;
v___y_4291_ = v___y_4320_;
v___y_4292_ = v___y_4321_;
v___y_4293_ = v___y_4322_;
goto v___jp_4287_;
}
else
{
lean_object* v___x_4328_; lean_object* v___x_4329_; lean_object* v___x_4330_; lean_object* v___x_4331_; 
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v___x_4328_ = lean_box(v___x_4260_);
v___x_4329_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4329_, 0, v___x_4328_);
v___x_4330_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4330_, 0, v___x_4329_);
lean_ctor_set(v___x_4330_, 1, v___x_4285_);
v___x_4331_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4331_, 0, v___x_4330_);
v_a_4267_ = v___x_4331_;
goto v___jp_4266_;
}
}
else
{
lean_object* v_a_4332_; lean_object* v___x_4334_; uint8_t v_isShared_4335_; uint8_t v_isSharedCheck_4339_; 
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4332_ = lean_ctor_get(v___x_4325_, 0);
v_isSharedCheck_4339_ = !lean_is_exclusive(v___x_4325_);
if (v_isSharedCheck_4339_ == 0)
{
v___x_4334_ = v___x_4325_;
v_isShared_4335_ = v_isSharedCheck_4339_;
goto v_resetjp_4333_;
}
else
{
lean_inc(v_a_4332_);
lean_dec(v___x_4325_);
v___x_4334_ = lean_box(0);
v_isShared_4335_ = v_isSharedCheck_4339_;
goto v_resetjp_4333_;
}
v_resetjp_4333_:
{
lean_object* v___x_4337_; 
if (v_isShared_4335_ == 0)
{
v___x_4337_ = v___x_4334_;
goto v_reusejp_4336_;
}
else
{
lean_object* v_reuseFailAlloc_4338_; 
v_reuseFailAlloc_4338_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4338_, 0, v_a_4332_);
v___x_4337_ = v_reuseFailAlloc_4338_;
goto v_reusejp_4336_;
}
v_reusejp_4336_:
{
return v___x_4337_;
}
}
}
}
}
}
v___jp_4340_:
{
uint8_t v___x_4348_; 
v___x_4348_ = l_Lean_Exception_isInterrupt(v_a_4347_);
if (v___x_4348_ == 0)
{
uint8_t v___x_4349_; 
lean_inc_ref(v_a_4347_);
v___x_4349_ = l_Lean_Exception_isRuntime(v_a_4347_);
if (v___x_4349_ == 0)
{
lean_dec_ref(v_a_4347_);
v___y_4317_ = v___y_4341_;
v___y_4318_ = v___y_4342_;
v___y_4319_ = v___y_4346_;
v___y_4320_ = v___y_4345_;
v___y_4321_ = v___y_4343_;
v___y_4322_ = v___y_4344_;
goto v___jp_4316_;
}
else
{
lean_object* v___x_4350_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v___x_4350_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4350_, 0, v_a_4347_);
return v___x_4350_;
}
}
else
{
lean_object* v___x_4351_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v___x_4351_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4351_, 0, v_a_4347_);
return v___x_4351_;
}
}
v___jp_4352_:
{
lean_object* v___x_4362_; lean_object* v___x_4363_; lean_object* v___x_4364_; 
v___x_4362_ = lean_array_push(v___y_4361_, v___y_4355_);
lean_inc_ref(v___y_4354_);
v___x_4363_ = l_Lean_mkAppN(v___y_4354_, v___x_4362_);
lean_dec_ref(v___x_4362_);
lean_inc(v_mvarId_4250_);
v___x_4364_ = l_Lean_MVarId_getType(v_mvarId_4250_, v___y_4360_, v___y_4359_, v___y_4357_, v___y_4358_);
if (lean_ptr_tag(v___x_4364_) == 0)
{
lean_object* v_a_4365_; lean_object* v___x_4366_; lean_object* v___x_4367_; 
v_a_4365_ = lean_ctor_get(v___x_4364_, 0);
lean_inc(v_a_4365_);
lean_dec_ref_known(v___x_4364_, 1);
lean_inc(v_val_4281_);
v___x_4366_ = l_Lean_LocalDecl_toExpr(v_val_4281_);
v___x_4367_ = l_Lean_Meta_mkAbsurd(v_a_4365_, v___x_4366_, v___x_4363_, v___y_4360_, v___y_4359_, v___y_4357_, v___y_4358_);
if (lean_ptr_tag(v___x_4367_) == 0)
{
lean_object* v_a_4368_; lean_object* v___x_4370_; uint8_t v_isShared_4371_; uint8_t v_isSharedCheck_4387_; 
v_a_4368_ = lean_ctor_get(v___x_4367_, 0);
v_isSharedCheck_4387_ = !lean_is_exclusive(v___x_4367_);
if (v_isSharedCheck_4387_ == 0)
{
v___x_4370_ = v___x_4367_;
v_isShared_4371_ = v_isSharedCheck_4387_;
goto v_resetjp_4369_;
}
else
{
lean_inc(v_a_4368_);
lean_dec(v___x_4367_);
v___x_4370_ = lean_box(0);
v_isShared_4371_ = v_isSharedCheck_4387_;
goto v_resetjp_4369_;
}
v_resetjp_4369_:
{
lean_object* v___x_4372_; 
lean_inc(v_mvarId_4250_);
v___x_4372_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_4250_, v_a_4368_, v___y_4359_);
if (lean_ptr_tag(v___x_4372_) == 0)
{
lean_object* v___x_4374_; uint8_t v_isShared_4375_; uint8_t v_isSharedCheck_4384_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_isSharedCheck_4384_ = !lean_is_exclusive(v___x_4372_);
if (v_isSharedCheck_4384_ == 0)
{
lean_object* v_unused_4385_; 
v_unused_4385_ = lean_ctor_get(v___x_4372_, 0);
lean_dec(v_unused_4385_);
v___x_4374_ = v___x_4372_;
v_isShared_4375_ = v_isSharedCheck_4384_;
goto v_resetjp_4373_;
}
else
{
lean_dec(v___x_4372_);
v___x_4374_ = lean_box(0);
v_isShared_4375_ = v_isSharedCheck_4384_;
goto v_resetjp_4373_;
}
v_resetjp_4373_:
{
lean_object* v___x_4376_; lean_object* v___x_4378_; 
v___x_4376_ = lean_box(v___x_4260_);
if (v_isShared_4375_ == 0)
{
lean_ctor_set_tag(v___x_4374_, 1);
lean_ctor_set(v___x_4374_, 0, v___x_4376_);
v___x_4378_ = v___x_4374_;
goto v_reusejp_4377_;
}
else
{
lean_object* v_reuseFailAlloc_4383_; 
v_reuseFailAlloc_4383_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4383_, 0, v___x_4376_);
v___x_4378_ = v_reuseFailAlloc_4383_;
goto v_reusejp_4377_;
}
v_reusejp_4377_:
{
lean_object* v___x_4379_; lean_object* v___x_4381_; 
v___x_4379_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4379_, 0, v___x_4378_);
lean_ctor_set(v___x_4379_, 1, v___x_4285_);
if (v_isShared_4371_ == 0)
{
lean_ctor_set(v___x_4370_, 0, v___x_4379_);
v___x_4381_ = v___x_4370_;
goto v_reusejp_4380_;
}
else
{
lean_object* v_reuseFailAlloc_4382_; 
v_reuseFailAlloc_4382_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4382_, 0, v___x_4379_);
v___x_4381_ = v_reuseFailAlloc_4382_;
goto v_reusejp_4380_;
}
v_reusejp_4380_:
{
v_a_4267_ = v___x_4381_;
goto v___jp_4266_;
}
}
}
}
else
{
lean_object* v_a_4386_; 
lean_del_object(v___x_4370_);
v_a_4386_ = lean_ctor_get(v___x_4372_, 0);
lean_inc(v_a_4386_);
lean_dec_ref_known(v___x_4372_, 1);
v___y_4341_ = v___y_4353_;
v___y_4342_ = v___y_4356_;
v___y_4343_ = v___y_4357_;
v___y_4344_ = v___y_4358_;
v___y_4345_ = v___y_4359_;
v___y_4346_ = v___y_4360_;
v_a_4347_ = v_a_4386_;
goto v___jp_4340_;
}
}
}
else
{
lean_object* v_a_4388_; 
v_a_4388_ = lean_ctor_get(v___x_4367_, 0);
lean_inc(v_a_4388_);
lean_dec_ref_known(v___x_4367_, 1);
v___y_4341_ = v___y_4353_;
v___y_4342_ = v___y_4356_;
v___y_4343_ = v___y_4357_;
v___y_4344_ = v___y_4358_;
v___y_4345_ = v___y_4359_;
v___y_4346_ = v___y_4360_;
v_a_4347_ = v_a_4388_;
goto v___jp_4340_;
}
}
else
{
lean_object* v_a_4389_; 
lean_dec_ref(v___x_4363_);
v_a_4389_ = lean_ctor_get(v___x_4364_, 0);
lean_inc(v_a_4389_);
lean_dec_ref_known(v___x_4364_, 1);
v___y_4341_ = v___y_4353_;
v___y_4342_ = v___y_4356_;
v___y_4343_ = v___y_4357_;
v___y_4344_ = v___y_4358_;
v___y_4345_ = v___y_4359_;
v___y_4346_ = v___y_4360_;
v_a_4347_ = v_a_4389_;
goto v___jp_4340_;
}
}
v___jp_4390_:
{
if (lean_ptr_tag(v___y_4398_) == 0)
{
lean_object* v_a_4399_; lean_object* v___x_4400_; uint8_t v___x_4401_; 
v_a_4399_ = lean_ctor_get(v___y_4398_, 0);
lean_inc(v_a_4399_);
lean_dec_ref_known(v___y_4398_, 1);
v___x_4400_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__3));
v___x_4401_ = l_Lean_Expr_isConstOf(v_a_4399_, v___x_4400_);
lean_dec(v_a_4399_);
if (v___x_4401_ == 0)
{
lean_dec_ref(v___y_4393_);
v___y_4317_ = v___y_4391_;
v___y_4318_ = v___y_4392_;
v___y_4319_ = v___y_4397_;
v___y_4320_ = v___y_4396_;
v___y_4321_ = v___y_4394_;
v___y_4322_ = v___y_4395_;
goto v___jp_4316_;
}
else
{
lean_object* v___x_4402_; 
lean_inc_ref(v___y_4393_);
v___x_4402_ = l_Lean_Meta_mkEqRefl(v___y_4393_, v___y_4397_, v___y_4396_, v___y_4394_, v___y_4395_);
if (lean_ptr_tag(v___x_4402_) == 0)
{
lean_object* v_a_4403_; lean_object* v___x_4404_; uint8_t v___x_4405_; 
v_a_4403_ = lean_ctor_get(v___x_4402_, 0);
lean_inc(v_a_4403_);
lean_dec_ref_known(v___x_4402_, 1);
v___x_4404_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__6);
v___x_4405_ = l_Lean_Expr_isApp(v___y_4393_);
if (v___x_4405_ == 0)
{
lean_object* v___x_4406_; 
lean_dec_ref(v___y_4393_);
v___x_4406_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3_spec__7___closed__7));
v___y_4353_ = v___y_4391_;
v___y_4354_ = v___x_4404_;
v___y_4355_ = v_a_4403_;
v___y_4356_ = v___y_4392_;
v___y_4357_ = v___y_4394_;
v___y_4358_ = v___y_4395_;
v___y_4359_ = v___y_4396_;
v___y_4360_ = v___y_4397_;
v___y_4361_ = v___x_4406_;
goto v___jp_4352_;
}
else
{
lean_object* v___x_4407_; lean_object* v___x_4408_; 
v___x_4407_ = l_Lean_Expr_getAppNumArgs(v___y_4393_);
v___x_4408_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4407_, v___y_4393_);
lean_dec_ref(v___y_4393_);
lean_dec(v___x_4407_);
v___y_4353_ = v___y_4391_;
v___y_4354_ = v___x_4404_;
v___y_4355_ = v_a_4403_;
v___y_4356_ = v___y_4392_;
v___y_4357_ = v___y_4394_;
v___y_4358_ = v___y_4395_;
v___y_4359_ = v___y_4396_;
v___y_4360_ = v___y_4397_;
v___y_4361_ = v___x_4408_;
goto v___jp_4352_;
}
}
else
{
lean_object* v_a_4409_; 
lean_dec_ref(v___y_4393_);
v_a_4409_ = lean_ctor_get(v___x_4402_, 0);
lean_inc(v_a_4409_);
lean_dec_ref_known(v___x_4402_, 1);
v___y_4341_ = v___y_4391_;
v___y_4342_ = v___y_4392_;
v___y_4343_ = v___y_4394_;
v___y_4344_ = v___y_4395_;
v___y_4345_ = v___y_4396_;
v___y_4346_ = v___y_4397_;
v_a_4347_ = v_a_4409_;
goto v___jp_4340_;
}
}
}
else
{
lean_object* v_a_4410_; 
lean_dec_ref(v___y_4393_);
v_a_4410_ = lean_ctor_get(v___y_4398_, 0);
lean_inc(v_a_4410_);
lean_dec_ref_known(v___y_4398_, 1);
v___y_4341_ = v___y_4391_;
v___y_4342_ = v___y_4392_;
v___y_4343_ = v___y_4394_;
v___y_4344_ = v___y_4395_;
v___y_4345_ = v___y_4396_;
v___y_4346_ = v___y_4397_;
v_a_4347_ = v_a_4410_;
goto v___jp_4340_;
}
}
v___jp_4411_:
{
uint8_t v_useDecide_4418_; 
v_useDecide_4418_ = lean_ctor_get_uint8(v_config_4249_, sizeof(void*)*1);
if (v_useDecide_4418_ == 0)
{
v___y_4317_ = v___y_4412_;
v___y_4318_ = v_isHEq_4413_;
v___y_4319_ = v___y_4414_;
v___y_4320_ = v___y_4415_;
v___y_4321_ = v___y_4416_;
v___y_4322_ = v___y_4417_;
goto v___jp_4316_;
}
else
{
uint8_t v___x_4419_; 
v___x_4419_ = l_Lean_Expr_hasFVar(v___x_4315_);
if (v___x_4419_ == 0)
{
lean_object* v___x_4420_; 
lean_inc_ref(v___x_4315_);
v___x_4420_ = l_Lean_instantiateMVars___at___00Lean_Meta_mkGenDiseqFalseProof_x3f_spec__2___redArg(v___x_4315_, v___y_4415_);
if (lean_ptr_tag(v___x_4420_) == 0)
{
lean_object* v_a_4421_; uint8_t v___x_4422_; 
v_a_4421_ = lean_ctor_get(v___x_4420_, 0);
lean_inc(v_a_4421_);
lean_dec_ref_known(v___x_4420_, 1);
v___x_4422_ = l_Lean_Expr_hasMVar(v_a_4421_);
if (v___x_4422_ == 0)
{
uint8_t v___x_4423_; 
v___x_4423_ = l_Lean_Expr_hasFVar(v_a_4421_);
lean_dec(v_a_4421_);
if (v___x_4423_ == 0)
{
lean_object* v___x_4424_; 
lean_inc_ref(v___x_4315_);
v___x_4424_ = l_Lean_Meta_mkDecide(v___x_4315_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_);
if (lean_ptr_tag(v___x_4424_) == 0)
{
lean_object* v_a_4425_; lean_object* v___x_4426_; uint8_t v_transparency_4427_; uint8_t v___x_4428_; uint8_t v___x_4429_; 
v_a_4425_ = lean_ctor_get(v___x_4424_, 0);
lean_inc(v_a_4425_);
lean_dec_ref_known(v___x_4424_, 1);
v___x_4426_ = l_Lean_Meta_Context_config(v___y_4414_);
v_transparency_4427_ = lean_ctor_get_uint8(v___x_4426_, 9);
lean_dec_ref(v___x_4426_);
v___x_4428_ = 1;
v___x_4429_ = l_Lean_Meta_instBEqTransparencyMode_beq(v_transparency_4427_, v___x_4428_);
if (v___x_4429_ == 0)
{
lean_object* v_keyedConfig_4430_; uint8_t v_trackZetaDelta_4431_; lean_object* v_zetaDeltaSet_4432_; lean_object* v_lctx_4433_; lean_object* v_localInstances_4434_; lean_object* v_defEqCtx_x3f_4435_; lean_object* v_synthPendingDepth_4436_; lean_object* v_customCanUnfoldPredicate_x3f_4437_; uint8_t v_univApprox_4438_; uint8_t v_inTypeClassResolution_4439_; uint8_t v_cacheInferType_4440_; lean_object* v___x_4441_; lean_object* v___x_4442_; lean_object* v___x_4443_; 
v_keyedConfig_4430_ = lean_ctor_get(v___y_4414_, 0);
v_trackZetaDelta_4431_ = lean_ctor_get_uint8(v___y_4414_, sizeof(void*)*7);
v_zetaDeltaSet_4432_ = lean_ctor_get(v___y_4414_, 1);
v_lctx_4433_ = lean_ctor_get(v___y_4414_, 2);
v_localInstances_4434_ = lean_ctor_get(v___y_4414_, 3);
v_defEqCtx_x3f_4435_ = lean_ctor_get(v___y_4414_, 4);
v_synthPendingDepth_4436_ = lean_ctor_get(v___y_4414_, 5);
v_customCanUnfoldPredicate_x3f_4437_ = lean_ctor_get(v___y_4414_, 6);
v_univApprox_4438_ = lean_ctor_get_uint8(v___y_4414_, sizeof(void*)*7 + 1);
v_inTypeClassResolution_4439_ = lean_ctor_get_uint8(v___y_4414_, sizeof(void*)*7 + 2);
v_cacheInferType_4440_ = lean_ctor_get_uint8(v___y_4414_, sizeof(void*)*7 + 3);
lean_inc_ref(v_keyedConfig_4430_);
v___x_4441_ = l_Lean_Meta_ConfigWithKey_setTransparency(v___x_4428_, v_keyedConfig_4430_);
lean_inc(v_customCanUnfoldPredicate_x3f_4437_);
lean_inc(v_synthPendingDepth_4436_);
lean_inc(v_defEqCtx_x3f_4435_);
lean_inc_ref(v_localInstances_4434_);
lean_inc_ref(v_lctx_4433_);
lean_inc(v_zetaDeltaSet_4432_);
v___x_4442_ = lean_alloc_ctor(0, 7, 4);
lean_ctor_set(v___x_4442_, 0, v___x_4441_);
lean_ctor_set(v___x_4442_, 1, v_zetaDeltaSet_4432_);
lean_ctor_set(v___x_4442_, 2, v_lctx_4433_);
lean_ctor_set(v___x_4442_, 3, v_localInstances_4434_);
lean_ctor_set(v___x_4442_, 4, v_defEqCtx_x3f_4435_);
lean_ctor_set(v___x_4442_, 5, v_synthPendingDepth_4436_);
lean_ctor_set(v___x_4442_, 6, v_customCanUnfoldPredicate_x3f_4437_);
lean_ctor_set_uint8(v___x_4442_, sizeof(void*)*7, v_trackZetaDelta_4431_);
lean_ctor_set_uint8(v___x_4442_, sizeof(void*)*7 + 1, v_univApprox_4438_);
lean_ctor_set_uint8(v___x_4442_, sizeof(void*)*7 + 2, v_inTypeClassResolution_4439_);
lean_ctor_set_uint8(v___x_4442_, sizeof(void*)*7 + 3, v_cacheInferType_4440_);
lean_inc(v_a_4425_);
v___x_4443_ = lean_whnf(v_a_4425_, v___x_4442_, v___y_4415_, v___y_4416_, v___y_4417_);
lean_dec_ref_known(v___x_4442_, 7);
v___y_4391_ = v___y_4412_;
v___y_4392_ = v_isHEq_4413_;
v___y_4393_ = v_a_4425_;
v___y_4394_ = v___y_4416_;
v___y_4395_ = v___y_4417_;
v___y_4396_ = v___y_4415_;
v___y_4397_ = v___y_4414_;
v___y_4398_ = v___x_4443_;
goto v___jp_4390_;
}
else
{
lean_object* v___x_4444_; 
lean_inc(v_a_4425_);
v___x_4444_ = lean_whnf(v_a_4425_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_);
v___y_4391_ = v___y_4412_;
v___y_4392_ = v_isHEq_4413_;
v___y_4393_ = v_a_4425_;
v___y_4394_ = v___y_4416_;
v___y_4395_ = v___y_4417_;
v___y_4396_ = v___y_4415_;
v___y_4397_ = v___y_4414_;
v___y_4398_ = v___x_4444_;
goto v___jp_4390_;
}
}
else
{
lean_object* v_a_4445_; 
v_a_4445_ = lean_ctor_get(v___x_4424_, 0);
lean_inc(v_a_4445_);
lean_dec_ref_known(v___x_4424_, 1);
v___y_4341_ = v___y_4412_;
v___y_4342_ = v_isHEq_4413_;
v___y_4343_ = v___y_4416_;
v___y_4344_ = v___y_4417_;
v___y_4345_ = v___y_4415_;
v___y_4346_ = v___y_4414_;
v_a_4347_ = v_a_4445_;
goto v___jp_4340_;
}
}
else
{
v___y_4317_ = v___y_4412_;
v___y_4318_ = v_isHEq_4413_;
v___y_4319_ = v___y_4414_;
v___y_4320_ = v___y_4415_;
v___y_4321_ = v___y_4416_;
v___y_4322_ = v___y_4417_;
goto v___jp_4316_;
}
}
else
{
lean_dec(v_a_4421_);
v___y_4317_ = v___y_4412_;
v___y_4318_ = v_isHEq_4413_;
v___y_4319_ = v___y_4414_;
v___y_4320_ = v___y_4415_;
v___y_4321_ = v___y_4416_;
v___y_4322_ = v___y_4417_;
goto v___jp_4316_;
}
}
else
{
lean_object* v_a_4446_; lean_object* v___x_4448_; uint8_t v_isShared_4449_; uint8_t v_isSharedCheck_4453_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4446_ = lean_ctor_get(v___x_4420_, 0);
v_isSharedCheck_4453_ = !lean_is_exclusive(v___x_4420_);
if (v_isSharedCheck_4453_ == 0)
{
v___x_4448_ = v___x_4420_;
v_isShared_4449_ = v_isSharedCheck_4453_;
goto v_resetjp_4447_;
}
else
{
lean_inc(v_a_4446_);
lean_dec(v___x_4420_);
v___x_4448_ = lean_box(0);
v_isShared_4449_ = v_isSharedCheck_4453_;
goto v_resetjp_4447_;
}
v_resetjp_4447_:
{
lean_object* v___x_4451_; 
if (v_isShared_4449_ == 0)
{
v___x_4451_ = v___x_4448_;
goto v_reusejp_4450_;
}
else
{
lean_object* v_reuseFailAlloc_4452_; 
v_reuseFailAlloc_4452_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4452_, 0, v_a_4446_);
v___x_4451_ = v_reuseFailAlloc_4452_;
goto v_reusejp_4450_;
}
v_reusejp_4450_:
{
return v___x_4451_;
}
}
}
}
else
{
v___y_4317_ = v___y_4412_;
v___y_4318_ = v_isHEq_4413_;
v___y_4319_ = v___y_4414_;
v___y_4320_ = v___y_4415_;
v___y_4321_ = v___y_4416_;
v___y_4322_ = v___y_4417_;
goto v___jp_4316_;
}
}
}
v___jp_4454_:
{
lean_object* v___x_4460_; 
lean_inc_ref(v___x_4315_);
v___x_4460_ = l_Lean_Meta_matchHEq_x3f(v___x_4315_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
if (lean_ptr_tag(v___x_4460_) == 0)
{
lean_object* v_a_4461_; 
v_a_4461_ = lean_ctor_get(v___x_4460_, 0);
lean_inc(v_a_4461_);
lean_dec_ref_known(v___x_4460_, 1);
if (lean_obj_tag(v_a_4461_) == 1)
{
lean_object* v_val_4462_; lean_object* v_snd_4463_; lean_object* v_snd_4464_; lean_object* v_fst_4465_; lean_object* v_fst_4466_; lean_object* v_fst_4467_; lean_object* v_snd_4468_; lean_object* v___x_4470_; uint8_t v_isShared_4471_; uint8_t v_isSharedCheck_4580_; 
v_val_4462_ = lean_ctor_get(v_a_4461_, 0);
lean_inc(v_val_4462_);
lean_dec_ref_known(v_a_4461_, 1);
v_snd_4463_ = lean_ctor_get(v_val_4462_, 1);
lean_inc(v_snd_4463_);
v_snd_4464_ = lean_ctor_get(v_snd_4463_, 1);
lean_inc(v_snd_4464_);
v_fst_4465_ = lean_ctor_get(v_val_4462_, 0);
lean_inc(v_fst_4465_);
lean_dec(v_val_4462_);
v_fst_4466_ = lean_ctor_get(v_snd_4463_, 0);
lean_inc(v_fst_4466_);
lean_dec(v_snd_4463_);
v_fst_4467_ = lean_ctor_get(v_snd_4464_, 0);
v_snd_4468_ = lean_ctor_get(v_snd_4464_, 1);
v_isSharedCheck_4580_ = !lean_is_exclusive(v_snd_4464_);
if (v_isSharedCheck_4580_ == 0)
{
v___x_4470_ = v_snd_4464_;
v_isShared_4471_ = v_isSharedCheck_4580_;
goto v_resetjp_4469_;
}
else
{
lean_inc(v_snd_4468_);
lean_inc(v_fst_4467_);
lean_dec(v_snd_4464_);
v___x_4470_ = lean_box(0);
v_isShared_4471_ = v_isSharedCheck_4580_;
goto v_resetjp_4469_;
}
v_resetjp_4469_:
{
lean_object* v___x_4472_; 
v___x_4472_ = l_Lean_Meta_matchConstructorApp_x3f(v_fst_4466_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
if (lean_ptr_tag(v___x_4472_) == 0)
{
lean_object* v_a_4473_; 
v_a_4473_ = lean_ctor_get(v___x_4472_, 0);
lean_inc(v_a_4473_);
lean_dec_ref_known(v___x_4472_, 1);
if (lean_obj_tag(v_a_4473_) == 1)
{
lean_object* v_val_4474_; lean_object* v___x_4476_; uint8_t v_isShared_4477_; uint8_t v_isSharedCheck_4571_; 
v_val_4474_ = lean_ctor_get(v_a_4473_, 0);
v_isSharedCheck_4571_ = !lean_is_exclusive(v_a_4473_);
if (v_isSharedCheck_4571_ == 0)
{
v___x_4476_ = v_a_4473_;
v_isShared_4477_ = v_isSharedCheck_4571_;
goto v_resetjp_4475_;
}
else
{
lean_inc(v_val_4474_);
lean_dec(v_a_4473_);
v___x_4476_ = lean_box(0);
v_isShared_4477_ = v_isSharedCheck_4571_;
goto v_resetjp_4475_;
}
v_resetjp_4475_:
{
lean_object* v___x_4478_; 
v___x_4478_ = l_Lean_Meta_matchConstructorApp_x3f(v_snd_4468_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
if (lean_ptr_tag(v___x_4478_) == 0)
{
lean_object* v_a_4479_; 
v_a_4479_ = lean_ctor_get(v___x_4478_, 0);
lean_inc(v_a_4479_);
lean_dec_ref_known(v___x_4478_, 1);
if (lean_obj_tag(v_a_4479_) == 1)
{
lean_object* v_val_4480_; lean_object* v___x_4482_; uint8_t v_isShared_4483_; uint8_t v_isSharedCheck_4562_; 
v_val_4480_ = lean_ctor_get(v_a_4479_, 0);
v_isSharedCheck_4562_ = !lean_is_exclusive(v_a_4479_);
if (v_isSharedCheck_4562_ == 0)
{
v___x_4482_ = v_a_4479_;
v_isShared_4483_ = v_isSharedCheck_4562_;
goto v_resetjp_4481_;
}
else
{
lean_inc(v_val_4480_);
lean_dec(v_a_4479_);
v___x_4482_ = lean_box(0);
v_isShared_4483_ = v_isSharedCheck_4562_;
goto v_resetjp_4481_;
}
v_resetjp_4481_:
{
lean_object* v_toConstantVal_4484_; lean_object* v_induct_4485_; lean_object* v___x_4486_; 
v_toConstantVal_4484_ = lean_ctor_get(v_val_4474_, 0);
lean_inc_ref(v_toConstantVal_4484_);
v_induct_4485_ = lean_ctor_get(v_val_4474_, 1);
lean_inc(v_induct_4485_);
lean_dec(v_val_4474_);
v___x_4486_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_4485_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
if (lean_ptr_tag(v___x_4486_) == 0)
{
lean_object* v_toConstantVal_4487_; lean_object* v_a_4488_; lean_object* v_name_4489_; lean_object* v_name_4490_; uint8_t v___x_4491_; 
v_toConstantVal_4487_ = lean_ctor_get(v_val_4480_, 0);
lean_inc_ref(v_toConstantVal_4487_);
lean_dec(v_val_4480_);
v_a_4488_ = lean_ctor_get(v___x_4486_, 0);
lean_inc(v_a_4488_);
lean_dec_ref_known(v___x_4486_, 1);
v_name_4489_ = lean_ctor_get(v_toConstantVal_4484_, 0);
lean_inc(v_name_4489_);
lean_dec_ref(v_toConstantVal_4484_);
v_name_4490_ = lean_ctor_get(v_toConstantVal_4487_, 0);
lean_inc(v_name_4490_);
lean_dec_ref(v_toConstantVal_4487_);
v___x_4491_ = lean_name_eq(v_name_4489_, v_name_4490_);
lean_dec(v_name_4490_);
lean_dec(v_name_4489_);
if (v___x_4491_ == 0)
{
uint8_t v___x_4492_; 
v___x_4492_ = lean_unbox(v_a_4488_);
lean_dec(v_a_4488_);
if (v___x_4492_ == 0)
{
lean_del_object(v___x_4482_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
lean_dec(v_fst_4467_);
lean_dec(v_fst_4465_);
v___y_4412_ = v_isEq_4455_;
v_isHEq_4413_ = v___x_4260_;
v___y_4414_ = v___y_4456_;
v___y_4415_ = v___y_4457_;
v___y_4416_ = v___y_4458_;
v___y_4417_ = v___y_4459_;
goto v___jp_4411_;
}
else
{
lean_object* v___x_4493_; 
v___x_4493_ = l_Lean_Meta_isExprDefEq(v_fst_4465_, v_fst_4467_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
if (lean_ptr_tag(v___x_4493_) == 0)
{
lean_object* v_a_4494_; uint8_t v___x_4495_; 
v_a_4494_ = lean_ctor_get(v___x_4493_, 0);
lean_inc(v_a_4494_);
lean_dec_ref_known(v___x_4493_, 1);
v___x_4495_ = lean_unbox(v_a_4494_);
lean_dec(v_a_4494_);
if (v___x_4495_ == 0)
{
lean_del_object(v___x_4482_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
v___y_4412_ = v_isEq_4455_;
v_isHEq_4413_ = v___x_4260_;
v___y_4414_ = v___y_4456_;
v___y_4415_ = v___y_4457_;
v___y_4416_ = v___y_4458_;
v___y_4417_ = v___y_4459_;
goto v___jp_4411_;
}
else
{
lean_object* v___x_4496_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec_ref(v_config_4249_);
lean_inc(v_mvarId_4250_);
v___x_4496_ = l_Lean_MVarId_getType(v_mvarId_4250_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
if (lean_ptr_tag(v___x_4496_) == 0)
{
lean_object* v_a_4497_; lean_object* v___x_4498_; lean_object* v___x_4499_; 
v_a_4497_ = lean_ctor_get(v___x_4496_, 0);
lean_inc(v_a_4497_);
lean_dec_ref_known(v___x_4496_, 1);
v___x_4498_ = l_Lean_LocalDecl_toExpr(v_val_4281_);
v___x_4499_ = l_Lean_Meta_mkEqOfHEq(v___x_4498_, v___x_4260_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
if (lean_ptr_tag(v___x_4499_) == 0)
{
lean_object* v_a_4500_; lean_object* v___x_4501_; 
v_a_4500_ = lean_ctor_get(v___x_4499_, 0);
lean_inc(v_a_4500_);
lean_dec_ref_known(v___x_4499_, 1);
v___x_4501_ = l_Lean_Meta_mkNoConfusion(v_a_4497_, v_a_4500_, v___y_4456_, v___y_4457_, v___y_4458_, v___y_4459_);
if (lean_ptr_tag(v___x_4501_) == 0)
{
lean_object* v_a_4502_; lean_object* v___x_4503_; 
v_a_4502_ = lean_ctor_get(v___x_4501_, 0);
lean_inc(v_a_4502_);
lean_dec_ref_known(v___x_4501_, 1);
v___x_4503_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_4250_, v_a_4502_, v___y_4457_);
if (lean_ptr_tag(v___x_4503_) == 0)
{
lean_object* v___x_4504_; lean_object* v___x_4506_; 
lean_dec_ref_known(v___x_4503_, 1);
v___x_4504_ = lean_box(v___x_4260_);
if (v_isShared_4483_ == 0)
{
lean_ctor_set(v___x_4482_, 0, v___x_4504_);
v___x_4506_ = v___x_4482_;
goto v_reusejp_4505_;
}
else
{
lean_object* v_reuseFailAlloc_4513_; 
v_reuseFailAlloc_4513_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4513_, 0, v___x_4504_);
v___x_4506_ = v_reuseFailAlloc_4513_;
goto v_reusejp_4505_;
}
v_reusejp_4505_:
{
lean_object* v___x_4508_; 
if (v_isShared_4471_ == 0)
{
lean_ctor_set(v___x_4470_, 1, v___x_4285_);
lean_ctor_set(v___x_4470_, 0, v___x_4506_);
v___x_4508_ = v___x_4470_;
goto v_reusejp_4507_;
}
else
{
lean_object* v_reuseFailAlloc_4512_; 
v_reuseFailAlloc_4512_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4512_, 0, v___x_4506_);
lean_ctor_set(v_reuseFailAlloc_4512_, 1, v___x_4285_);
v___x_4508_ = v_reuseFailAlloc_4512_;
goto v_reusejp_4507_;
}
v_reusejp_4507_:
{
lean_object* v___x_4510_; 
if (v_isShared_4477_ == 0)
{
lean_ctor_set_tag(v___x_4476_, 0);
lean_ctor_set(v___x_4476_, 0, v___x_4508_);
v___x_4510_ = v___x_4476_;
goto v_reusejp_4509_;
}
else
{
lean_object* v_reuseFailAlloc_4511_; 
v_reuseFailAlloc_4511_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4511_, 0, v___x_4508_);
v___x_4510_ = v_reuseFailAlloc_4511_;
goto v_reusejp_4509_;
}
v_reusejp_4509_:
{
v_a_4267_ = v___x_4510_;
goto v___jp_4266_;
}
}
}
}
else
{
lean_object* v_a_4514_; lean_object* v___x_4516_; uint8_t v_isShared_4517_; uint8_t v_isSharedCheck_4521_; 
lean_del_object(v___x_4482_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4514_ = lean_ctor_get(v___x_4503_, 0);
v_isSharedCheck_4521_ = !lean_is_exclusive(v___x_4503_);
if (v_isSharedCheck_4521_ == 0)
{
v___x_4516_ = v___x_4503_;
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
else
{
lean_inc(v_a_4514_);
lean_dec(v___x_4503_);
v___x_4516_ = lean_box(0);
v_isShared_4517_ = v_isSharedCheck_4521_;
goto v_resetjp_4515_;
}
v_resetjp_4515_:
{
lean_object* v___x_4519_; 
if (v_isShared_4517_ == 0)
{
v___x_4519_ = v___x_4516_;
goto v_reusejp_4518_;
}
else
{
lean_object* v_reuseFailAlloc_4520_; 
v_reuseFailAlloc_4520_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4520_, 0, v_a_4514_);
v___x_4519_ = v_reuseFailAlloc_4520_;
goto v_reusejp_4518_;
}
v_reusejp_4518_:
{
return v___x_4519_;
}
}
}
}
else
{
lean_object* v_a_4522_; lean_object* v___x_4524_; uint8_t v_isShared_4525_; uint8_t v_isSharedCheck_4529_; 
lean_del_object(v___x_4482_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4522_ = lean_ctor_get(v___x_4501_, 0);
v_isSharedCheck_4529_ = !lean_is_exclusive(v___x_4501_);
if (v_isSharedCheck_4529_ == 0)
{
v___x_4524_ = v___x_4501_;
v_isShared_4525_ = v_isSharedCheck_4529_;
goto v_resetjp_4523_;
}
else
{
lean_inc(v_a_4522_);
lean_dec(v___x_4501_);
v___x_4524_ = lean_box(0);
v_isShared_4525_ = v_isSharedCheck_4529_;
goto v_resetjp_4523_;
}
v_resetjp_4523_:
{
lean_object* v___x_4527_; 
if (v_isShared_4525_ == 0)
{
v___x_4527_ = v___x_4524_;
goto v_reusejp_4526_;
}
else
{
lean_object* v_reuseFailAlloc_4528_; 
v_reuseFailAlloc_4528_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4528_, 0, v_a_4522_);
v___x_4527_ = v_reuseFailAlloc_4528_;
goto v_reusejp_4526_;
}
v_reusejp_4526_:
{
return v___x_4527_;
}
}
}
}
else
{
lean_object* v_a_4530_; lean_object* v___x_4532_; uint8_t v_isShared_4533_; uint8_t v_isSharedCheck_4537_; 
lean_dec(v_a_4497_);
lean_del_object(v___x_4482_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4530_ = lean_ctor_get(v___x_4499_, 0);
v_isSharedCheck_4537_ = !lean_is_exclusive(v___x_4499_);
if (v_isSharedCheck_4537_ == 0)
{
v___x_4532_ = v___x_4499_;
v_isShared_4533_ = v_isSharedCheck_4537_;
goto v_resetjp_4531_;
}
else
{
lean_inc(v_a_4530_);
lean_dec(v___x_4499_);
v___x_4532_ = lean_box(0);
v_isShared_4533_ = v_isSharedCheck_4537_;
goto v_resetjp_4531_;
}
v_resetjp_4531_:
{
lean_object* v___x_4535_; 
if (v_isShared_4533_ == 0)
{
v___x_4535_ = v___x_4532_;
goto v_reusejp_4534_;
}
else
{
lean_object* v_reuseFailAlloc_4536_; 
v_reuseFailAlloc_4536_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4536_, 0, v_a_4530_);
v___x_4535_ = v_reuseFailAlloc_4536_;
goto v_reusejp_4534_;
}
v_reusejp_4534_:
{
return v___x_4535_;
}
}
}
}
else
{
lean_object* v_a_4538_; lean_object* v___x_4540_; uint8_t v_isShared_4541_; uint8_t v_isSharedCheck_4545_; 
lean_del_object(v___x_4482_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4538_ = lean_ctor_get(v___x_4496_, 0);
v_isSharedCheck_4545_ = !lean_is_exclusive(v___x_4496_);
if (v_isSharedCheck_4545_ == 0)
{
v___x_4540_ = v___x_4496_;
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
else
{
lean_inc(v_a_4538_);
lean_dec(v___x_4496_);
v___x_4540_ = lean_box(0);
v_isShared_4541_ = v_isSharedCheck_4545_;
goto v_resetjp_4539_;
}
v_resetjp_4539_:
{
lean_object* v___x_4543_; 
if (v_isShared_4541_ == 0)
{
v___x_4543_ = v___x_4540_;
goto v_reusejp_4542_;
}
else
{
lean_object* v_reuseFailAlloc_4544_; 
v_reuseFailAlloc_4544_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4544_, 0, v_a_4538_);
v___x_4543_ = v_reuseFailAlloc_4544_;
goto v_reusejp_4542_;
}
v_reusejp_4542_:
{
return v___x_4543_;
}
}
}
}
}
else
{
lean_object* v_a_4546_; lean_object* v___x_4548_; uint8_t v_isShared_4549_; uint8_t v_isSharedCheck_4553_; 
lean_del_object(v___x_4482_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4546_ = lean_ctor_get(v___x_4493_, 0);
v_isSharedCheck_4553_ = !lean_is_exclusive(v___x_4493_);
if (v_isSharedCheck_4553_ == 0)
{
v___x_4548_ = v___x_4493_;
v_isShared_4549_ = v_isSharedCheck_4553_;
goto v_resetjp_4547_;
}
else
{
lean_inc(v_a_4546_);
lean_dec(v___x_4493_);
v___x_4548_ = lean_box(0);
v_isShared_4549_ = v_isSharedCheck_4553_;
goto v_resetjp_4547_;
}
v_resetjp_4547_:
{
lean_object* v___x_4551_; 
if (v_isShared_4549_ == 0)
{
v___x_4551_ = v___x_4548_;
goto v_reusejp_4550_;
}
else
{
lean_object* v_reuseFailAlloc_4552_; 
v_reuseFailAlloc_4552_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4552_, 0, v_a_4546_);
v___x_4551_ = v_reuseFailAlloc_4552_;
goto v_reusejp_4550_;
}
v_reusejp_4550_:
{
return v___x_4551_;
}
}
}
}
}
else
{
lean_dec(v_a_4488_);
lean_del_object(v___x_4482_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
lean_dec(v_fst_4467_);
lean_dec(v_fst_4465_);
v___y_4412_ = v_isEq_4455_;
v_isHEq_4413_ = v___x_4260_;
v___y_4414_ = v___y_4456_;
v___y_4415_ = v___y_4457_;
v___y_4416_ = v___y_4458_;
v___y_4417_ = v___y_4459_;
goto v___jp_4411_;
}
}
else
{
lean_object* v_a_4554_; lean_object* v___x_4556_; uint8_t v_isShared_4557_; uint8_t v_isSharedCheck_4561_; 
lean_dec_ref(v_toConstantVal_4484_);
lean_del_object(v___x_4482_);
lean_dec(v_val_4480_);
lean_del_object(v___x_4476_);
lean_del_object(v___x_4470_);
lean_dec(v_fst_4467_);
lean_dec(v_fst_4465_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4554_ = lean_ctor_get(v___x_4486_, 0);
v_isSharedCheck_4561_ = !lean_is_exclusive(v___x_4486_);
if (v_isSharedCheck_4561_ == 0)
{
v___x_4556_ = v___x_4486_;
v_isShared_4557_ = v_isSharedCheck_4561_;
goto v_resetjp_4555_;
}
else
{
lean_inc(v_a_4554_);
lean_dec(v___x_4486_);
v___x_4556_ = lean_box(0);
v_isShared_4557_ = v_isSharedCheck_4561_;
goto v_resetjp_4555_;
}
v_resetjp_4555_:
{
lean_object* v___x_4559_; 
if (v_isShared_4557_ == 0)
{
v___x_4559_ = v___x_4556_;
goto v_reusejp_4558_;
}
else
{
lean_object* v_reuseFailAlloc_4560_; 
v_reuseFailAlloc_4560_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4560_, 0, v_a_4554_);
v___x_4559_ = v_reuseFailAlloc_4560_;
goto v_reusejp_4558_;
}
v_reusejp_4558_:
{
return v___x_4559_;
}
}
}
}
}
else
{
lean_dec(v_a_4479_);
lean_del_object(v___x_4476_);
lean_dec(v_val_4474_);
lean_del_object(v___x_4470_);
lean_dec(v_fst_4467_);
lean_dec(v_fst_4465_);
v___y_4412_ = v_isEq_4455_;
v_isHEq_4413_ = v___x_4260_;
v___y_4414_ = v___y_4456_;
v___y_4415_ = v___y_4457_;
v___y_4416_ = v___y_4458_;
v___y_4417_ = v___y_4459_;
goto v___jp_4411_;
}
}
else
{
lean_object* v_a_4563_; lean_object* v___x_4565_; uint8_t v_isShared_4566_; uint8_t v_isSharedCheck_4570_; 
lean_del_object(v___x_4476_);
lean_dec(v_val_4474_);
lean_del_object(v___x_4470_);
lean_dec(v_fst_4467_);
lean_dec(v_fst_4465_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4563_ = lean_ctor_get(v___x_4478_, 0);
v_isSharedCheck_4570_ = !lean_is_exclusive(v___x_4478_);
if (v_isSharedCheck_4570_ == 0)
{
v___x_4565_ = v___x_4478_;
v_isShared_4566_ = v_isSharedCheck_4570_;
goto v_resetjp_4564_;
}
else
{
lean_inc(v_a_4563_);
lean_dec(v___x_4478_);
v___x_4565_ = lean_box(0);
v_isShared_4566_ = v_isSharedCheck_4570_;
goto v_resetjp_4564_;
}
v_resetjp_4564_:
{
lean_object* v___x_4568_; 
if (v_isShared_4566_ == 0)
{
v___x_4568_ = v___x_4565_;
goto v_reusejp_4567_;
}
else
{
lean_object* v_reuseFailAlloc_4569_; 
v_reuseFailAlloc_4569_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4569_, 0, v_a_4563_);
v___x_4568_ = v_reuseFailAlloc_4569_;
goto v_reusejp_4567_;
}
v_reusejp_4567_:
{
return v___x_4568_;
}
}
}
}
}
else
{
lean_dec(v_a_4473_);
lean_del_object(v___x_4470_);
lean_dec(v_snd_4468_);
lean_dec(v_fst_4467_);
lean_dec(v_fst_4465_);
v___y_4412_ = v_isEq_4455_;
v_isHEq_4413_ = v___x_4260_;
v___y_4414_ = v___y_4456_;
v___y_4415_ = v___y_4457_;
v___y_4416_ = v___y_4458_;
v___y_4417_ = v___y_4459_;
goto v___jp_4411_;
}
}
else
{
lean_object* v_a_4572_; lean_object* v___x_4574_; uint8_t v_isShared_4575_; uint8_t v_isSharedCheck_4579_; 
lean_del_object(v___x_4470_);
lean_dec(v_snd_4468_);
lean_dec(v_fst_4467_);
lean_dec(v_fst_4465_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4572_ = lean_ctor_get(v___x_4472_, 0);
v_isSharedCheck_4579_ = !lean_is_exclusive(v___x_4472_);
if (v_isSharedCheck_4579_ == 0)
{
v___x_4574_ = v___x_4472_;
v_isShared_4575_ = v_isSharedCheck_4579_;
goto v_resetjp_4573_;
}
else
{
lean_inc(v_a_4572_);
lean_dec(v___x_4472_);
v___x_4574_ = lean_box(0);
v_isShared_4575_ = v_isSharedCheck_4579_;
goto v_resetjp_4573_;
}
v_resetjp_4573_:
{
lean_object* v___x_4577_; 
if (v_isShared_4575_ == 0)
{
v___x_4577_ = v___x_4574_;
goto v_reusejp_4576_;
}
else
{
lean_object* v_reuseFailAlloc_4578_; 
v_reuseFailAlloc_4578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4578_, 0, v_a_4572_);
v___x_4577_ = v_reuseFailAlloc_4578_;
goto v_reusejp_4576_;
}
v_reusejp_4576_:
{
return v___x_4577_;
}
}
}
}
}
else
{
lean_dec(v_a_4461_);
v___y_4412_ = v_isEq_4455_;
v_isHEq_4413_ = v___x_4314_;
v___y_4414_ = v___y_4456_;
v___y_4415_ = v___y_4457_;
v___y_4416_ = v___y_4458_;
v___y_4417_ = v___y_4459_;
goto v___jp_4411_;
}
}
else
{
lean_object* v_a_4581_; lean_object* v___x_4583_; uint8_t v_isShared_4584_; uint8_t v_isSharedCheck_4588_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4581_ = lean_ctor_get(v___x_4460_, 0);
v_isSharedCheck_4588_ = !lean_is_exclusive(v___x_4460_);
if (v_isSharedCheck_4588_ == 0)
{
v___x_4583_ = v___x_4460_;
v_isShared_4584_ = v_isSharedCheck_4588_;
goto v_resetjp_4582_;
}
else
{
lean_inc(v_a_4581_);
lean_dec(v___x_4460_);
v___x_4583_ = lean_box(0);
v_isShared_4584_ = v_isSharedCheck_4588_;
goto v_resetjp_4582_;
}
v_resetjp_4582_:
{
lean_object* v___x_4586_; 
if (v_isShared_4584_ == 0)
{
v___x_4586_ = v___x_4583_;
goto v_reusejp_4585_;
}
else
{
lean_object* v_reuseFailAlloc_4587_; 
v_reuseFailAlloc_4587_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4587_, 0, v_a_4581_);
v___x_4586_ = v_reuseFailAlloc_4587_;
goto v_reusejp_4585_;
}
v_reusejp_4585_:
{
return v___x_4586_;
}
}
}
}
v___jp_4589_:
{
lean_object* v___x_4594_; 
lean_inc_ref(v___x_4315_);
v___x_4594_ = l_Lean_Meta_matchEq_x3f(v___x_4315_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_);
if (lean_ptr_tag(v___x_4594_) == 0)
{
lean_object* v_a_4595_; 
v_a_4595_ = lean_ctor_get(v___x_4594_, 0);
lean_inc(v_a_4595_);
lean_dec_ref_known(v___x_4594_, 1);
if (lean_obj_tag(v_a_4595_) == 1)
{
lean_object* v_val_4596_; lean_object* v_snd_4597_; lean_object* v_fst_4598_; lean_object* v_snd_4599_; lean_object* v___x_4601_; uint8_t v_isShared_4602_; uint8_t v_isSharedCheck_4690_; 
v_val_4596_ = lean_ctor_get(v_a_4595_, 0);
lean_inc(v_val_4596_);
lean_dec_ref_known(v_a_4595_, 1);
v_snd_4597_ = lean_ctor_get(v_val_4596_, 1);
lean_inc(v_snd_4597_);
lean_dec(v_val_4596_);
v_fst_4598_ = lean_ctor_get(v_snd_4597_, 0);
v_snd_4599_ = lean_ctor_get(v_snd_4597_, 1);
v_isSharedCheck_4690_ = !lean_is_exclusive(v_snd_4597_);
if (v_isSharedCheck_4690_ == 0)
{
v___x_4601_ = v_snd_4597_;
v_isShared_4602_ = v_isSharedCheck_4690_;
goto v_resetjp_4600_;
}
else
{
lean_inc(v_snd_4599_);
lean_inc(v_fst_4598_);
lean_dec(v_snd_4597_);
v___x_4601_ = lean_box(0);
v_isShared_4602_ = v_isSharedCheck_4690_;
goto v_resetjp_4600_;
}
v_resetjp_4600_:
{
lean_object* v___x_4603_; 
v___x_4603_ = l_Lean_Meta_matchConstructorApp_x3f(v_fst_4598_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_);
if (lean_ptr_tag(v___x_4603_) == 0)
{
lean_object* v_a_4604_; 
v_a_4604_ = lean_ctor_get(v___x_4603_, 0);
lean_inc(v_a_4604_);
lean_dec_ref_known(v___x_4603_, 1);
if (lean_obj_tag(v_a_4604_) == 1)
{
lean_object* v_val_4605_; lean_object* v___x_4607_; uint8_t v_isShared_4608_; uint8_t v_isSharedCheck_4681_; 
v_val_4605_ = lean_ctor_get(v_a_4604_, 0);
v_isSharedCheck_4681_ = !lean_is_exclusive(v_a_4604_);
if (v_isSharedCheck_4681_ == 0)
{
v___x_4607_ = v_a_4604_;
v_isShared_4608_ = v_isSharedCheck_4681_;
goto v_resetjp_4606_;
}
else
{
lean_inc(v_val_4605_);
lean_dec(v_a_4604_);
v___x_4607_ = lean_box(0);
v_isShared_4608_ = v_isSharedCheck_4681_;
goto v_resetjp_4606_;
}
v_resetjp_4606_:
{
lean_object* v___x_4609_; 
v___x_4609_ = l_Lean_Meta_matchConstructorApp_x3f(v_snd_4599_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_);
if (lean_ptr_tag(v___x_4609_) == 0)
{
lean_object* v_a_4610_; 
v_a_4610_ = lean_ctor_get(v___x_4609_, 0);
lean_inc(v_a_4610_);
lean_dec_ref_known(v___x_4609_, 1);
if (lean_obj_tag(v_a_4610_) == 1)
{
lean_object* v_val_4611_; lean_object* v___x_4613_; uint8_t v_isShared_4614_; uint8_t v_isSharedCheck_4672_; 
v_val_4611_ = lean_ctor_get(v_a_4610_, 0);
v_isSharedCheck_4672_ = !lean_is_exclusive(v_a_4610_);
if (v_isSharedCheck_4672_ == 0)
{
v___x_4613_ = v_a_4610_;
v_isShared_4614_ = v_isSharedCheck_4672_;
goto v_resetjp_4612_;
}
else
{
lean_inc(v_val_4611_);
lean_dec(v_a_4610_);
v___x_4613_ = lean_box(0);
v_isShared_4614_ = v_isSharedCheck_4672_;
goto v_resetjp_4612_;
}
v_resetjp_4612_:
{
lean_object* v_toConstantVal_4615_; lean_object* v_induct_4616_; lean_object* v___x_4617_; 
v_toConstantVal_4615_ = lean_ctor_get(v_val_4605_, 0);
lean_inc_ref(v_toConstantVal_4615_);
v_induct_4616_ = lean_ctor_get(v_val_4605_, 1);
lean_inc(v_induct_4616_);
lean_dec(v_val_4605_);
v___x_4617_ = l_Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0(v_induct_4616_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_);
if (lean_ptr_tag(v___x_4617_) == 0)
{
lean_object* v_toConstantVal_4618_; lean_object* v_a_4619_; lean_object* v_name_4620_; lean_object* v_name_4621_; uint8_t v___x_4622_; 
v_toConstantVal_4618_ = lean_ctor_get(v_val_4611_, 0);
lean_inc_ref(v_toConstantVal_4618_);
lean_dec(v_val_4611_);
v_a_4619_ = lean_ctor_get(v___x_4617_, 0);
lean_inc(v_a_4619_);
lean_dec_ref_known(v___x_4617_, 1);
v_name_4620_ = lean_ctor_get(v_toConstantVal_4615_, 0);
lean_inc(v_name_4620_);
lean_dec_ref(v_toConstantVal_4615_);
v_name_4621_ = lean_ctor_get(v_toConstantVal_4618_, 0);
lean_inc(v_name_4621_);
lean_dec_ref(v_toConstantVal_4618_);
v___x_4622_ = lean_name_eq(v_name_4620_, v_name_4621_);
lean_dec(v_name_4621_);
lean_dec(v_name_4620_);
if (v___x_4622_ == 0)
{
uint8_t v___x_4623_; 
v___x_4623_ = lean_unbox(v_a_4619_);
lean_dec(v_a_4619_);
if (v___x_4623_ == 0)
{
lean_del_object(v___x_4613_);
lean_del_object(v___x_4607_);
lean_del_object(v___x_4601_);
v_isEq_4455_ = v___x_4260_;
v___y_4456_ = v___y_4590_;
v___y_4457_ = v___y_4591_;
v___y_4458_ = v___y_4592_;
v___y_4459_ = v___y_4593_;
goto v___jp_4454_;
}
else
{
lean_object* v___x_4624_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec_ref(v_config_4249_);
lean_inc(v_mvarId_4250_);
v___x_4624_ = l_Lean_MVarId_getType(v_mvarId_4250_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_);
if (lean_ptr_tag(v___x_4624_) == 0)
{
lean_object* v_a_4625_; lean_object* v___x_4626_; lean_object* v___x_4627_; 
v_a_4625_ = lean_ctor_get(v___x_4624_, 0);
lean_inc(v_a_4625_);
lean_dec_ref_known(v___x_4624_, 1);
v___x_4626_ = l_Lean_LocalDecl_toExpr(v_val_4281_);
v___x_4627_ = l_Lean_Meta_mkNoConfusion(v_a_4625_, v___x_4626_, v___y_4590_, v___y_4591_, v___y_4592_, v___y_4593_);
if (lean_ptr_tag(v___x_4627_) == 0)
{
lean_object* v_a_4628_; lean_object* v___x_4629_; 
v_a_4628_ = lean_ctor_get(v___x_4627_, 0);
lean_inc(v_a_4628_);
lean_dec_ref_known(v___x_4627_, 1);
v___x_4629_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_4250_, v_a_4628_, v___y_4591_);
if (lean_ptr_tag(v___x_4629_) == 0)
{
lean_object* v___x_4630_; lean_object* v___x_4632_; 
lean_dec_ref_known(v___x_4629_, 1);
v___x_4630_ = lean_box(v___x_4260_);
if (v_isShared_4614_ == 0)
{
lean_ctor_set(v___x_4613_, 0, v___x_4630_);
v___x_4632_ = v___x_4613_;
goto v_reusejp_4631_;
}
else
{
lean_object* v_reuseFailAlloc_4639_; 
v_reuseFailAlloc_4639_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4639_, 0, v___x_4630_);
v___x_4632_ = v_reuseFailAlloc_4639_;
goto v_reusejp_4631_;
}
v_reusejp_4631_:
{
lean_object* v___x_4634_; 
if (v_isShared_4602_ == 0)
{
lean_ctor_set(v___x_4601_, 1, v___x_4285_);
lean_ctor_set(v___x_4601_, 0, v___x_4632_);
v___x_4634_ = v___x_4601_;
goto v_reusejp_4633_;
}
else
{
lean_object* v_reuseFailAlloc_4638_; 
v_reuseFailAlloc_4638_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4638_, 0, v___x_4632_);
lean_ctor_set(v_reuseFailAlloc_4638_, 1, v___x_4285_);
v___x_4634_ = v_reuseFailAlloc_4638_;
goto v_reusejp_4633_;
}
v_reusejp_4633_:
{
lean_object* v___x_4636_; 
if (v_isShared_4608_ == 0)
{
lean_ctor_set_tag(v___x_4607_, 0);
lean_ctor_set(v___x_4607_, 0, v___x_4634_);
v___x_4636_ = v___x_4607_;
goto v_reusejp_4635_;
}
else
{
lean_object* v_reuseFailAlloc_4637_; 
v_reuseFailAlloc_4637_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4637_, 0, v___x_4634_);
v___x_4636_ = v_reuseFailAlloc_4637_;
goto v_reusejp_4635_;
}
v_reusejp_4635_:
{
v_a_4267_ = v___x_4636_;
goto v___jp_4266_;
}
}
}
}
else
{
lean_object* v_a_4640_; lean_object* v___x_4642_; uint8_t v_isShared_4643_; uint8_t v_isSharedCheck_4647_; 
lean_del_object(v___x_4613_);
lean_del_object(v___x_4607_);
lean_del_object(v___x_4601_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4640_ = lean_ctor_get(v___x_4629_, 0);
v_isSharedCheck_4647_ = !lean_is_exclusive(v___x_4629_);
if (v_isSharedCheck_4647_ == 0)
{
v___x_4642_ = v___x_4629_;
v_isShared_4643_ = v_isSharedCheck_4647_;
goto v_resetjp_4641_;
}
else
{
lean_inc(v_a_4640_);
lean_dec(v___x_4629_);
v___x_4642_ = lean_box(0);
v_isShared_4643_ = v_isSharedCheck_4647_;
goto v_resetjp_4641_;
}
v_resetjp_4641_:
{
lean_object* v___x_4645_; 
if (v_isShared_4643_ == 0)
{
v___x_4645_ = v___x_4642_;
goto v_reusejp_4644_;
}
else
{
lean_object* v_reuseFailAlloc_4646_; 
v_reuseFailAlloc_4646_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4646_, 0, v_a_4640_);
v___x_4645_ = v_reuseFailAlloc_4646_;
goto v_reusejp_4644_;
}
v_reusejp_4644_:
{
return v___x_4645_;
}
}
}
}
else
{
lean_object* v_a_4648_; lean_object* v___x_4650_; uint8_t v_isShared_4651_; uint8_t v_isSharedCheck_4655_; 
lean_del_object(v___x_4613_);
lean_del_object(v___x_4607_);
lean_del_object(v___x_4601_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4648_ = lean_ctor_get(v___x_4627_, 0);
v_isSharedCheck_4655_ = !lean_is_exclusive(v___x_4627_);
if (v_isSharedCheck_4655_ == 0)
{
v___x_4650_ = v___x_4627_;
v_isShared_4651_ = v_isSharedCheck_4655_;
goto v_resetjp_4649_;
}
else
{
lean_inc(v_a_4648_);
lean_dec(v___x_4627_);
v___x_4650_ = lean_box(0);
v_isShared_4651_ = v_isSharedCheck_4655_;
goto v_resetjp_4649_;
}
v_resetjp_4649_:
{
lean_object* v___x_4653_; 
if (v_isShared_4651_ == 0)
{
v___x_4653_ = v___x_4650_;
goto v_reusejp_4652_;
}
else
{
lean_object* v_reuseFailAlloc_4654_; 
v_reuseFailAlloc_4654_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4654_, 0, v_a_4648_);
v___x_4653_ = v_reuseFailAlloc_4654_;
goto v_reusejp_4652_;
}
v_reusejp_4652_:
{
return v___x_4653_;
}
}
}
}
else
{
lean_object* v_a_4656_; lean_object* v___x_4658_; uint8_t v_isShared_4659_; uint8_t v_isSharedCheck_4663_; 
lean_del_object(v___x_4613_);
lean_del_object(v___x_4607_);
lean_del_object(v___x_4601_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4656_ = lean_ctor_get(v___x_4624_, 0);
v_isSharedCheck_4663_ = !lean_is_exclusive(v___x_4624_);
if (v_isSharedCheck_4663_ == 0)
{
v___x_4658_ = v___x_4624_;
v_isShared_4659_ = v_isSharedCheck_4663_;
goto v_resetjp_4657_;
}
else
{
lean_inc(v_a_4656_);
lean_dec(v___x_4624_);
v___x_4658_ = lean_box(0);
v_isShared_4659_ = v_isSharedCheck_4663_;
goto v_resetjp_4657_;
}
v_resetjp_4657_:
{
lean_object* v___x_4661_; 
if (v_isShared_4659_ == 0)
{
v___x_4661_ = v___x_4658_;
goto v_reusejp_4660_;
}
else
{
lean_object* v_reuseFailAlloc_4662_; 
v_reuseFailAlloc_4662_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4662_, 0, v_a_4656_);
v___x_4661_ = v_reuseFailAlloc_4662_;
goto v_reusejp_4660_;
}
v_reusejp_4660_:
{
return v___x_4661_;
}
}
}
}
}
else
{
lean_dec(v_a_4619_);
lean_del_object(v___x_4613_);
lean_del_object(v___x_4607_);
lean_del_object(v___x_4601_);
v_isEq_4455_ = v___x_4260_;
v___y_4456_ = v___y_4590_;
v___y_4457_ = v___y_4591_;
v___y_4458_ = v___y_4592_;
v___y_4459_ = v___y_4593_;
goto v___jp_4454_;
}
}
else
{
lean_object* v_a_4664_; lean_object* v___x_4666_; uint8_t v_isShared_4667_; uint8_t v_isSharedCheck_4671_; 
lean_dec_ref(v_toConstantVal_4615_);
lean_del_object(v___x_4613_);
lean_dec(v_val_4611_);
lean_del_object(v___x_4607_);
lean_del_object(v___x_4601_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4664_ = lean_ctor_get(v___x_4617_, 0);
v_isSharedCheck_4671_ = !lean_is_exclusive(v___x_4617_);
if (v_isSharedCheck_4671_ == 0)
{
v___x_4666_ = v___x_4617_;
v_isShared_4667_ = v_isSharedCheck_4671_;
goto v_resetjp_4665_;
}
else
{
lean_inc(v_a_4664_);
lean_dec(v___x_4617_);
v___x_4666_ = lean_box(0);
v_isShared_4667_ = v_isSharedCheck_4671_;
goto v_resetjp_4665_;
}
v_resetjp_4665_:
{
lean_object* v___x_4669_; 
if (v_isShared_4667_ == 0)
{
v___x_4669_ = v___x_4666_;
goto v_reusejp_4668_;
}
else
{
lean_object* v_reuseFailAlloc_4670_; 
v_reuseFailAlloc_4670_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4670_, 0, v_a_4664_);
v___x_4669_ = v_reuseFailAlloc_4670_;
goto v_reusejp_4668_;
}
v_reusejp_4668_:
{
return v___x_4669_;
}
}
}
}
}
else
{
lean_dec(v_a_4610_);
lean_del_object(v___x_4607_);
lean_dec(v_val_4605_);
lean_del_object(v___x_4601_);
v_isEq_4455_ = v___x_4260_;
v___y_4456_ = v___y_4590_;
v___y_4457_ = v___y_4591_;
v___y_4458_ = v___y_4592_;
v___y_4459_ = v___y_4593_;
goto v___jp_4454_;
}
}
else
{
lean_object* v_a_4673_; lean_object* v___x_4675_; uint8_t v_isShared_4676_; uint8_t v_isSharedCheck_4680_; 
lean_del_object(v___x_4607_);
lean_dec(v_val_4605_);
lean_del_object(v___x_4601_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4673_ = lean_ctor_get(v___x_4609_, 0);
v_isSharedCheck_4680_ = !lean_is_exclusive(v___x_4609_);
if (v_isSharedCheck_4680_ == 0)
{
v___x_4675_ = v___x_4609_;
v_isShared_4676_ = v_isSharedCheck_4680_;
goto v_resetjp_4674_;
}
else
{
lean_inc(v_a_4673_);
lean_dec(v___x_4609_);
v___x_4675_ = lean_box(0);
v_isShared_4676_ = v_isSharedCheck_4680_;
goto v_resetjp_4674_;
}
v_resetjp_4674_:
{
lean_object* v___x_4678_; 
if (v_isShared_4676_ == 0)
{
v___x_4678_ = v___x_4675_;
goto v_reusejp_4677_;
}
else
{
lean_object* v_reuseFailAlloc_4679_; 
v_reuseFailAlloc_4679_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4679_, 0, v_a_4673_);
v___x_4678_ = v_reuseFailAlloc_4679_;
goto v_reusejp_4677_;
}
v_reusejp_4677_:
{
return v___x_4678_;
}
}
}
}
}
else
{
lean_dec(v_a_4604_);
lean_del_object(v___x_4601_);
lean_dec(v_snd_4599_);
v_isEq_4455_ = v___x_4260_;
v___y_4456_ = v___y_4590_;
v___y_4457_ = v___y_4591_;
v___y_4458_ = v___y_4592_;
v___y_4459_ = v___y_4593_;
goto v___jp_4454_;
}
}
else
{
lean_object* v_a_4682_; lean_object* v___x_4684_; uint8_t v_isShared_4685_; uint8_t v_isSharedCheck_4689_; 
lean_del_object(v___x_4601_);
lean_dec(v_snd_4599_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4682_ = lean_ctor_get(v___x_4603_, 0);
v_isSharedCheck_4689_ = !lean_is_exclusive(v___x_4603_);
if (v_isSharedCheck_4689_ == 0)
{
v___x_4684_ = v___x_4603_;
v_isShared_4685_ = v_isSharedCheck_4689_;
goto v_resetjp_4683_;
}
else
{
lean_inc(v_a_4682_);
lean_dec(v___x_4603_);
v___x_4684_ = lean_box(0);
v_isShared_4685_ = v_isSharedCheck_4689_;
goto v_resetjp_4683_;
}
v_resetjp_4683_:
{
lean_object* v___x_4687_; 
if (v_isShared_4685_ == 0)
{
v___x_4687_ = v___x_4684_;
goto v_reusejp_4686_;
}
else
{
lean_object* v_reuseFailAlloc_4688_; 
v_reuseFailAlloc_4688_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4688_, 0, v_a_4682_);
v___x_4687_ = v_reuseFailAlloc_4688_;
goto v_reusejp_4686_;
}
v_reusejp_4686_:
{
return v___x_4687_;
}
}
}
}
}
else
{
lean_dec(v_a_4595_);
v_isEq_4455_ = v___x_4314_;
v___y_4456_ = v___y_4590_;
v___y_4457_ = v___y_4591_;
v___y_4458_ = v___y_4592_;
v___y_4459_ = v___y_4593_;
goto v___jp_4454_;
}
}
else
{
lean_object* v_a_4691_; lean_object* v___x_4693_; uint8_t v_isShared_4694_; uint8_t v_isSharedCheck_4698_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4691_ = lean_ctor_get(v___x_4594_, 0);
v_isSharedCheck_4698_ = !lean_is_exclusive(v___x_4594_);
if (v_isSharedCheck_4698_ == 0)
{
v___x_4693_ = v___x_4594_;
v_isShared_4694_ = v_isSharedCheck_4698_;
goto v_resetjp_4692_;
}
else
{
lean_inc(v_a_4691_);
lean_dec(v___x_4594_);
v___x_4693_ = lean_box(0);
v_isShared_4694_ = v_isSharedCheck_4698_;
goto v_resetjp_4692_;
}
v_resetjp_4692_:
{
lean_object* v___x_4696_; 
if (v_isShared_4694_ == 0)
{
v___x_4696_ = v___x_4693_;
goto v_reusejp_4695_;
}
else
{
lean_object* v_reuseFailAlloc_4697_; 
v_reuseFailAlloc_4697_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4697_, 0, v_a_4691_);
v___x_4696_ = v_reuseFailAlloc_4697_;
goto v_reusejp_4695_;
}
v_reusejp_4695_:
{
return v___x_4696_;
}
}
}
}
v___jp_4699_:
{
lean_object* v___x_4704_; 
lean_inc_ref(v___x_4315_);
v___x_4704_ = l_Lean_refutableHasNotBit_x3f(v___x_4315_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_);
if (lean_ptr_tag(v___x_4704_) == 0)
{
lean_object* v_a_4705_; 
v_a_4705_ = lean_ctor_get(v___x_4704_, 0);
lean_inc(v_a_4705_);
lean_dec_ref_known(v___x_4704_, 1);
if (lean_obj_tag(v_a_4705_) == 1)
{
lean_object* v_val_4706_; lean_object* v___x_4708_; uint8_t v_isShared_4709_; uint8_t v_isSharedCheck_4746_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec_ref(v_config_4249_);
v_val_4706_ = lean_ctor_get(v_a_4705_, 0);
v_isSharedCheck_4746_ = !lean_is_exclusive(v_a_4705_);
if (v_isSharedCheck_4746_ == 0)
{
v___x_4708_ = v_a_4705_;
v_isShared_4709_ = v_isSharedCheck_4746_;
goto v_resetjp_4707_;
}
else
{
lean_inc(v_val_4706_);
lean_dec(v_a_4705_);
v___x_4708_ = lean_box(0);
v_isShared_4709_ = v_isSharedCheck_4746_;
goto v_resetjp_4707_;
}
v_resetjp_4707_:
{
lean_object* v___x_4710_; 
lean_inc(v_mvarId_4250_);
v___x_4710_ = l_Lean_MVarId_getType(v_mvarId_4250_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_);
if (lean_ptr_tag(v___x_4710_) == 0)
{
lean_object* v_a_4711_; lean_object* v___x_4712_; lean_object* v___x_4713_; 
v_a_4711_ = lean_ctor_get(v___x_4710_, 0);
lean_inc(v_a_4711_);
lean_dec_ref_known(v___x_4710_, 1);
v___x_4712_ = l_Lean_LocalDecl_toExpr(v_val_4281_);
v___x_4713_ = l_Lean_Meta_mkAbsurd(v_a_4711_, v_val_4706_, v___x_4712_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_);
if (lean_ptr_tag(v___x_4713_) == 0)
{
lean_object* v_a_4714_; lean_object* v___x_4715_; 
v_a_4714_ = lean_ctor_get(v___x_4713_, 0);
lean_inc(v_a_4714_);
lean_dec_ref_known(v___x_4713_, 1);
v___x_4715_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_4250_, v_a_4714_, v___y_4701_);
if (lean_ptr_tag(v___x_4715_) == 0)
{
lean_object* v___x_4716_; lean_object* v___x_4718_; 
lean_dec_ref_known(v___x_4715_, 1);
v___x_4716_ = lean_box(v___x_4260_);
if (v_isShared_4709_ == 0)
{
lean_ctor_set(v___x_4708_, 0, v___x_4716_);
v___x_4718_ = v___x_4708_;
goto v_reusejp_4717_;
}
else
{
lean_object* v_reuseFailAlloc_4721_; 
v_reuseFailAlloc_4721_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4721_, 0, v___x_4716_);
v___x_4718_ = v_reuseFailAlloc_4721_;
goto v_reusejp_4717_;
}
v_reusejp_4717_:
{
lean_object* v___x_4719_; lean_object* v___x_4720_; 
v___x_4719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4719_, 0, v___x_4718_);
lean_ctor_set(v___x_4719_, 1, v___x_4285_);
v___x_4720_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4720_, 0, v___x_4719_);
v_a_4267_ = v___x_4720_;
goto v___jp_4266_;
}
}
else
{
lean_object* v_a_4722_; lean_object* v___x_4724_; uint8_t v_isShared_4725_; uint8_t v_isSharedCheck_4729_; 
lean_del_object(v___x_4708_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4722_ = lean_ctor_get(v___x_4715_, 0);
v_isSharedCheck_4729_ = !lean_is_exclusive(v___x_4715_);
if (v_isSharedCheck_4729_ == 0)
{
v___x_4724_ = v___x_4715_;
v_isShared_4725_ = v_isSharedCheck_4729_;
goto v_resetjp_4723_;
}
else
{
lean_inc(v_a_4722_);
lean_dec(v___x_4715_);
v___x_4724_ = lean_box(0);
v_isShared_4725_ = v_isSharedCheck_4729_;
goto v_resetjp_4723_;
}
v_resetjp_4723_:
{
lean_object* v___x_4727_; 
if (v_isShared_4725_ == 0)
{
v___x_4727_ = v___x_4724_;
goto v_reusejp_4726_;
}
else
{
lean_object* v_reuseFailAlloc_4728_; 
v_reuseFailAlloc_4728_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4728_, 0, v_a_4722_);
v___x_4727_ = v_reuseFailAlloc_4728_;
goto v_reusejp_4726_;
}
v_reusejp_4726_:
{
return v___x_4727_;
}
}
}
}
else
{
lean_object* v_a_4730_; lean_object* v___x_4732_; uint8_t v_isShared_4733_; uint8_t v_isSharedCheck_4737_; 
lean_del_object(v___x_4708_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4730_ = lean_ctor_get(v___x_4713_, 0);
v_isSharedCheck_4737_ = !lean_is_exclusive(v___x_4713_);
if (v_isSharedCheck_4737_ == 0)
{
v___x_4732_ = v___x_4713_;
v_isShared_4733_ = v_isSharedCheck_4737_;
goto v_resetjp_4731_;
}
else
{
lean_inc(v_a_4730_);
lean_dec(v___x_4713_);
v___x_4732_ = lean_box(0);
v_isShared_4733_ = v_isSharedCheck_4737_;
goto v_resetjp_4731_;
}
v_resetjp_4731_:
{
lean_object* v___x_4735_; 
if (v_isShared_4733_ == 0)
{
v___x_4735_ = v___x_4732_;
goto v_reusejp_4734_;
}
else
{
lean_object* v_reuseFailAlloc_4736_; 
v_reuseFailAlloc_4736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4736_, 0, v_a_4730_);
v___x_4735_ = v_reuseFailAlloc_4736_;
goto v_reusejp_4734_;
}
v_reusejp_4734_:
{
return v___x_4735_;
}
}
}
}
else
{
lean_object* v_a_4738_; lean_object* v___x_4740_; uint8_t v_isShared_4741_; uint8_t v_isSharedCheck_4745_; 
lean_del_object(v___x_4708_);
lean_dec(v_val_4706_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4738_ = lean_ctor_get(v___x_4710_, 0);
v_isSharedCheck_4745_ = !lean_is_exclusive(v___x_4710_);
if (v_isSharedCheck_4745_ == 0)
{
v___x_4740_ = v___x_4710_;
v_isShared_4741_ = v_isSharedCheck_4745_;
goto v_resetjp_4739_;
}
else
{
lean_inc(v_a_4738_);
lean_dec(v___x_4710_);
v___x_4740_ = lean_box(0);
v_isShared_4741_ = v_isSharedCheck_4745_;
goto v_resetjp_4739_;
}
v_resetjp_4739_:
{
lean_object* v___x_4743_; 
if (v_isShared_4741_ == 0)
{
v___x_4743_ = v___x_4740_;
goto v_reusejp_4742_;
}
else
{
lean_object* v_reuseFailAlloc_4744_; 
v_reuseFailAlloc_4744_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4744_, 0, v_a_4738_);
v___x_4743_ = v_reuseFailAlloc_4744_;
goto v_reusejp_4742_;
}
v_reusejp_4742_:
{
return v___x_4743_;
}
}
}
}
}
else
{
lean_object* v___x_4747_; 
lean_dec(v_a_4705_);
lean_inc_ref(v___x_4315_);
v___x_4747_ = l_Lean_Meta_matchNe_x3f(v___x_4315_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_);
if (lean_ptr_tag(v___x_4747_) == 0)
{
lean_object* v_a_4748_; 
v_a_4748_ = lean_ctor_get(v___x_4747_, 0);
lean_inc(v_a_4748_);
lean_dec_ref_known(v___x_4747_, 1);
if (lean_obj_tag(v_a_4748_) == 1)
{
lean_object* v_val_4749_; lean_object* v___x_4751_; uint8_t v_isShared_4752_; uint8_t v_isSharedCheck_4819_; 
v_val_4749_ = lean_ctor_get(v_a_4748_, 0);
v_isSharedCheck_4819_ = !lean_is_exclusive(v_a_4748_);
if (v_isSharedCheck_4819_ == 0)
{
v___x_4751_ = v_a_4748_;
v_isShared_4752_ = v_isSharedCheck_4819_;
goto v_resetjp_4750_;
}
else
{
lean_inc(v_val_4749_);
lean_dec(v_a_4748_);
v___x_4751_ = lean_box(0);
v_isShared_4752_ = v_isSharedCheck_4819_;
goto v_resetjp_4750_;
}
v_resetjp_4750_:
{
lean_object* v_snd_4753_; lean_object* v_fst_4754_; lean_object* v_snd_4755_; lean_object* v___x_4757_; uint8_t v_isShared_4758_; uint8_t v_isSharedCheck_4818_; 
v_snd_4753_ = lean_ctor_get(v_val_4749_, 1);
lean_inc(v_snd_4753_);
lean_dec(v_val_4749_);
v_fst_4754_ = lean_ctor_get(v_snd_4753_, 0);
v_snd_4755_ = lean_ctor_get(v_snd_4753_, 1);
v_isSharedCheck_4818_ = !lean_is_exclusive(v_snd_4753_);
if (v_isSharedCheck_4818_ == 0)
{
v___x_4757_ = v_snd_4753_;
v_isShared_4758_ = v_isSharedCheck_4818_;
goto v_resetjp_4756_;
}
else
{
lean_inc(v_snd_4755_);
lean_inc(v_fst_4754_);
lean_dec(v_snd_4753_);
v___x_4757_ = lean_box(0);
v_isShared_4758_ = v_isSharedCheck_4818_;
goto v_resetjp_4756_;
}
v_resetjp_4756_:
{
lean_object* v___x_4759_; 
lean_inc(v_fst_4754_);
v___x_4759_ = l_Lean_Meta_isExprDefEq(v_fst_4754_, v_snd_4755_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_);
if (lean_ptr_tag(v___x_4759_) == 0)
{
lean_object* v_a_4760_; uint8_t v___x_4761_; 
v_a_4760_ = lean_ctor_get(v___x_4759_, 0);
lean_inc(v_a_4760_);
lean_dec_ref_known(v___x_4759_, 1);
v___x_4761_ = lean_unbox(v_a_4760_);
lean_dec(v_a_4760_);
if (v___x_4761_ == 0)
{
lean_del_object(v___x_4757_);
lean_dec(v_fst_4754_);
lean_del_object(v___x_4751_);
v___y_4590_ = v___y_4700_;
v___y_4591_ = v___y_4701_;
v___y_4592_ = v___y_4702_;
v___y_4593_ = v___y_4703_;
goto v___jp_4589_;
}
else
{
lean_object* v___x_4762_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec_ref(v_config_4249_);
lean_inc(v_mvarId_4250_);
v___x_4762_ = l_Lean_MVarId_getType(v_mvarId_4250_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_);
if (lean_ptr_tag(v___x_4762_) == 0)
{
lean_object* v_a_4763_; lean_object* v___x_4764_; 
v_a_4763_ = lean_ctor_get(v___x_4762_, 0);
lean_inc(v_a_4763_);
lean_dec_ref_known(v___x_4762_, 1);
v___x_4764_ = l_Lean_Meta_mkEqRefl(v_fst_4754_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_);
if (lean_ptr_tag(v___x_4764_) == 0)
{
lean_object* v_a_4765_; lean_object* v___x_4766_; lean_object* v___x_4767_; 
v_a_4765_ = lean_ctor_get(v___x_4764_, 0);
lean_inc(v_a_4765_);
lean_dec_ref_known(v___x_4764_, 1);
v___x_4766_ = l_Lean_LocalDecl_toExpr(v_val_4281_);
v___x_4767_ = l_Lean_Meta_mkAbsurd(v_a_4763_, v_a_4765_, v___x_4766_, v___y_4700_, v___y_4701_, v___y_4702_, v___y_4703_);
if (lean_ptr_tag(v___x_4767_) == 0)
{
lean_object* v_a_4768_; lean_object* v___x_4769_; 
v_a_4768_ = lean_ctor_get(v___x_4767_, 0);
lean_inc(v_a_4768_);
lean_dec_ref_known(v___x_4767_, 1);
v___x_4769_ = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim_spec__0___redArg(v_mvarId_4250_, v_a_4768_, v___y_4701_);
if (lean_ptr_tag(v___x_4769_) == 0)
{
lean_object* v___x_4770_; lean_object* v___x_4772_; 
lean_dec_ref_known(v___x_4769_, 1);
v___x_4770_ = lean_box(v___x_4260_);
if (v_isShared_4752_ == 0)
{
lean_ctor_set(v___x_4751_, 0, v___x_4770_);
v___x_4772_ = v___x_4751_;
goto v_reusejp_4771_;
}
else
{
lean_object* v_reuseFailAlloc_4777_; 
v_reuseFailAlloc_4777_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4777_, 0, v___x_4770_);
v___x_4772_ = v_reuseFailAlloc_4777_;
goto v_reusejp_4771_;
}
v_reusejp_4771_:
{
lean_object* v___x_4774_; 
if (v_isShared_4758_ == 0)
{
lean_ctor_set(v___x_4757_, 1, v___x_4285_);
lean_ctor_set(v___x_4757_, 0, v___x_4772_);
v___x_4774_ = v___x_4757_;
goto v_reusejp_4773_;
}
else
{
lean_object* v_reuseFailAlloc_4776_; 
v_reuseFailAlloc_4776_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4776_, 0, v___x_4772_);
lean_ctor_set(v_reuseFailAlloc_4776_, 1, v___x_4285_);
v___x_4774_ = v_reuseFailAlloc_4776_;
goto v_reusejp_4773_;
}
v_reusejp_4773_:
{
lean_object* v___x_4775_; 
v___x_4775_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4775_, 0, v___x_4774_);
v_a_4267_ = v___x_4775_;
goto v___jp_4266_;
}
}
}
else
{
lean_object* v_a_4778_; lean_object* v___x_4780_; uint8_t v_isShared_4781_; uint8_t v_isSharedCheck_4785_; 
lean_del_object(v___x_4757_);
lean_del_object(v___x_4751_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4778_ = lean_ctor_get(v___x_4769_, 0);
v_isSharedCheck_4785_ = !lean_is_exclusive(v___x_4769_);
if (v_isSharedCheck_4785_ == 0)
{
v___x_4780_ = v___x_4769_;
v_isShared_4781_ = v_isSharedCheck_4785_;
goto v_resetjp_4779_;
}
else
{
lean_inc(v_a_4778_);
lean_dec(v___x_4769_);
v___x_4780_ = lean_box(0);
v_isShared_4781_ = v_isSharedCheck_4785_;
goto v_resetjp_4779_;
}
v_resetjp_4779_:
{
lean_object* v___x_4783_; 
if (v_isShared_4781_ == 0)
{
v___x_4783_ = v___x_4780_;
goto v_reusejp_4782_;
}
else
{
lean_object* v_reuseFailAlloc_4784_; 
v_reuseFailAlloc_4784_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4784_, 0, v_a_4778_);
v___x_4783_ = v_reuseFailAlloc_4784_;
goto v_reusejp_4782_;
}
v_reusejp_4782_:
{
return v___x_4783_;
}
}
}
}
else
{
lean_object* v_a_4786_; lean_object* v___x_4788_; uint8_t v_isShared_4789_; uint8_t v_isSharedCheck_4793_; 
lean_del_object(v___x_4757_);
lean_del_object(v___x_4751_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4786_ = lean_ctor_get(v___x_4767_, 0);
v_isSharedCheck_4793_ = !lean_is_exclusive(v___x_4767_);
if (v_isSharedCheck_4793_ == 0)
{
v___x_4788_ = v___x_4767_;
v_isShared_4789_ = v_isSharedCheck_4793_;
goto v_resetjp_4787_;
}
else
{
lean_inc(v_a_4786_);
lean_dec(v___x_4767_);
v___x_4788_ = lean_box(0);
v_isShared_4789_ = v_isSharedCheck_4793_;
goto v_resetjp_4787_;
}
v_resetjp_4787_:
{
lean_object* v___x_4791_; 
if (v_isShared_4789_ == 0)
{
v___x_4791_ = v___x_4788_;
goto v_reusejp_4790_;
}
else
{
lean_object* v_reuseFailAlloc_4792_; 
v_reuseFailAlloc_4792_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4792_, 0, v_a_4786_);
v___x_4791_ = v_reuseFailAlloc_4792_;
goto v_reusejp_4790_;
}
v_reusejp_4790_:
{
return v___x_4791_;
}
}
}
}
else
{
lean_object* v_a_4794_; lean_object* v___x_4796_; uint8_t v_isShared_4797_; uint8_t v_isSharedCheck_4801_; 
lean_dec(v_a_4763_);
lean_del_object(v___x_4757_);
lean_del_object(v___x_4751_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4794_ = lean_ctor_get(v___x_4764_, 0);
v_isSharedCheck_4801_ = !lean_is_exclusive(v___x_4764_);
if (v_isSharedCheck_4801_ == 0)
{
v___x_4796_ = v___x_4764_;
v_isShared_4797_ = v_isSharedCheck_4801_;
goto v_resetjp_4795_;
}
else
{
lean_inc(v_a_4794_);
lean_dec(v___x_4764_);
v___x_4796_ = lean_box(0);
v_isShared_4797_ = v_isSharedCheck_4801_;
goto v_resetjp_4795_;
}
v_resetjp_4795_:
{
lean_object* v___x_4799_; 
if (v_isShared_4797_ == 0)
{
v___x_4799_ = v___x_4796_;
goto v_reusejp_4798_;
}
else
{
lean_object* v_reuseFailAlloc_4800_; 
v_reuseFailAlloc_4800_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4800_, 0, v_a_4794_);
v___x_4799_ = v_reuseFailAlloc_4800_;
goto v_reusejp_4798_;
}
v_reusejp_4798_:
{
return v___x_4799_;
}
}
}
}
else
{
lean_object* v_a_4802_; lean_object* v___x_4804_; uint8_t v_isShared_4805_; uint8_t v_isSharedCheck_4809_; 
lean_del_object(v___x_4757_);
lean_dec(v_fst_4754_);
lean_del_object(v___x_4751_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
v_a_4802_ = lean_ctor_get(v___x_4762_, 0);
v_isSharedCheck_4809_ = !lean_is_exclusive(v___x_4762_);
if (v_isSharedCheck_4809_ == 0)
{
v___x_4804_ = v___x_4762_;
v_isShared_4805_ = v_isSharedCheck_4809_;
goto v_resetjp_4803_;
}
else
{
lean_inc(v_a_4802_);
lean_dec(v___x_4762_);
v___x_4804_ = lean_box(0);
v_isShared_4805_ = v_isSharedCheck_4809_;
goto v_resetjp_4803_;
}
v_resetjp_4803_:
{
lean_object* v___x_4807_; 
if (v_isShared_4805_ == 0)
{
v___x_4807_ = v___x_4804_;
goto v_reusejp_4806_;
}
else
{
lean_object* v_reuseFailAlloc_4808_; 
v_reuseFailAlloc_4808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4808_, 0, v_a_4802_);
v___x_4807_ = v_reuseFailAlloc_4808_;
goto v_reusejp_4806_;
}
v_reusejp_4806_:
{
return v___x_4807_;
}
}
}
}
}
else
{
lean_object* v_a_4810_; lean_object* v___x_4812_; uint8_t v_isShared_4813_; uint8_t v_isSharedCheck_4817_; 
lean_del_object(v___x_4757_);
lean_dec(v_fst_4754_);
lean_del_object(v___x_4751_);
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4810_ = lean_ctor_get(v___x_4759_, 0);
v_isSharedCheck_4817_ = !lean_is_exclusive(v___x_4759_);
if (v_isSharedCheck_4817_ == 0)
{
v___x_4812_ = v___x_4759_;
v_isShared_4813_ = v_isSharedCheck_4817_;
goto v_resetjp_4811_;
}
else
{
lean_inc(v_a_4810_);
lean_dec(v___x_4759_);
v___x_4812_ = lean_box(0);
v_isShared_4813_ = v_isSharedCheck_4817_;
goto v_resetjp_4811_;
}
v_resetjp_4811_:
{
lean_object* v___x_4815_; 
if (v_isShared_4813_ == 0)
{
v___x_4815_ = v___x_4812_;
goto v_reusejp_4814_;
}
else
{
lean_object* v_reuseFailAlloc_4816_; 
v_reuseFailAlloc_4816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4816_, 0, v_a_4810_);
v___x_4815_ = v_reuseFailAlloc_4816_;
goto v_reusejp_4814_;
}
v_reusejp_4814_:
{
return v___x_4815_;
}
}
}
}
}
}
else
{
lean_dec(v_a_4748_);
v___y_4590_ = v___y_4700_;
v___y_4591_ = v___y_4701_;
v___y_4592_ = v___y_4702_;
v___y_4593_ = v___y_4703_;
goto v___jp_4589_;
}
}
else
{
lean_object* v_a_4820_; lean_object* v___x_4822_; uint8_t v_isShared_4823_; uint8_t v_isSharedCheck_4827_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4820_ = lean_ctor_get(v___x_4747_, 0);
v_isSharedCheck_4827_ = !lean_is_exclusive(v___x_4747_);
if (v_isSharedCheck_4827_ == 0)
{
v___x_4822_ = v___x_4747_;
v_isShared_4823_ = v_isSharedCheck_4827_;
goto v_resetjp_4821_;
}
else
{
lean_inc(v_a_4820_);
lean_dec(v___x_4747_);
v___x_4822_ = lean_box(0);
v_isShared_4823_ = v_isSharedCheck_4827_;
goto v_resetjp_4821_;
}
v_resetjp_4821_:
{
lean_object* v___x_4825_; 
if (v_isShared_4823_ == 0)
{
v___x_4825_ = v___x_4822_;
goto v_reusejp_4824_;
}
else
{
lean_object* v_reuseFailAlloc_4826_; 
v_reuseFailAlloc_4826_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4826_, 0, v_a_4820_);
v___x_4825_ = v_reuseFailAlloc_4826_;
goto v_reusejp_4824_;
}
v_reusejp_4824_:
{
return v___x_4825_;
}
}
}
}
}
else
{
lean_object* v_a_4828_; lean_object* v___x_4830_; uint8_t v_isShared_4831_; uint8_t v_isSharedCheck_4835_; 
lean_dec_ref(v___x_4315_);
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4828_ = lean_ctor_get(v___x_4704_, 0);
v_isSharedCheck_4835_ = !lean_is_exclusive(v___x_4704_);
if (v_isSharedCheck_4835_ == 0)
{
v___x_4830_ = v___x_4704_;
v_isShared_4831_ = v_isSharedCheck_4835_;
goto v_resetjp_4829_;
}
else
{
lean_inc(v_a_4828_);
lean_dec(v___x_4704_);
v___x_4830_ = lean_box(0);
v_isShared_4831_ = v_isSharedCheck_4835_;
goto v_resetjp_4829_;
}
v_resetjp_4829_:
{
lean_object* v___x_4833_; 
if (v_isShared_4831_ == 0)
{
v___x_4833_ = v___x_4830_;
goto v_reusejp_4832_;
}
else
{
lean_object* v_reuseFailAlloc_4834_; 
v_reuseFailAlloc_4834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4834_, 0, v_a_4828_);
v___x_4833_ = v_reuseFailAlloc_4834_;
goto v_reusejp_4832_;
}
v_reusejp_4832_:
{
return v___x_4833_;
}
}
}
}
}
else
{
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4275_ = v___x_4286_;
goto v___jp_4274_;
}
v___jp_4287_:
{
uint8_t v_emptyType_4294_; 
v_emptyType_4294_ = lean_ctor_get_uint8(v_config_4249_, sizeof(void*)*1 + 1);
if (v_emptyType_4294_ == 0)
{
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4275_ = v___x_4286_;
goto v___jp_4274_;
}
else
{
if (v___y_4288_ == 0)
{
if (v___y_4289_ == 0)
{
lean_object* v_searchFuel_4295_; lean_object* v___x_4296_; lean_object* v___x_4297_; 
v_searchFuel_4295_ = lean_ctor_get(v_config_4249_, 0);
v___x_4296_ = l_Lean_LocalDecl_fvarId(v_val_4281_);
lean_dec(v_val_4281_);
lean_inc(v_searchFuel_4295_);
lean_inc(v_mvarId_4250_);
v___x_4297_ = l_Lean_Meta_elimEmptyInductive(v_mvarId_4250_, v___x_4296_, v_searchFuel_4295_, v___y_4290_, v___y_4291_, v___y_4292_, v___y_4293_);
if (lean_ptr_tag(v___x_4297_) == 0)
{
lean_object* v_a_4298_; uint8_t v___x_4299_; 
v_a_4298_ = lean_ctor_get(v___x_4297_, 0);
lean_inc(v_a_4298_);
lean_dec_ref_known(v___x_4297_, 1);
v___x_4299_ = lean_unbox(v_a_4298_);
lean_dec(v_a_4298_);
if (v___x_4299_ == 0)
{
lean_del_object(v___x_4283_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4275_ = v___x_4286_;
goto v___jp_4274_;
}
else
{
lean_object* v___x_4300_; lean_object* v___x_4302_; 
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v___x_4300_ = lean_box(v___x_4260_);
if (v_isShared_4284_ == 0)
{
lean_ctor_set(v___x_4283_, 0, v___x_4300_);
v___x_4302_ = v___x_4283_;
goto v_reusejp_4301_;
}
else
{
lean_object* v_reuseFailAlloc_4305_; 
v_reuseFailAlloc_4305_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4305_, 0, v___x_4300_);
v___x_4302_ = v_reuseFailAlloc_4305_;
goto v_reusejp_4301_;
}
v_reusejp_4301_:
{
lean_object* v___x_4303_; lean_object* v___x_4304_; 
v___x_4303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4303_, 0, v___x_4302_);
lean_ctor_set(v___x_4303_, 1, v___x_4285_);
v___x_4304_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4304_, 0, v___x_4303_);
v_a_4267_ = v___x_4304_;
goto v___jp_4266_;
}
}
}
else
{
lean_object* v_a_4306_; lean_object* v___x_4308_; uint8_t v_isShared_4309_; uint8_t v_isSharedCheck_4313_; 
lean_del_object(v___x_4283_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
lean_dec(v_mvarId_4250_);
lean_dec_ref(v_config_4249_);
v_a_4306_ = lean_ctor_get(v___x_4297_, 0);
v_isSharedCheck_4313_ = !lean_is_exclusive(v___x_4297_);
if (v_isSharedCheck_4313_ == 0)
{
v___x_4308_ = v___x_4297_;
v_isShared_4309_ = v_isSharedCheck_4313_;
goto v_resetjp_4307_;
}
else
{
lean_inc(v_a_4306_);
lean_dec(v___x_4297_);
v___x_4308_ = lean_box(0);
v_isShared_4309_ = v_isSharedCheck_4313_;
goto v_resetjp_4307_;
}
v_resetjp_4307_:
{
lean_object* v___x_4311_; 
if (v_isShared_4309_ == 0)
{
v___x_4311_ = v___x_4308_;
goto v_reusejp_4310_;
}
else
{
lean_object* v_reuseFailAlloc_4312_; 
v_reuseFailAlloc_4312_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4312_, 0, v_a_4306_);
v___x_4311_ = v_reuseFailAlloc_4312_;
goto v_reusejp_4310_;
}
v_reusejp_4310_:
{
return v___x_4311_;
}
}
}
}
else
{
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4275_ = v___x_4286_;
goto v___jp_4274_;
}
}
else
{
lean_del_object(v___x_4283_);
lean_dec(v_val_4281_);
lean_del_object(v___x_4264_);
lean_dec(v_snd_4262_);
v_a_4275_ = v___x_4286_;
goto v___jp_4274_;
}
}
}
}
}
else
{
lean_del_object(v___x_4264_);
v_a_4275_ = v_snd_4262_;
goto v___jp_4274_;
}
v___jp_4266_:
{
lean_object* v___x_4268_; lean_object* v___x_4270_; 
v___x_4268_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4268_, 0, v_a_4267_);
if (v_isShared_4265_ == 0)
{
lean_ctor_set(v___x_4264_, 0, v___x_4268_);
v___x_4270_ = v___x_4264_;
goto v_reusejp_4269_;
}
else
{
lean_object* v_reuseFailAlloc_4272_; 
v_reuseFailAlloc_4272_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4272_, 0, v___x_4268_);
lean_ctor_set(v_reuseFailAlloc_4272_, 1, v_snd_4262_);
v___x_4270_ = v_reuseFailAlloc_4272_;
goto v_reusejp_4269_;
}
v_reusejp_4269_:
{
lean_object* v___x_4271_; 
v___x_4271_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4271_, 0, v___x_4270_);
return v___x_4271_;
}
}
v___jp_4274_:
{
lean_object* v___x_4276_; size_t v___x_4277_; size_t v___x_4278_; lean_object* v___x_4279_; 
v___x_4276_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4276_, 0, v___x_4273_);
lean_ctor_set(v___x_4276_, 1, v_a_4275_);
v___x_4277_ = ((size_t)1ULL);
v___x_4278_ = lean_usize_add(v_i_4253_, v___x_4277_);
v___x_4279_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5_spec__7(v_config_4249_, v_mvarId_4250_, v_as_4251_, v_sz_4252_, v___x_4278_, v___x_4276_, v___y_4255_, v___y_4256_, v___y_4257_, v___y_4258_);
return v___x_4279_;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5___boxed(lean_object* v_config_4909_, lean_object* v_mvarId_4910_, lean_object* v_as_4911_, lean_object* v_sz_4912_, lean_object* v_i_4913_, lean_object* v_b_4914_, lean_object* v___y_4915_, lean_object* v___y_4916_, lean_object* v___y_4917_, lean_object* v___y_4918_, lean_object* v___y_4919_){
_start:
{
size_t v_sz_boxed_4920_; size_t v_i_boxed_4921_; lean_object* v_res_4922_; 
v_sz_boxed_4920_ = lean_unbox_usize(v_sz_4912_);
lean_dec(v_sz_4912_);
v_i_boxed_4921_ = lean_unbox_usize(v_i_4913_);
lean_dec(v_i_4913_);
v_res_4922_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5(v_config_4909_, v_mvarId_4910_, v_as_4911_, v_sz_boxed_4920_, v_i_boxed_4921_, v_b_4914_, v___y_4915_, v___y_4916_, v___y_4917_, v___y_4918_);
lean_dec(v___y_4918_);
lean_dec_ref(v___y_4917_);
lean_dec(v___y_4916_);
lean_dec_ref(v___y_4915_);
lean_dec_ref(v_as_4911_);
return v_res_4922_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(lean_object* v_init_4923_, lean_object* v_config_4924_, lean_object* v_mvarId_4925_, lean_object* v_n_4926_, lean_object* v_b_4927_, lean_object* v___y_4928_, lean_object* v___y_4929_, lean_object* v___y_4930_, lean_object* v___y_4931_){
_start:
{
if (lean_ptr_tag(v_n_4926_) == 0)
{
lean_object* v_cs_4933_; lean_object* v___x_4934_; lean_object* v___x_4935_; size_t v_sz_4936_; size_t v___x_4937_; lean_object* v___x_4938_; 
v_cs_4933_ = lean_ctor_get(v_n_4926_, 0);
v___x_4934_ = lean_box(0);
v___x_4935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4935_, 0, v___x_4934_);
lean_ctor_set(v___x_4935_, 1, v_b_4927_);
v_sz_4936_ = lean_array_size(v_cs_4933_);
v___x_4937_ = ((size_t)0ULL);
v___x_4938_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4(v_init_4923_, v_config_4924_, v_mvarId_4925_, v_cs_4933_, v_sz_4936_, v___x_4937_, v___x_4935_, v___y_4928_, v___y_4929_, v___y_4930_, v___y_4931_);
if (lean_ptr_tag(v___x_4938_) == 0)
{
lean_object* v_a_4939_; lean_object* v___x_4941_; uint8_t v_isShared_4942_; uint8_t v_isSharedCheck_4953_; 
v_a_4939_ = lean_ctor_get(v___x_4938_, 0);
v_isSharedCheck_4953_ = !lean_is_exclusive(v___x_4938_);
if (v_isSharedCheck_4953_ == 0)
{
v___x_4941_ = v___x_4938_;
v_isShared_4942_ = v_isSharedCheck_4953_;
goto v_resetjp_4940_;
}
else
{
lean_inc(v_a_4939_);
lean_dec(v___x_4938_);
v___x_4941_ = lean_box(0);
v_isShared_4942_ = v_isSharedCheck_4953_;
goto v_resetjp_4940_;
}
v_resetjp_4940_:
{
lean_object* v_fst_4943_; 
v_fst_4943_ = lean_ctor_get(v_a_4939_, 0);
if (!lean_is_scalar(v_fst_4943_))
{
lean_object* v_val_4949_; lean_object* v___x_4951_; 
lean_inc_ref(v_fst_4943_);
lean_dec(v_a_4939_);
v_val_4949_ = lean_ctor_get(v_fst_4943_, 0);
lean_inc(v_val_4949_);
lean_dec_ref_known(v_fst_4943_, 1);
if (v_isShared_4942_ == 0)
{
lean_ctor_set(v___x_4941_, 0, v_val_4949_);
v___x_4951_ = v___x_4941_;
goto v_reusejp_4950_;
}
else
{
lean_object* v_reuseFailAlloc_4952_; 
v_reuseFailAlloc_4952_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4952_, 0, v_val_4949_);
v___x_4951_ = v_reuseFailAlloc_4952_;
goto v_reusejp_4950_;
}
v_reusejp_4950_:
{
return v___x_4951_;
}
}
else
{
lean_object* v_snd_4944_; lean_object* v___x_4945_; lean_object* v___x_4947_; 
v_snd_4944_ = lean_ctor_get(v_a_4939_, 1);
lean_inc(v_snd_4944_);
lean_dec(v_a_4939_);
v___x_4945_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4945_, 0, v_snd_4944_);
if (v_isShared_4942_ == 0)
{
lean_ctor_set(v___x_4941_, 0, v___x_4945_);
v___x_4947_ = v___x_4941_;
goto v_reusejp_4946_;
}
else
{
lean_object* v_reuseFailAlloc_4948_; 
v_reuseFailAlloc_4948_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4948_, 0, v___x_4945_);
v___x_4947_ = v_reuseFailAlloc_4948_;
goto v_reusejp_4946_;
}
v_reusejp_4946_:
{
return v___x_4947_;
}
}
}
}
else
{
lean_object* v_a_4954_; lean_object* v___x_4956_; uint8_t v_isShared_4957_; uint8_t v_isSharedCheck_4961_; 
v_a_4954_ = lean_ctor_get(v___x_4938_, 0);
v_isSharedCheck_4961_ = !lean_is_exclusive(v___x_4938_);
if (v_isSharedCheck_4961_ == 0)
{
v___x_4956_ = v___x_4938_;
v_isShared_4957_ = v_isSharedCheck_4961_;
goto v_resetjp_4955_;
}
else
{
lean_inc(v_a_4954_);
lean_dec(v___x_4938_);
v___x_4956_ = lean_box(0);
v_isShared_4957_ = v_isSharedCheck_4961_;
goto v_resetjp_4955_;
}
v_resetjp_4955_:
{
lean_object* v___x_4959_; 
if (v_isShared_4957_ == 0)
{
v___x_4959_ = v___x_4956_;
goto v_reusejp_4958_;
}
else
{
lean_object* v_reuseFailAlloc_4960_; 
v_reuseFailAlloc_4960_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4960_, 0, v_a_4954_);
v___x_4959_ = v_reuseFailAlloc_4960_;
goto v_reusejp_4958_;
}
v_reusejp_4958_:
{
return v___x_4959_;
}
}
}
}
else
{
lean_object* v_vs_4962_; lean_object* v___x_4963_; lean_object* v___x_4964_; size_t v_sz_4965_; size_t v___x_4966_; lean_object* v___x_4967_; 
v_vs_4962_ = lean_ctor_get(v_n_4926_, 0);
v___x_4963_ = lean_box(0);
v___x_4964_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4964_, 0, v___x_4963_);
lean_ctor_set(v___x_4964_, 1, v_b_4927_);
v_sz_4965_ = lean_array_size(v_vs_4962_);
v___x_4966_ = ((size_t)0ULL);
v___x_4967_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__5(v_config_4924_, v_mvarId_4925_, v_vs_4962_, v_sz_4965_, v___x_4966_, v___x_4964_, v___y_4928_, v___y_4929_, v___y_4930_, v___y_4931_);
if (lean_ptr_tag(v___x_4967_) == 0)
{
lean_object* v_a_4968_; lean_object* v___x_4970_; uint8_t v_isShared_4971_; uint8_t v_isSharedCheck_4982_; 
v_a_4968_ = lean_ctor_get(v___x_4967_, 0);
v_isSharedCheck_4982_ = !lean_is_exclusive(v___x_4967_);
if (v_isSharedCheck_4982_ == 0)
{
v___x_4970_ = v___x_4967_;
v_isShared_4971_ = v_isSharedCheck_4982_;
goto v_resetjp_4969_;
}
else
{
lean_inc(v_a_4968_);
lean_dec(v___x_4967_);
v___x_4970_ = lean_box(0);
v_isShared_4971_ = v_isSharedCheck_4982_;
goto v_resetjp_4969_;
}
v_resetjp_4969_:
{
lean_object* v_fst_4972_; 
v_fst_4972_ = lean_ctor_get(v_a_4968_, 0);
if (!lean_is_scalar(v_fst_4972_))
{
lean_object* v_val_4978_; lean_object* v___x_4980_; 
lean_inc_ref(v_fst_4972_);
lean_dec(v_a_4968_);
v_val_4978_ = lean_ctor_get(v_fst_4972_, 0);
lean_inc(v_val_4978_);
lean_dec_ref_known(v_fst_4972_, 1);
if (v_isShared_4971_ == 0)
{
lean_ctor_set(v___x_4970_, 0, v_val_4978_);
v___x_4980_ = v___x_4970_;
goto v_reusejp_4979_;
}
else
{
lean_object* v_reuseFailAlloc_4981_; 
v_reuseFailAlloc_4981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4981_, 0, v_val_4978_);
v___x_4980_ = v_reuseFailAlloc_4981_;
goto v_reusejp_4979_;
}
v_reusejp_4979_:
{
return v___x_4980_;
}
}
else
{
lean_object* v_snd_4973_; lean_object* v___x_4974_; lean_object* v___x_4976_; 
v_snd_4973_ = lean_ctor_get(v_a_4968_, 1);
lean_inc(v_snd_4973_);
lean_dec(v_a_4968_);
v___x_4974_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4974_, 0, v_snd_4973_);
if (v_isShared_4971_ == 0)
{
lean_ctor_set(v___x_4970_, 0, v___x_4974_);
v___x_4976_ = v___x_4970_;
goto v_reusejp_4975_;
}
else
{
lean_object* v_reuseFailAlloc_4977_; 
v_reuseFailAlloc_4977_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4977_, 0, v___x_4974_);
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
lean_object* v_a_4983_; lean_object* v___x_4985_; uint8_t v_isShared_4986_; uint8_t v_isSharedCheck_4990_; 
v_a_4983_ = lean_ctor_get(v___x_4967_, 0);
v_isSharedCheck_4990_ = !lean_is_exclusive(v___x_4967_);
if (v_isSharedCheck_4990_ == 0)
{
v___x_4985_ = v___x_4967_;
v_isShared_4986_ = v_isSharedCheck_4990_;
goto v_resetjp_4984_;
}
else
{
lean_inc(v_a_4983_);
lean_dec(v___x_4967_);
v___x_4985_ = lean_box(0);
v_isShared_4986_ = v_isSharedCheck_4990_;
goto v_resetjp_4984_;
}
v_resetjp_4984_:
{
lean_object* v___x_4988_; 
if (v_isShared_4986_ == 0)
{
v___x_4988_ = v___x_4985_;
goto v_reusejp_4987_;
}
else
{
lean_object* v_reuseFailAlloc_4989_; 
v_reuseFailAlloc_4989_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_4989_, 0, v_a_4983_);
v___x_4988_ = v_reuseFailAlloc_4989_;
goto v_reusejp_4987_;
}
v_reusejp_4987_:
{
return v___x_4988_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4(lean_object* v_init_4991_, lean_object* v_config_4992_, lean_object* v_mvarId_4993_, lean_object* v_as_4994_, size_t v_sz_4995_, size_t v_i_4996_, lean_object* v_b_4997_, lean_object* v___y_4998_, lean_object* v___y_4999_, lean_object* v___y_5000_, lean_object* v___y_5001_){
_start:
{
uint8_t v___x_5003_; 
v___x_5003_ = lean_usize_dec_lt(v_i_4996_, v_sz_4995_);
if (v___x_5003_ == 0)
{
lean_object* v___x_5004_; 
lean_dec(v_mvarId_4993_);
lean_dec_ref(v_config_4992_);
v___x_5004_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5004_, 0, v_b_4997_);
return v___x_5004_;
}
else
{
lean_object* v_snd_5005_; lean_object* v___x_5007_; uint8_t v_isShared_5008_; uint8_t v_isSharedCheck_5039_; 
v_snd_5005_ = lean_ctor_get(v_b_4997_, 1);
v_isSharedCheck_5039_ = !lean_is_exclusive(v_b_4997_);
if (v_isSharedCheck_5039_ == 0)
{
lean_object* v_unused_5040_; 
v_unused_5040_ = lean_ctor_get(v_b_4997_, 0);
lean_dec(v_unused_5040_);
v___x_5007_ = v_b_4997_;
v_isShared_5008_ = v_isSharedCheck_5039_;
goto v_resetjp_5006_;
}
else
{
lean_inc(v_snd_5005_);
lean_dec(v_b_4997_);
v___x_5007_ = lean_box(0);
v_isShared_5008_ = v_isSharedCheck_5039_;
goto v_resetjp_5006_;
}
v_resetjp_5006_:
{
lean_object* v___x_5009_; lean_object* v_a_5010_; lean_object* v___x_5011_; 
v___x_5009_ = lean_box(0);
v_a_5010_ = lean_array_uget_borrowed(v_as_4994_, v_i_4996_);
lean_inc(v_snd_5005_);
lean_inc(v_mvarId_4993_);
lean_inc_ref(v_config_4992_);
v___x_5011_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(v_init_4991_, v_config_4992_, v_mvarId_4993_, v_a_5010_, v_snd_5005_, v___y_4998_, v___y_4999_, v___y_5000_, v___y_5001_);
if (lean_ptr_tag(v___x_5011_) == 0)
{
lean_object* v_a_5012_; lean_object* v___x_5014_; uint8_t v_isShared_5015_; uint8_t v_isSharedCheck_5030_; 
v_a_5012_ = lean_ctor_get(v___x_5011_, 0);
v_isSharedCheck_5030_ = !lean_is_exclusive(v___x_5011_);
if (v_isSharedCheck_5030_ == 0)
{
v___x_5014_ = v___x_5011_;
v_isShared_5015_ = v_isSharedCheck_5030_;
goto v_resetjp_5013_;
}
else
{
lean_inc(v_a_5012_);
lean_dec(v___x_5011_);
v___x_5014_ = lean_box(0);
v_isShared_5015_ = v_isSharedCheck_5030_;
goto v_resetjp_5013_;
}
v_resetjp_5013_:
{
if (lean_obj_tag(v_a_5012_) == 0)
{
lean_object* v___x_5016_; lean_object* v___x_5018_; 
lean_dec(v_mvarId_4993_);
lean_dec_ref(v_config_4992_);
v___x_5016_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5016_, 0, v_a_5012_);
if (v_isShared_5008_ == 0)
{
lean_ctor_set(v___x_5007_, 0, v___x_5016_);
v___x_5018_ = v___x_5007_;
goto v_reusejp_5017_;
}
else
{
lean_object* v_reuseFailAlloc_5022_; 
v_reuseFailAlloc_5022_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5022_, 0, v___x_5016_);
lean_ctor_set(v_reuseFailAlloc_5022_, 1, v_snd_5005_);
v___x_5018_ = v_reuseFailAlloc_5022_;
goto v_reusejp_5017_;
}
v_reusejp_5017_:
{
lean_object* v___x_5020_; 
if (v_isShared_5015_ == 0)
{
lean_ctor_set(v___x_5014_, 0, v___x_5018_);
v___x_5020_ = v___x_5014_;
goto v_reusejp_5019_;
}
else
{
lean_object* v_reuseFailAlloc_5021_; 
v_reuseFailAlloc_5021_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5021_, 0, v___x_5018_);
v___x_5020_ = v_reuseFailAlloc_5021_;
goto v_reusejp_5019_;
}
v_reusejp_5019_:
{
return v___x_5020_;
}
}
}
else
{
lean_object* v_a_5023_; lean_object* v___x_5025_; 
lean_del_object(v___x_5014_);
lean_dec(v_snd_5005_);
v_a_5023_ = lean_ctor_get(v_a_5012_, 0);
lean_inc(v_a_5023_);
lean_dec_ref_known(v_a_5012_, 1);
if (v_isShared_5008_ == 0)
{
lean_ctor_set(v___x_5007_, 1, v_a_5023_);
lean_ctor_set(v___x_5007_, 0, v___x_5009_);
v___x_5025_ = v___x_5007_;
goto v_reusejp_5024_;
}
else
{
lean_object* v_reuseFailAlloc_5029_; 
v_reuseFailAlloc_5029_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5029_, 0, v___x_5009_);
lean_ctor_set(v_reuseFailAlloc_5029_, 1, v_a_5023_);
v___x_5025_ = v_reuseFailAlloc_5029_;
goto v_reusejp_5024_;
}
v_reusejp_5024_:
{
size_t v___x_5026_; size_t v___x_5027_; 
v___x_5026_ = ((size_t)1ULL);
v___x_5027_ = lean_usize_add(v_i_4996_, v___x_5026_);
v_i_4996_ = v___x_5027_;
v_b_4997_ = v___x_5025_;
goto _start;
}
}
}
}
else
{
lean_object* v_a_5031_; lean_object* v___x_5033_; uint8_t v_isShared_5034_; uint8_t v_isSharedCheck_5038_; 
lean_del_object(v___x_5007_);
lean_dec(v_snd_5005_);
lean_dec(v_mvarId_4993_);
lean_dec_ref(v_config_4992_);
v_a_5031_ = lean_ctor_get(v___x_5011_, 0);
v_isSharedCheck_5038_ = !lean_is_exclusive(v___x_5011_);
if (v_isSharedCheck_5038_ == 0)
{
v___x_5033_ = v___x_5011_;
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
else
{
lean_inc(v_a_5031_);
lean_dec(v___x_5011_);
v___x_5033_ = lean_box(0);
v_isShared_5034_ = v_isSharedCheck_5038_;
goto v_resetjp_5032_;
}
v_resetjp_5032_:
{
lean_object* v___x_5036_; 
if (v_isShared_5034_ == 0)
{
v___x_5036_ = v___x_5033_;
goto v_reusejp_5035_;
}
else
{
lean_object* v_reuseFailAlloc_5037_; 
v_reuseFailAlloc_5037_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5037_, 0, v_a_5031_);
v___x_5036_ = v_reuseFailAlloc_5037_;
goto v_reusejp_5035_;
}
v_reusejp_5035_:
{
return v___x_5036_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4___boxed(lean_object* v_init_5041_, lean_object* v_config_5042_, lean_object* v_mvarId_5043_, lean_object* v_as_5044_, lean_object* v_sz_5045_, lean_object* v_i_5046_, lean_object* v_b_5047_, lean_object* v___y_5048_, lean_object* v___y_5049_, lean_object* v___y_5050_, lean_object* v___y_5051_, lean_object* v___y_5052_){
_start:
{
size_t v_sz_boxed_5053_; size_t v_i_boxed_5054_; lean_object* v_res_5055_; 
v_sz_boxed_5053_ = lean_unbox_usize(v_sz_5045_);
lean_dec(v_sz_5045_);
v_i_boxed_5054_ = lean_unbox_usize(v_i_5046_);
lean_dec(v_i_5046_);
v_res_5055_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2_spec__4(v_init_5041_, v_config_5042_, v_mvarId_5043_, v_as_5044_, v_sz_boxed_5053_, v_i_boxed_5054_, v_b_5047_, v___y_5048_, v___y_5049_, v___y_5050_, v___y_5051_);
lean_dec(v___y_5051_);
lean_dec_ref(v___y_5050_);
lean_dec(v___y_5049_);
lean_dec_ref(v___y_5048_);
lean_dec_ref(v_as_5044_);
lean_dec_ref(v_init_5041_);
return v_res_5055_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2___boxed(lean_object* v_init_5056_, lean_object* v_config_5057_, lean_object* v_mvarId_5058_, lean_object* v_n_5059_, lean_object* v_b_5060_, lean_object* v___y_5061_, lean_object* v___y_5062_, lean_object* v___y_5063_, lean_object* v___y_5064_, lean_object* v___y_5065_){
_start:
{
lean_object* v_res_5066_; 
v_res_5066_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(v_init_5056_, v_config_5057_, v_mvarId_5058_, v_n_5059_, v_b_5060_, v___y_5061_, v___y_5062_, v___y_5063_, v___y_5064_);
lean_dec(v___y_5064_);
lean_dec_ref(v___y_5063_);
lean_dec(v___y_5062_);
lean_dec_ref(v___y_5061_);
lean_dec_ref(v_n_5059_);
lean_dec_ref(v_init_5056_);
return v_res_5066_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1(lean_object* v_config_5067_, lean_object* v_mvarId_5068_, lean_object* v_t_5069_, lean_object* v_init_5070_, lean_object* v___y_5071_, lean_object* v___y_5072_, lean_object* v___y_5073_, lean_object* v___y_5074_){
_start:
{
lean_object* v_root_5076_; lean_object* v_tail_5077_; lean_object* v___x_5078_; 
v_root_5076_ = lean_ctor_get(v_t_5069_, 0);
v_tail_5077_ = lean_ctor_get(v_t_5069_, 1);
lean_inc(v_mvarId_5068_);
lean_inc_ref(v_config_5067_);
lean_inc_ref(v_init_5070_);
v___x_5078_ = l_Lean_PersistentArray_forInAux___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__2(v_init_5070_, v_config_5067_, v_mvarId_5068_, v_root_5076_, v_init_5070_, v___y_5071_, v___y_5072_, v___y_5073_, v___y_5074_);
lean_dec_ref(v_init_5070_);
if (lean_ptr_tag(v___x_5078_) == 0)
{
lean_object* v_a_5079_; lean_object* v___x_5081_; uint8_t v_isShared_5082_; uint8_t v_isSharedCheck_5115_; 
v_a_5079_ = lean_ctor_get(v___x_5078_, 0);
v_isSharedCheck_5115_ = !lean_is_exclusive(v___x_5078_);
if (v_isSharedCheck_5115_ == 0)
{
v___x_5081_ = v___x_5078_;
v_isShared_5082_ = v_isSharedCheck_5115_;
goto v_resetjp_5080_;
}
else
{
lean_inc(v_a_5079_);
lean_dec(v___x_5078_);
v___x_5081_ = lean_box(0);
v_isShared_5082_ = v_isSharedCheck_5115_;
goto v_resetjp_5080_;
}
v_resetjp_5080_:
{
if (lean_obj_tag(v_a_5079_) == 0)
{
lean_object* v_a_5083_; lean_object* v___x_5085_; 
lean_dec(v_mvarId_5068_);
lean_dec_ref(v_config_5067_);
v_a_5083_ = lean_ctor_get(v_a_5079_, 0);
lean_inc(v_a_5083_);
lean_dec_ref_known(v_a_5079_, 1);
if (v_isShared_5082_ == 0)
{
lean_ctor_set(v___x_5081_, 0, v_a_5083_);
v___x_5085_ = v___x_5081_;
goto v_reusejp_5084_;
}
else
{
lean_object* v_reuseFailAlloc_5086_; 
v_reuseFailAlloc_5086_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5086_, 0, v_a_5083_);
v___x_5085_ = v_reuseFailAlloc_5086_;
goto v_reusejp_5084_;
}
v_reusejp_5084_:
{
return v___x_5085_;
}
}
else
{
lean_object* v_a_5087_; lean_object* v___x_5088_; lean_object* v___x_5089_; size_t v_sz_5090_; size_t v___x_5091_; lean_object* v___x_5092_; 
lean_del_object(v___x_5081_);
v_a_5087_ = lean_ctor_get(v_a_5079_, 0);
lean_inc(v_a_5087_);
lean_dec_ref_known(v_a_5079_, 1);
v___x_5088_ = lean_box(0);
v___x_5089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5089_, 0, v___x_5088_);
lean_ctor_set(v___x_5089_, 1, v_a_5087_);
v_sz_5090_ = lean_array_size(v_tail_5077_);
v___x_5091_ = ((size_t)0ULL);
v___x_5092_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1_spec__3(v_config_5067_, v_mvarId_5068_, v_tail_5077_, v_sz_5090_, v___x_5091_, v___x_5089_, v___y_5071_, v___y_5072_, v___y_5073_, v___y_5074_);
if (lean_ptr_tag(v___x_5092_) == 0)
{
lean_object* v_a_5093_; lean_object* v___x_5095_; uint8_t v_isShared_5096_; uint8_t v_isSharedCheck_5106_; 
v_a_5093_ = lean_ctor_get(v___x_5092_, 0);
v_isSharedCheck_5106_ = !lean_is_exclusive(v___x_5092_);
if (v_isSharedCheck_5106_ == 0)
{
v___x_5095_ = v___x_5092_;
v_isShared_5096_ = v_isSharedCheck_5106_;
goto v_resetjp_5094_;
}
else
{
lean_inc(v_a_5093_);
lean_dec(v___x_5092_);
v___x_5095_ = lean_box(0);
v_isShared_5096_ = v_isSharedCheck_5106_;
goto v_resetjp_5094_;
}
v_resetjp_5094_:
{
lean_object* v_fst_5097_; 
v_fst_5097_ = lean_ctor_get(v_a_5093_, 0);
if (!lean_is_scalar(v_fst_5097_))
{
lean_object* v_val_5102_; lean_object* v___x_5104_; 
lean_inc_ref(v_fst_5097_);
lean_dec(v_a_5093_);
v_val_5102_ = lean_ctor_get(v_fst_5097_, 0);
lean_inc(v_val_5102_);
lean_dec_ref_known(v_fst_5097_, 1);
if (v_isShared_5096_ == 0)
{
lean_ctor_set(v___x_5095_, 0, v_val_5102_);
v___x_5104_ = v___x_5095_;
goto v_reusejp_5103_;
}
else
{
lean_object* v_reuseFailAlloc_5105_; 
v_reuseFailAlloc_5105_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5105_, 0, v_val_5102_);
v___x_5104_ = v_reuseFailAlloc_5105_;
goto v_reusejp_5103_;
}
v_reusejp_5103_:
{
return v___x_5104_;
}
}
else
{
lean_object* v_snd_5098_; lean_object* v___x_5100_; 
v_snd_5098_ = lean_ctor_get(v_a_5093_, 1);
lean_inc(v_snd_5098_);
lean_dec(v_a_5093_);
if (v_isShared_5096_ == 0)
{
lean_ctor_set(v___x_5095_, 0, v_snd_5098_);
v___x_5100_ = v___x_5095_;
goto v_reusejp_5099_;
}
else
{
lean_object* v_reuseFailAlloc_5101_; 
v_reuseFailAlloc_5101_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5101_, 0, v_snd_5098_);
v___x_5100_ = v_reuseFailAlloc_5101_;
goto v_reusejp_5099_;
}
v_reusejp_5099_:
{
return v___x_5100_;
}
}
}
}
else
{
lean_object* v_a_5107_; lean_object* v___x_5109_; uint8_t v_isShared_5110_; uint8_t v_isSharedCheck_5114_; 
v_a_5107_ = lean_ctor_get(v___x_5092_, 0);
v_isSharedCheck_5114_ = !lean_is_exclusive(v___x_5092_);
if (v_isSharedCheck_5114_ == 0)
{
v___x_5109_ = v___x_5092_;
v_isShared_5110_ = v_isSharedCheck_5114_;
goto v_resetjp_5108_;
}
else
{
lean_inc(v_a_5107_);
lean_dec(v___x_5092_);
v___x_5109_ = lean_box(0);
v_isShared_5110_ = v_isSharedCheck_5114_;
goto v_resetjp_5108_;
}
v_resetjp_5108_:
{
lean_object* v___x_5112_; 
if (v_isShared_5110_ == 0)
{
v___x_5112_ = v___x_5109_;
goto v_reusejp_5111_;
}
else
{
lean_object* v_reuseFailAlloc_5113_; 
v_reuseFailAlloc_5113_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5113_, 0, v_a_5107_);
v___x_5112_ = v_reuseFailAlloc_5113_;
goto v_reusejp_5111_;
}
v_reusejp_5111_:
{
return v___x_5112_;
}
}
}
}
}
}
else
{
lean_object* v_a_5116_; lean_object* v___x_5118_; uint8_t v_isShared_5119_; uint8_t v_isSharedCheck_5123_; 
lean_dec(v_mvarId_5068_);
lean_dec_ref(v_config_5067_);
v_a_5116_ = lean_ctor_get(v___x_5078_, 0);
v_isSharedCheck_5123_ = !lean_is_exclusive(v___x_5078_);
if (v_isSharedCheck_5123_ == 0)
{
v___x_5118_ = v___x_5078_;
v_isShared_5119_ = v_isSharedCheck_5123_;
goto v_resetjp_5117_;
}
else
{
lean_inc(v_a_5116_);
lean_dec(v___x_5078_);
v___x_5118_ = lean_box(0);
v_isShared_5119_ = v_isSharedCheck_5123_;
goto v_resetjp_5117_;
}
v_resetjp_5117_:
{
lean_object* v___x_5121_; 
if (v_isShared_5119_ == 0)
{
v___x_5121_ = v___x_5118_;
goto v_reusejp_5120_;
}
else
{
lean_object* v_reuseFailAlloc_5122_; 
v_reuseFailAlloc_5122_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5122_, 0, v_a_5116_);
v___x_5121_ = v_reuseFailAlloc_5122_;
goto v_reusejp_5120_;
}
v_reusejp_5120_:
{
return v___x_5121_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1___boxed(lean_object* v_config_5124_, lean_object* v_mvarId_5125_, lean_object* v_t_5126_, lean_object* v_init_5127_, lean_object* v___y_5128_, lean_object* v___y_5129_, lean_object* v___y_5130_, lean_object* v___y_5131_, lean_object* v___y_5132_){
_start:
{
lean_object* v_res_5133_; 
v_res_5133_ = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1(v_config_5124_, v_mvarId_5125_, v_t_5126_, v_init_5127_, v___y_5128_, v___y_5129_, v___y_5130_, v___y_5131_);
lean_dec(v___y_5131_);
lean_dec_ref(v___y_5130_);
lean_dec(v___y_5129_);
lean_dec_ref(v___y_5128_);
lean_dec_ref(v_t_5126_);
return v_res_5133_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___lam__0(lean_object* v_mvarId_5134_, lean_object* v___x_5135_, lean_object* v_config_5136_, lean_object* v___y_5137_, lean_object* v___y_5138_, lean_object* v___y_5139_, lean_object* v___y_5140_){
_start:
{
lean_object* v___x_5142_; 
lean_inc(v_mvarId_5134_);
v___x_5142_ = l_Lean_MVarId_checkNotAssigned(v_mvarId_5134_, v___x_5135_, v___y_5137_, v___y_5138_, v___y_5139_, v___y_5140_);
if (lean_ptr_tag(v___x_5142_) == 0)
{
lean_object* v___x_5143_; 
lean_dec_ref_known(v___x_5142_, 1);
lean_inc(v_mvarId_5134_);
v___x_5143_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_nestedFalseElim(v_mvarId_5134_, v___y_5137_, v___y_5138_, v___y_5139_, v___y_5140_);
if (lean_ptr_tag(v___x_5143_) == 0)
{
lean_object* v_a_5144_; lean_object* v___x_5146_; uint8_t v_isShared_5147_; uint8_t v_isSharedCheck_5177_; 
v_a_5144_ = lean_ctor_get(v___x_5143_, 0);
v_isSharedCheck_5177_ = !lean_is_exclusive(v___x_5143_);
if (v_isSharedCheck_5177_ == 0)
{
v___x_5146_ = v___x_5143_;
v_isShared_5147_ = v_isSharedCheck_5177_;
goto v_resetjp_5145_;
}
else
{
lean_inc(v_a_5144_);
lean_dec(v___x_5143_);
v___x_5146_ = lean_box(0);
v_isShared_5147_ = v_isSharedCheck_5177_;
goto v_resetjp_5145_;
}
v_resetjp_5145_:
{
uint8_t v___x_5148_; 
v___x_5148_ = lean_unbox(v_a_5144_);
if (v___x_5148_ == 0)
{
lean_object* v_lctx_5149_; lean_object* v_decls_5150_; lean_object* v___x_5151_; lean_object* v___x_5152_; 
lean_del_object(v___x_5146_);
v_lctx_5149_ = lean_ctor_get(v___y_5137_, 2);
v_decls_5150_ = lean_ctor_get(v_lctx_5149_, 1);
v___x_5151_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_ElimEmptyInductive_elim_spec__2___closed__0));
v___x_5152_ = l_Lean_PersistentArray_forIn___at___00Lean_MVarId_contradictionCore_spec__1(v_config_5136_, v_mvarId_5134_, v_decls_5150_, v___x_5151_, v___y_5137_, v___y_5138_, v___y_5139_, v___y_5140_);
if (lean_ptr_tag(v___x_5152_) == 0)
{
lean_object* v_a_5153_; lean_object* v___x_5155_; uint8_t v_isShared_5156_; uint8_t v_isSharedCheck_5165_; 
v_a_5153_ = lean_ctor_get(v___x_5152_, 0);
v_isSharedCheck_5165_ = !lean_is_exclusive(v___x_5152_);
if (v_isSharedCheck_5165_ == 0)
{
v___x_5155_ = v___x_5152_;
v_isShared_5156_ = v_isSharedCheck_5165_;
goto v_resetjp_5154_;
}
else
{
lean_inc(v_a_5153_);
lean_dec(v___x_5152_);
v___x_5155_ = lean_box(0);
v_isShared_5156_ = v_isSharedCheck_5165_;
goto v_resetjp_5154_;
}
v_resetjp_5154_:
{
lean_object* v_fst_5157_; 
v_fst_5157_ = lean_ctor_get(v_a_5153_, 0);
lean_inc(v_fst_5157_);
lean_dec(v_a_5153_);
if (!lean_is_scalar(v_fst_5157_))
{
lean_object* v_val_5161_; lean_object* v___x_5163_; 
lean_dec(v_a_5144_);
v_val_5161_ = lean_ctor_get(v_fst_5157_, 0);
lean_inc(v_val_5161_);
lean_dec_ref_known(v_fst_5157_, 1);
if (v_isShared_5156_ == 0)
{
lean_ctor_set(v___x_5155_, 0, v_val_5161_);
v___x_5163_ = v___x_5155_;
goto v_reusejp_5162_;
}
else
{
lean_object* v_reuseFailAlloc_5164_; 
v_reuseFailAlloc_5164_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5164_, 0, v_val_5161_);
v___x_5163_ = v_reuseFailAlloc_5164_;
goto v_reusejp_5162_;
}
v_reusejp_5162_:
{
return v___x_5163_;
}
}
else
{
lean_object* v___x_5159_; 
if (v_isShared_5156_ == 0)
{
lean_ctor_set(v___x_5155_, 0, v_a_5144_);
v___x_5159_ = v___x_5155_;
goto v_reusejp_5158_;
}
else
{
lean_object* v_reuseFailAlloc_5160_; 
v_reuseFailAlloc_5160_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5160_, 0, v_a_5144_);
v___x_5159_ = v_reuseFailAlloc_5160_;
goto v_reusejp_5158_;
}
v_reusejp_5158_:
{
return v___x_5159_;
}
}
}
}
else
{
lean_object* v_a_5166_; lean_object* v___x_5168_; uint8_t v_isShared_5169_; uint8_t v_isSharedCheck_5173_; 
lean_dec(v_a_5144_);
v_a_5166_ = lean_ctor_get(v___x_5152_, 0);
v_isSharedCheck_5173_ = !lean_is_exclusive(v___x_5152_);
if (v_isSharedCheck_5173_ == 0)
{
v___x_5168_ = v___x_5152_;
v_isShared_5169_ = v_isSharedCheck_5173_;
goto v_resetjp_5167_;
}
else
{
lean_inc(v_a_5166_);
lean_dec(v___x_5152_);
v___x_5168_ = lean_box(0);
v_isShared_5169_ = v_isSharedCheck_5173_;
goto v_resetjp_5167_;
}
v_resetjp_5167_:
{
lean_object* v___x_5171_; 
if (v_isShared_5169_ == 0)
{
v___x_5171_ = v___x_5168_;
goto v_reusejp_5170_;
}
else
{
lean_object* v_reuseFailAlloc_5172_; 
v_reuseFailAlloc_5172_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5172_, 0, v_a_5166_);
v___x_5171_ = v_reuseFailAlloc_5172_;
goto v_reusejp_5170_;
}
v_reusejp_5170_:
{
return v___x_5171_;
}
}
}
}
else
{
lean_object* v___x_5175_; 
lean_dec_ref(v_config_5136_);
lean_dec(v_mvarId_5134_);
if (v_isShared_5147_ == 0)
{
v___x_5175_ = v___x_5146_;
goto v_reusejp_5174_;
}
else
{
lean_object* v_reuseFailAlloc_5176_; 
v_reuseFailAlloc_5176_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5176_, 0, v_a_5144_);
v___x_5175_ = v_reuseFailAlloc_5176_;
goto v_reusejp_5174_;
}
v_reusejp_5174_:
{
return v___x_5175_;
}
}
}
}
else
{
lean_dec_ref(v_config_5136_);
lean_dec(v_mvarId_5134_);
return v___x_5143_;
}
}
else
{
lean_object* v_a_5178_; lean_object* v___x_5180_; uint8_t v_isShared_5181_; uint8_t v_isSharedCheck_5185_; 
lean_dec_ref(v_config_5136_);
lean_dec(v_mvarId_5134_);
v_a_5178_ = lean_ctor_get(v___x_5142_, 0);
v_isSharedCheck_5185_ = !lean_is_exclusive(v___x_5142_);
if (v_isSharedCheck_5185_ == 0)
{
v___x_5180_ = v___x_5142_;
v_isShared_5181_ = v_isSharedCheck_5185_;
goto v_resetjp_5179_;
}
else
{
lean_inc(v_a_5178_);
lean_dec(v___x_5142_);
v___x_5180_ = lean_box(0);
v_isShared_5181_ = v_isSharedCheck_5185_;
goto v_resetjp_5179_;
}
v_resetjp_5179_:
{
lean_object* v___x_5183_; 
if (v_isShared_5181_ == 0)
{
v___x_5183_ = v___x_5180_;
goto v_reusejp_5182_;
}
else
{
lean_object* v_reuseFailAlloc_5184_; 
v_reuseFailAlloc_5184_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5184_, 0, v_a_5178_);
v___x_5183_ = v_reuseFailAlloc_5184_;
goto v_reusejp_5182_;
}
v_reusejp_5182_:
{
return v___x_5183_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___lam__0___boxed(lean_object* v_mvarId_5186_, lean_object* v___x_5187_, lean_object* v_config_5188_, lean_object* v___y_5189_, lean_object* v___y_5190_, lean_object* v___y_5191_, lean_object* v___y_5192_, lean_object* v___y_5193_){
_start:
{
lean_object* v_res_5194_; 
v_res_5194_ = l_Lean_MVarId_contradictionCore___lam__0(v_mvarId_5186_, v___x_5187_, v_config_5188_, v___y_5189_, v___y_5190_, v___y_5191_, v___y_5192_);
lean_dec(v___y_5192_);
lean_dec_ref(v___y_5191_);
lean_dec(v___y_5190_);
lean_dec_ref(v___y_5189_);
return v_res_5194_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore(lean_object* v_mvarId_5197_, lean_object* v_config_5198_, lean_object* v_a_5199_, lean_object* v_a_5200_, lean_object* v_a_5201_, lean_object* v_a_5202_){
_start:
{
lean_object* v___x_5204_; lean_object* v___f_5205_; lean_object* v___x_5206_; 
v___x_5204_ = ((lean_object*)(l_Lean_MVarId_contradictionCore___closed__0));
lean_inc(v_mvarId_5197_);
v___f_5205_ = lean_alloc_closure((void*)(l_Lean_MVarId_contradictionCore___lam__0___boxed), 8, 3);
lean_closure_set(v___f_5205_, 0, v_mvarId_5197_);
lean_closure_set(v___f_5205_, 1, v___x_5204_);
lean_closure_set(v___f_5205_, 2, v_config_5198_);
v___x_5206_ = l_Lean_MVarId_withContext___at___00Lean_Meta_elimEmptyInductive_spec__1___redArg(v_mvarId_5197_, v___f_5205_, v_a_5199_, v_a_5200_, v_a_5201_, v_a_5202_);
return v___x_5206_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradictionCore___boxed(lean_object* v_mvarId_5207_, lean_object* v_config_5208_, lean_object* v_a_5209_, lean_object* v_a_5210_, lean_object* v_a_5211_, lean_object* v_a_5212_, lean_object* v_a_5213_){
_start:
{
lean_object* v_res_5214_; 
v_res_5214_ = l_Lean_MVarId_contradictionCore(v_mvarId_5207_, v_config_5208_, v_a_5209_, v_a_5210_, v_a_5211_, v_a_5212_);
lean_dec(v_a_5212_);
lean_dec_ref(v_a_5211_);
lean_dec(v_a_5210_);
lean_dec_ref(v_a_5209_);
return v_res_5214_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_5215_, lean_object* v_constName_5216_, lean_object* v___y_5217_, lean_object* v___y_5218_, lean_object* v___y_5219_, lean_object* v___y_5220_){
_start:
{
lean_object* v___x_5222_; 
v___x_5222_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___redArg(v_constName_5216_, v___y_5217_, v___y_5218_, v___y_5219_, v___y_5220_);
return v___x_5222_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_5223_, lean_object* v_constName_5224_, lean_object* v___y_5225_, lean_object* v___y_5226_, lean_object* v___y_5227_, lean_object* v___y_5228_, lean_object* v___y_5229_){
_start:
{
lean_object* v_res_5230_; 
v_res_5230_ = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1(v_00_u03b1_5223_, v_constName_5224_, v___y_5225_, v___y_5226_, v___y_5227_, v___y_5228_);
lean_dec(v___y_5228_);
lean_dec_ref(v___y_5227_);
lean_dec(v___y_5226_);
lean_dec_ref(v___y_5225_);
return v_res_5230_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3(lean_object* v_00_u03b1_5231_, lean_object* v_ref_5232_, lean_object* v_constName_5233_, lean_object* v___y_5234_, lean_object* v___y_5235_, lean_object* v___y_5236_, lean_object* v___y_5237_){
_start:
{
lean_object* v___x_5239_; 
v___x_5239_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___redArg(v_ref_5232_, v_constName_5233_, v___y_5234_, v___y_5235_, v___y_5236_, v___y_5237_);
return v___x_5239_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3___boxed(lean_object* v_00_u03b1_5240_, lean_object* v_ref_5241_, lean_object* v_constName_5242_, lean_object* v___y_5243_, lean_object* v___y_5244_, lean_object* v___y_5245_, lean_object* v___y_5246_, lean_object* v___y_5247_){
_start:
{
lean_object* v_res_5248_; 
v_res_5248_ = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3(v_00_u03b1_5240_, v_ref_5241_, v_constName_5242_, v___y_5243_, v___y_5244_, v___y_5245_, v___y_5246_);
lean_dec(v___y_5246_);
lean_dec_ref(v___y_5245_);
lean_dec(v___y_5244_);
lean_dec_ref(v___y_5243_);
lean_dec(v_ref_5241_);
return v_res_5248_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6(lean_object* v_00_u03b1_5249_, lean_object* v_ref_5250_, lean_object* v_msg_5251_, lean_object* v_declHint_5252_, lean_object* v___y_5253_, lean_object* v___y_5254_, lean_object* v___y_5255_, lean_object* v___y_5256_){
_start:
{
lean_object* v___x_5258_; 
v___x_5258_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___redArg(v_ref_5250_, v_msg_5251_, v_declHint_5252_, v___y_5253_, v___y_5254_, v___y_5255_, v___y_5256_);
return v___x_5258_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03b1_5259_, lean_object* v_ref_5260_, lean_object* v_msg_5261_, lean_object* v_declHint_5262_, lean_object* v___y_5263_, lean_object* v___y_5264_, lean_object* v___y_5265_, lean_object* v___y_5266_, lean_object* v___y_5267_){
_start:
{
lean_object* v_res_5268_; 
v_res_5268_ = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6(v_00_u03b1_5259_, v_ref_5260_, v_msg_5261_, v_declHint_5262_, v___y_5263_, v___y_5264_, v___y_5265_, v___y_5266_);
lean_dec(v___y_5266_);
lean_dec_ref(v___y_5265_);
lean_dec(v___y_5264_);
lean_dec_ref(v___y_5263_);
lean_dec(v_ref_5260_);
return v_res_5268_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12(lean_object* v_msg_5269_, lean_object* v_declHint_5270_, lean_object* v___y_5271_, lean_object* v___y_5272_, lean_object* v___y_5273_, lean_object* v___y_5274_){
_start:
{
lean_object* v___x_5276_; 
v___x_5276_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___redArg(v_msg_5269_, v_declHint_5270_, v___y_5274_);
return v___x_5276_;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12___boxed(lean_object* v_msg_5277_, lean_object* v_declHint_5278_, lean_object* v___y_5279_, lean_object* v___y_5280_, lean_object* v___y_5281_, lean_object* v___y_5282_, lean_object* v___y_5283_){
_start:
{
lean_object* v_res_5284_; 
v_res_5284_ = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__10_spec__12(v_msg_5277_, v_declHint_5278_, v___y_5279_, v___y_5280_, v___y_5281_, v___y_5282_);
lean_dec(v___y_5282_);
lean_dec_ref(v___y_5281_);
lean_dec(v___y_5280_);
lean_dec_ref(v___y_5279_);
return v_res_5284_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11(lean_object* v_00_u03b1_5285_, lean_object* v_ref_5286_, lean_object* v_msg_5287_, lean_object* v___y_5288_, lean_object* v___y_5289_, lean_object* v___y_5290_, lean_object* v___y_5291_){
_start:
{
lean_object* v___x_5293_; 
v___x_5293_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___redArg(v_ref_5286_, v_msg_5287_, v___y_5288_, v___y_5289_, v___y_5290_, v___y_5291_);
return v___x_5293_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11___boxed(lean_object* v_00_u03b1_5294_, lean_object* v_ref_5295_, lean_object* v_msg_5296_, lean_object* v___y_5297_, lean_object* v___y_5298_, lean_object* v___y_5299_, lean_object* v___y_5300_, lean_object* v___y_5301_){
_start:
{
lean_object* v_res_5302_; 
v_res_5302_ = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11(v_00_u03b1_5294_, v_ref_5295_, v_msg_5296_, v___y_5297_, v___y_5298_, v___y_5299_, v___y_5300_);
lean_dec(v___y_5300_);
lean_dec_ref(v___y_5299_);
lean_dec(v___y_5298_);
lean_dec_ref(v___y_5297_);
lean_dec(v_ref_5295_);
return v_res_5302_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14(lean_object* v_00_u03b1_5303_, lean_object* v_msg_5304_, lean_object* v___y_5305_, lean_object* v___y_5306_, lean_object* v___y_5307_, lean_object* v___y_5308_){
_start:
{
lean_object* v___x_5310_; 
v___x_5310_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___redArg(v_msg_5304_, v___y_5305_, v___y_5306_, v___y_5307_, v___y_5308_);
return v___x_5310_;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14___boxed(lean_object* v_00_u03b1_5311_, lean_object* v_msg_5312_, lean_object* v___y_5313_, lean_object* v___y_5314_, lean_object* v___y_5315_, lean_object* v___y_5316_, lean_object* v___y_5317_){
_start:
{
lean_object* v_res_5318_; 
v_res_5318_ = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00Lean_MVarId_contradictionCore_spec__0_spec__0_spec__1_spec__3_spec__6_spec__11_spec__14(v_00_u03b1_5311_, v_msg_5312_, v___y_5313_, v___y_5314_, v___y_5315_, v___y_5316_);
lean_dec(v___y_5316_);
lean_dec_ref(v___y_5315_);
lean_dec(v___y_5314_);
lean_dec_ref(v___y_5313_);
return v_res_5318_;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradiction(lean_object* v_mvarId_5319_, lean_object* v_config_5320_, lean_object* v_a_5321_, lean_object* v_a_5322_, lean_object* v_a_5323_, lean_object* v_a_5324_){
_start:
{
lean_object* v___x_5326_; 
lean_inc(v_mvarId_5319_);
v___x_5326_ = l_Lean_MVarId_contradictionCore(v_mvarId_5319_, v_config_5320_, v_a_5321_, v_a_5322_, v_a_5323_, v_a_5324_);
if (lean_ptr_tag(v___x_5326_) == 0)
{
lean_object* v_a_5327_; lean_object* v___x_5329_; uint8_t v_isShared_5330_; uint8_t v_isSharedCheck_5340_; 
v_a_5327_ = lean_ctor_get(v___x_5326_, 0);
v_isSharedCheck_5340_ = !lean_is_exclusive(v___x_5326_);
if (v_isSharedCheck_5340_ == 0)
{
v___x_5329_ = v___x_5326_;
v_isShared_5330_ = v_isSharedCheck_5340_;
goto v_resetjp_5328_;
}
else
{
lean_inc(v_a_5327_);
lean_dec(v___x_5326_);
v___x_5329_ = lean_box(0);
v_isShared_5330_ = v_isSharedCheck_5340_;
goto v_resetjp_5328_;
}
v_resetjp_5328_:
{
uint8_t v___x_5331_; 
v___x_5331_ = lean_unbox(v_a_5327_);
lean_dec(v_a_5327_);
if (v___x_5331_ == 0)
{
lean_object* v___x_5332_; lean_object* v___x_5333_; lean_object* v___x_5334_; lean_object* v___x_5335_; 
lean_del_object(v___x_5329_);
v___x_5332_ = ((lean_object*)(l_Lean_MVarId_contradictionCore___closed__0));
v___x_5333_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5333_, 0, v_mvarId_5319_);
v___x_5334_ = lean_box(0);
v___x_5335_ = l_Lean_Meta_throwTacticEx___redArg(v___x_5332_, v___x_5333_, v___x_5334_, v_a_5321_, v_a_5322_, v_a_5323_, v_a_5324_);
return v___x_5335_;
}
else
{
lean_object* v___x_5336_; lean_object* v___x_5338_; 
lean_dec(v_mvarId_5319_);
v___x_5336_ = lean_box(0);
if (v_isShared_5330_ == 0)
{
lean_ctor_set(v___x_5329_, 0, v___x_5336_);
v___x_5338_ = v___x_5329_;
goto v_reusejp_5337_;
}
else
{
lean_object* v_reuseFailAlloc_5339_; 
v_reuseFailAlloc_5339_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5339_, 0, v___x_5336_);
v___x_5338_ = v_reuseFailAlloc_5339_;
goto v_reusejp_5337_;
}
v_reusejp_5337_:
{
return v___x_5338_;
}
}
}
}
else
{
lean_object* v_a_5341_; lean_object* v___x_5343_; uint8_t v_isShared_5344_; uint8_t v_isSharedCheck_5348_; 
lean_dec(v_mvarId_5319_);
v_a_5341_ = lean_ctor_get(v___x_5326_, 0);
v_isSharedCheck_5348_ = !lean_is_exclusive(v___x_5326_);
if (v_isSharedCheck_5348_ == 0)
{
v___x_5343_ = v___x_5326_;
v_isShared_5344_ = v_isSharedCheck_5348_;
goto v_resetjp_5342_;
}
else
{
lean_inc(v_a_5341_);
lean_dec(v___x_5326_);
v___x_5343_ = lean_box(0);
v_isShared_5344_ = v_isSharedCheck_5348_;
goto v_resetjp_5342_;
}
v_resetjp_5342_:
{
lean_object* v___x_5346_; 
if (v_isShared_5344_ == 0)
{
v___x_5346_ = v___x_5343_;
goto v_reusejp_5345_;
}
else
{
lean_object* v_reuseFailAlloc_5347_; 
v_reuseFailAlloc_5347_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5347_, 0, v_a_5341_);
v___x_5346_ = v_reuseFailAlloc_5347_;
goto v_reusejp_5345_;
}
v_reusejp_5345_:
{
return v___x_5346_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_contradiction___boxed(lean_object* v_mvarId_5349_, lean_object* v_config_5350_, lean_object* v_a_5351_, lean_object* v_a_5352_, lean_object* v_a_5353_, lean_object* v_a_5354_, lean_object* v_a_5355_){
_start:
{
lean_object* v_res_5356_; 
v_res_5356_ = l_Lean_MVarId_contradiction(v_mvarId_5349_, v_config_5350_, v_a_5351_, v_a_5352_, v_a_5353_, v_a_5354_);
lean_dec(v_a_5354_);
lean_dec_ref(v_a_5353_);
lean_dec(v_a_5352_);
lean_dec_ref(v_a_5351_);
return v_res_5356_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_(){
_start:
{
lean_object* v___x_5419_; uint8_t v___x_5420_; lean_object* v___x_5421_; lean_object* v___x_5422_; 
v___x_5419_ = ((lean_object*)(l_Lean_Meta_ElimEmptyInductive_elim___closed__4));
v___x_5420_ = 0;
v___x_5421_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn___closed__24_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_));
v___x_5422_ = l_Lean_registerTraceClass(v___x_5419_, v___x_5420_, v___x_5421_);
return v___x_5422_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2____boxed(lean_object* v_a_5423_){
_start:
{
lean_object* v_res_5424_; 
v_res_5424_ = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_();
return v_res_5424_;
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
res = l___private_Lean_Meta_Tactic_Contradiction_0__Lean_Meta_initFn_00___x40_Lean_Meta_Tactic_Contradiction_911661800____hygCtx___hyg_2_();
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
