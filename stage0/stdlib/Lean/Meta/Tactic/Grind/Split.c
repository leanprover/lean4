// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Split
// Imports: public import Lean.Meta.Tactic.Grind.Action public import Lean.Meta.Tactic.Grind.Anchor import Lean.Meta.Tactic.Grind.Intro import Lean.Meta.Tactic.Grind.Util import Lean.Meta.Tactic.Grind.CasesMatch import Lean.Meta.Tactic.Grind.Internalize import Init.Data.List.MapIdx import Init.Grind.Util import Init.Omega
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
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_shift_right(uint64_t, uint64_t);
lean_object* lean_array_get_size(lean_object*);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_land(size_t, size_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* lean_nat_div(lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_array_propagate_mark(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
uint8_t l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_isMatcherAppCore(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_cases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_saveCases___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l_Lean_Expr_getRevArg_x21(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_isIte(lean_object*);
uint8_t l_Lean_Meta_Grind_isDIte(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_isMorallyIff(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_casesMatch(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getGeneration___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SplitInfo_source(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_saveSplitDiagInfo___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_markCaseSplitAsResolved(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_mul(size_t, size_t);
uint64_t l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(lean_object*, lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_mk_thunk(lean_object*);
lean_object* lean_thunk_get_own(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqFalse___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFVar(lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isResolvedCaseSplit___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_isMatcherAppCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Match_MatcherInfo_numAlts(lean_object*);
struct lean_results_1 l_Lean_Meta_isInductivePredicate_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* l_instDecidableEqNat___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
uint8_t l_List_elem___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
uint64_t l_Lean_Expr_hash(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_structEq(lean_object*, lean_object*);
lean_object* lean_obj_tag_nat(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_assertAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isInconsistent___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_checkMaxCaseSplit___redArg(lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_SplitInfo_getGeneration___redArg(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getAnchorRefs___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_SplitInfo_getAnchor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_AnchorRef_matches(lean_object*, uint64_t);
struct lean_results_1 l_Lean_Meta_Grind_cheapCasesOnly___redArg(lean_object*);
lean_object* l_Lean_Meta_Grind_SplitInfo_getExpr(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Action_intros___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_andThen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Goal_mkAuxMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
uint8_t l_Lean_Meta_Grind_SplitInfo_beq(lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkAnchorSyntax___redArg(lean_object*, uint64_t, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_mkNumLit(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_mkGrindNext___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getHoistedDecls___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkHoistedDecls(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_SplitInfo_getAnchor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_setIntroBase(lean_object*, uint64_t);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getProofInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasSyntheticSorry(lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
lean_object* l_List_zipIdxTR___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkBVar(lean_object*);
lean_object* l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvarId_x21(lean_object*);
uint8_t l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
lean_object* l_Lean_Expr_getNumHeadLambdas(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
lean_object* l_Lean_MetavarContext_getExprAssignmentCore_x3f(lean_object*, lean_object*);
lean_object* l_Lean_Expr_beta(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_checkSeqAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_saveState___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_mkHoistedDecls___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assignFalseProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_SavedState_restore___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Array_extract___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkExpectedPropHint(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_withHoistedDecls___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_getGeneration(lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
lean_object* l_Repr_addAppParen(lean_object*, lean_object*);
lean_object* l_Bool_repr___redArg(uint8_t);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_resolved_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_resolved_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_notReady_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_notReady_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ready_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ready_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instInhabitedSplitStatus_default;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instInhabitedSplitStatus;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_instBEqSplitStatus_beq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instBEqSplitStatus_beq___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_instBEqSplitStatus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_instBEqSplitStatus_beq___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_instBEqSplitStatus___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_instBEqSplitStatus___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_instBEqSplitStatus = (const lean_object*)&l_Lean_Meta_Grind_instBEqSplitStatus___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Meta.Grind.SplitStatus.notReady"};
static const lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__0_value)}};
static const lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 37, .m_capacity = 37, .m_length = 36, .m_data = "Lean.Meta.Grind.SplitStatus.resolved"};
static const lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__2_value)}};
static const lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__3_value;
static lean_once_cell_t l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4;
static lean_once_cell_t l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5;
static const lean_string_object l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "Lean.Meta.Grind.SplitStatus.ready"};
static const lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__6_value;
static const lean_ctor_object l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__6_value)}};
static const lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 5}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__7_value),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__8_value;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___boxed(lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_instReprSplitStatus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_instReprSplitStatus_repr___boxed, .m_arity = 2, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_instReprSplitStatus___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_instReprSplitStatus = (const lean_object*)&l_Lean_Meta_Grind_instReprSplitStatus___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___redArg(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__1;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "cannot perform case-split on "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = ", unexpected type"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "split"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__5_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__6_value),LEAN_SCALAR_PTR_LITERAL(26, 217, 152, 239, 89, 139, 148, 201)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__8 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__8_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__8_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__9 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__9_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "split resolved: "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__11 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__11_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__12;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Not"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__13 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__13_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__13_value),LEAN_SCALAR_PTR_LITERAL(185, 11, 203, 55, 27, 192, 137, 230)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__14 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__14_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "And"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__15 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__15_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__15_value),LEAN_SCALAR_PTR_LITERAL(49, 220, 212, 156, 122, 214, 55, 135)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__16 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__16_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Or"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__17 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__17_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__17_value),LEAN_SCALAR_PTR_LITERAL(34, 237, 162, 225, 217, 98, 205, 196)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__18 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__18_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__19 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__19_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__19_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__20 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__20_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__1(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__1___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__0;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__4_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__6_value),LEAN_SCALAR_PTR_LITERAL(5, 59, 213, 47, 128, 196, 59, 0)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__1_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 22, .m_capacity = 22, .m_length = 21, .m_data = "may be irrelevant\na: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__3_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__4;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "\nb: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__5 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__5_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__6;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "\neq: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__7 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__7_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__8;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\narg_a: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__9 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__9_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__10;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "\narg_b: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__11 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__11_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__12;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ", gen: "};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__13 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__13_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__14;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkSplitInfoArgStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkSplitInfoArgStatus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___boxed(lean_object**);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkSplitStatusCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkSplitStatusCore___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkSplitStatus(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkSplitStatus___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_none_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_none_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_some_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_some_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs_spec__0(uint64_t, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "checking: "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "em"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__2_value),LEAN_SCALAR_PTR_LITERAL(150, 105, 99, 67, 143, 55, 153, 109)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__3_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__4;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "of_eq_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__0_value),LEAN_SCALAR_PTR_LITERAL(111, 180, 29, 33, 135, 171, 75, 7)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__2;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "of_eq_eq_true"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__3_value),LEAN_SCALAR_PTR_LITERAL(115, 242, 111, 233, 108, 43, 191, 0)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__5;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "or_of_and_eq_false"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__6_value),LEAN_SCALAR_PTR_LITERAL(64, 20, 245, 101, 69, 170, 96, 179)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__7_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__8;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint64_t l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___lam__0___boxed(lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___lam__0___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor = (const lean_object*)&l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___redArg(lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8_spec__10___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___redArg(uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___redArg(uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___redArg(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__0;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__1;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__2;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0___closed__0 = (const lean_object*)&l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getSplitCandidateAnchors(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getSplitCandidateAnchors___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3(lean_object*, lean_object*, uint64_t);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4(lean_object*, lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6(lean_object*, uint64_t, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8(lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8_spec__10(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkSplitAnchorRefInfo___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkSplitAnchorRefInfo___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___redArg(uint64_t, uint64_t, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_mkSplitAnchorRefInfo___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_mkSplitAnchorRefInfo___lam__0___boxed, .m_arity = 12, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_mkSplitAnchorRefInfo___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_mkSplitAnchorRefInfo___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_mkSplitAnchorRefInfo___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_mkSplitAnchorRefInfo___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_mkSplitAnchorRefInfo___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkSplitAnchorRefInfo(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkSplitAnchorRefInfo___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0(uint64_t, uint64_t, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___boxed(lean_object**);
static const lean_string_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "cases"};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 233, 158, 17, 45, 135, 214, 137)}};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3_value;
static const lean_string_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "grind_ref__/__"};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__4_value;
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(163, 78, 76, 1, 128, 192, 165, 233)}};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5_value;
static const lean_string_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__6 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__6_value;
static const lean_string_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grind_ref_"};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__7 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__7_value;
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__7_value),LEAN_SCALAR_PTR_LITERAL(236, 234, 46, 225, 9, 69, 165, 154)}};
static const lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8 = (const lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "id"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 78, 141, 85, 50, 255, 216, 83)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "casesOn"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__3_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__3_value),LEAN_SCALAR_PTR_LITERAL(214, 82, 43, 49, 91, 105, 112, 84)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__4_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "elim"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__5_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__6_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__6_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__5_value),LEAN_SCALAR_PTR_LITERAL(51, 114, 54, 50, 40, 156, 62, 47)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_lambdaBody(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_lambdaBody___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__3(lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "next"};
static const lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__0 = (const lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__0_value;
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value_aux_3),((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(122, 67, 127, 148, 132, 17, 131, 108)}};
static const lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1 = (const lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1_value;
static const lean_string_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 7, .m_data = "grind·_"};
static const lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__2 = (const lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__2_value;
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value_aux_3),((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__2_value),LEAN_SCALAR_PTR_LITERAL(27, 208, 22, 131, 194, 122, 241, 171)}};
static const lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3 = (const lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3_value;
static const lean_string_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "grindSeq"};
static const lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__4 = (const lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__4_value;
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value_aux_3),((lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__4_value),LEAN_SCALAR_PTR_LITERAL(158, 229, 98, 59, 247, 194, 34, 174)}};
static const lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5 = (const lean_object*)&l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5_value;
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___boxed(lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "done"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(75, 96, 222, 221, 183, 249, 85, 65)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "grind_<;>_"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value_aux_3),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(104, 7, 229, 204, 205, 179, 221, 240)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "<;>"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__4_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__1(lean_object*, lean_object*, lean_object*, size_t, size_t);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts___boxed(lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Action_isSorryAlt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "sorry"};
static const lean_object* l_Lean_Meta_Grind_Action_isSorryAlt___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_isSorryAlt___closed__0_value;
static const lean_ctor_object l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value_aux_3 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__1_value),LEAN_SCALAR_PTR_LITERAL(148, 105, 19, 51, 118, 250, 248, 43)}};
static const lean_ctor_object l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value_aux_3),((lean_object*)&l_Lean_Meta_Grind_Action_isSorryAlt___closed__0_value),LEAN_SCALAR_PTR_LITERAL(129, 71, 141, 15, 124, 86, 0, 175)}};
static const lean_object* l_Lean_Meta_Grind_Action_isSorryAlt___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_isSorryAlt___closed__1_value;
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Action_isSorryAlt(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_isSorryAlt___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = ", generation: "};
static const lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__0_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00Lean_Meta_Grind_Action_splitCore_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00Lean_Meta_Grind_Action_splitCore_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___closed__0_value;
static const lean_array_object l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitNext___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitNext___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitNext___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitNext___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitNext___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitNext___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Action_splitNext___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_splitNext___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Action_splitNext___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_splitNext___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitNext(uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitNext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l_Lean_Meta_Grind_SplitStatus_ctorIdx___impl(v_x_3_);
lean_dec(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
if (lean_obj_tag(v_t_5_) == 2)
{
lean_object* v_numCases_7_; uint8_t v_isRec_8_; uint8_t v_tryPostpone_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; 
v_numCases_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_numCases_7_);
v_isRec_8_ = lean_ctor_get_uint8(v_t_5_, sizeof(void*)*1);
v_tryPostpone_9_ = lean_ctor_get_uint8(v_t_5_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v_t_5_, 1);
v___x_10_ = lean_box(v_isRec_8_);
v___x_11_ = lean_box(v_tryPostpone_9_);
v___x_12_ = lean_apply_3(v_k_6_, v_numCases_7_, v___x_10_, v___x_11_);
return v___x_12_;
}
else
{
lean_dec(v_t_5_);
return v_k_6_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorElim(lean_object* v_motive_13_, lean_object* v_ctorIdx_14_, lean_object* v_t_15_, lean_object* v_h_16_, lean_object* v_k_17_){
_start:
{
lean_object* v___x_18_; 
v___x_18_ = l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(v_t_15_, v_k_17_);
return v___x_18_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ctorElim___boxed(lean_object* v_motive_19_, lean_object* v_ctorIdx_20_, lean_object* v_t_21_, lean_object* v_h_22_, lean_object* v_k_23_){
_start:
{
lean_object* v_res_24_; 
v_res_24_ = l_Lean_Meta_Grind_SplitStatus_ctorElim(v_motive_19_, v_ctorIdx_20_, v_t_21_, v_h_22_, v_k_23_);
lean_dec(v_ctorIdx_20_);
return v_res_24_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_resolved_elim___redArg(lean_object* v_t_25_, lean_object* v_resolved_26_){
_start:
{
lean_object* v___x_27_; 
v___x_27_ = l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(v_t_25_, v_resolved_26_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_resolved_elim(lean_object* v_motive_28_, lean_object* v_t_29_, lean_object* v_h_30_, lean_object* v_resolved_31_){
_start:
{
lean_object* v___x_32_; 
v___x_32_ = l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(v_t_29_, v_resolved_31_);
return v___x_32_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_notReady_elim___redArg(lean_object* v_t_33_, lean_object* v_notReady_34_){
_start:
{
lean_object* v___x_35_; 
v___x_35_ = l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(v_t_33_, v_notReady_34_);
return v___x_35_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_notReady_elim(lean_object* v_motive_36_, lean_object* v_t_37_, lean_object* v_h_38_, lean_object* v_notReady_39_){
_start:
{
lean_object* v___x_40_; 
v___x_40_ = l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(v_t_37_, v_notReady_39_);
return v___x_40_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ready_elim___redArg(lean_object* v_t_41_, lean_object* v_ready_42_){
_start:
{
lean_object* v___x_43_; 
v___x_43_ = l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(v_t_41_, v_ready_42_);
return v___x_43_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitStatus_ready_elim(lean_object* v_motive_44_, lean_object* v_t_45_, lean_object* v_h_46_, lean_object* v_ready_47_){
_start:
{
lean_object* v___x_48_; 
v___x_48_ = l_Lean_Meta_Grind_SplitStatus_ctorElim___redArg(v_t_45_, v_ready_47_);
return v___x_48_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedSplitStatus_default(void){
_start:
{
lean_object* v___x_49_; 
v___x_49_ = lean_box(0);
return v___x_49_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedSplitStatus(void){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = lean_box(0);
return v___x_50_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_instBEqSplitStatus_beq(lean_object* v_x_51_, lean_object* v_x_52_){
_start:
{
if (!lean_is_scalar(v_x_51_))
{
if (lean_obj_tag(v_x_52_) == 2)
{
lean_object* v_numCases_57_; uint8_t v_isRec_58_; uint8_t v_tryPostpone_59_; lean_object* v_numCases_60_; uint8_t v_isRec_61_; uint8_t v_tryPostpone_62_; uint8_t v___y_64_; uint8_t v___x_65_; 
v_numCases_57_ = lean_ctor_get(v_x_51_, 0);
v_isRec_58_ = lean_ctor_get_uint8(v_x_51_, sizeof(void*)*1);
v_tryPostpone_59_ = lean_ctor_get_uint8(v_x_51_, sizeof(void*)*1 + 1);
v_numCases_60_ = lean_ctor_get(v_x_52_, 0);
v_isRec_61_ = lean_ctor_get_uint8(v_x_52_, sizeof(void*)*1);
v_tryPostpone_62_ = lean_ctor_get_uint8(v_x_52_, sizeof(void*)*1 + 1);
v___x_65_ = lean_nat_dec_eq(v_numCases_57_, v_numCases_60_);
if (v___x_65_ == 0)
{
return v___x_65_;
}
else
{
if (v_isRec_61_ == 0)
{
if (v_isRec_58_ == 0)
{
v___y_64_ = v___x_65_;
goto v___jp_63_;
}
else
{
return v_isRec_61_;
}
}
else
{
if (v_isRec_58_ == 0)
{
return v_isRec_58_;
}
else
{
v___y_64_ = v_isRec_58_;
goto v___jp_63_;
}
}
}
v___jp_63_:
{
if (v_tryPostpone_62_ == 0)
{
if (v_tryPostpone_59_ == 0)
{
return v___y_64_;
}
else
{
return v_tryPostpone_62_;
}
}
else
{
return v_tryPostpone_59_;
}
}
}
else
{
uint8_t v___x_66_; 
v___x_66_ = 0;
return v___x_66_;
}
}
else
switch(lean_unbox(v_x_51_))
{
case 0:
{
if (lean_obj_tag(v_x_52_) == 0)
{
uint8_t v___x_53_; 
v___x_53_ = 1;
return v___x_53_;
}
else
{
uint8_t v___x_54_; 
v___x_54_ = 0;
return v___x_54_;
}
}
case 1:
{
if (lean_obj_tag(v_x_52_) == 1)
{
uint8_t v___x_55_; 
v___x_55_ = 1;
return v___x_55_;
}
else
{
uint8_t v___x_56_; 
v___x_56_ = 0;
return v___x_56_;
}
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instBEqSplitStatus_beq___boxed(lean_object* v_x_67_, lean_object* v_x_68_){
_start:
{
uint8_t v_res_69_; lean_object* v_r_70_; 
v_res_69_ = l_Lean_Meta_Grind_instBEqSplitStatus_beq(v_x_67_, v_x_68_);
lean_dec(v_x_68_);
lean_dec(v_x_67_);
v_r_70_ = lean_box(v_res_69_);
return v_r_70_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4(void){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; 
v___x_79_ = lean_unsigned_to_nat(2u);
v___x_80_ = lean_nat_to_int(v___x_79_);
return v___x_80_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5(void){
_start:
{
lean_object* v___x_81_; lean_object* v___x_82_; 
v___x_81_ = lean_unsigned_to_nat(1u);
v___x_82_ = lean_nat_to_int(v___x_81_);
return v___x_82_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr(lean_object* v_x_89_, lean_object* v_prec_90_){
_start:
{
lean_object* v___y_92_; lean_object* v___y_99_; 
if (!lean_is_scalar(v_x_89_))
{
lean_object* v_numCases_113_; uint8_t v_isRec_114_; uint8_t v_tryPostpone_115_; lean_object* v___y_117_; lean_object* v___x_133_; uint8_t v___x_134_; 
v_numCases_113_ = lean_ctor_get(v_x_89_, 0);
v_isRec_114_ = lean_ctor_get_uint8(v_x_89_, sizeof(void*)*1);
v_tryPostpone_115_ = lean_ctor_get_uint8(v_x_89_, sizeof(void*)*1 + 1);
v___x_133_ = lean_unsigned_to_nat(1024u);
v___x_134_ = lean_nat_dec_le(v___x_133_, v_prec_90_);
if (v___x_134_ == 0)
{
lean_object* v___x_135_; 
v___x_135_ = lean_obj_once(&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4, &l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4_once, _init_l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4);
v___y_117_ = v___x_135_;
goto v___jp_116_;
}
else
{
lean_object* v___x_136_; 
v___x_136_ = lean_obj_once(&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5, &l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5_once, _init_l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5);
v___y_117_ = v___x_136_;
goto v___jp_116_;
}
v___jp_116_:
{
lean_object* v___x_118_; lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; lean_object* v___x_127_; lean_object* v___x_128_; lean_object* v___x_129_; uint8_t v___x_130_; lean_object* v___x_131_; lean_object* v___x_132_; 
v___x_118_ = lean_box(1);
v___x_119_ = ((lean_object*)(l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__8));
v___x_120_ = l_Nat_reprFast(v_numCases_113_);
v___x_121_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_121_, 0, v___x_120_);
v___x_122_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_122_, 0, v___x_119_);
lean_ctor_set(v___x_122_, 1, v___x_121_);
v___x_123_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_123_, 0, v___x_122_);
lean_ctor_set(v___x_123_, 1, v___x_118_);
v___x_124_ = l_Bool_repr___redArg(v_isRec_114_);
v___x_125_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_125_, 0, v___x_123_);
lean_ctor_set(v___x_125_, 1, v___x_124_);
v___x_126_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_126_, 0, v___x_125_);
lean_ctor_set(v___x_126_, 1, v___x_118_);
v___x_127_ = l_Bool_repr___redArg(v_tryPostpone_115_);
v___x_128_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_128_, 0, v___x_126_);
lean_ctor_set(v___x_128_, 1, v___x_127_);
lean_inc(v___y_117_);
v___x_129_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_129_, 0, v___y_117_);
lean_ctor_set(v___x_129_, 1, v___x_128_);
v___x_130_ = 0;
v___x_131_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_131_, 0, v___x_129_);
lean_ctor_set_uint8(v___x_131_, sizeof(void*)*1, v___x_130_);
v___x_132_ = l_Repr_addAppParen(v___x_131_, v_prec_90_);
return v___x_132_;
}
}
else
switch(lean_unbox(v_x_89_))
{
case 0:
{
lean_object* v___x_105_; uint8_t v___x_106_; 
v___x_105_ = lean_unsigned_to_nat(1024u);
v___x_106_ = lean_nat_dec_le(v___x_105_, v_prec_90_);
if (v___x_106_ == 0)
{
lean_object* v___x_107_; 
v___x_107_ = lean_obj_once(&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4, &l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4_once, _init_l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4);
v___y_99_ = v___x_107_;
goto v___jp_98_;
}
else
{
lean_object* v___x_108_; 
v___x_108_ = lean_obj_once(&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5, &l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5_once, _init_l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5);
v___y_99_ = v___x_108_;
goto v___jp_98_;
}
}
case 1:
{
lean_object* v___x_109_; uint8_t v___x_110_; 
v___x_109_ = lean_unsigned_to_nat(1024u);
v___x_110_ = lean_nat_dec_le(v___x_109_, v_prec_90_);
if (v___x_110_ == 0)
{
lean_object* v___x_111_; 
v___x_111_ = lean_obj_once(&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4, &l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4_once, _init_l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__4);
v___y_92_ = v___x_111_;
goto v___jp_91_;
}
else
{
lean_object* v___x_112_; 
v___x_112_ = lean_obj_once(&l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5, &l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5_once, _init_l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__5);
v___y_92_ = v___x_112_;
goto v___jp_91_;
}
}
default: LEAN_UNREACHABLE();
}
v___jp_91_:
{
lean_object* v___x_93_; lean_object* v___x_94_; uint8_t v___x_95_; lean_object* v___x_96_; lean_object* v___x_97_; 
v___x_93_ = ((lean_object*)(l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__1));
lean_inc(v___y_92_);
v___x_94_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_94_, 0, v___y_92_);
lean_ctor_set(v___x_94_, 1, v___x_93_);
v___x_95_ = 0;
v___x_96_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_96_, 0, v___x_94_);
lean_ctor_set_uint8(v___x_96_, sizeof(void*)*1, v___x_95_);
v___x_97_ = l_Repr_addAppParen(v___x_96_, v_prec_90_);
return v___x_97_;
}
v___jp_98_:
{
lean_object* v___x_100_; lean_object* v___x_101_; uint8_t v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; 
v___x_100_ = ((lean_object*)(l_Lean_Meta_Grind_instReprSplitStatus_repr___closed__3));
lean_inc(v___y_99_);
v___x_101_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_101_, 0, v___y_99_);
lean_ctor_set(v___x_101_, 1, v___x_100_);
v___x_102_ = 0;
v___x_103_ = lean_alloc_ctor(6, 1, 1);
lean_ctor_set(v___x_103_, 0, v___x_101_);
lean_ctor_set_uint8(v___x_103_, sizeof(void*)*1, v___x_102_);
v___x_104_ = l_Repr_addAppParen(v___x_103_, v_prec_90_);
return v___x_104_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instReprSplitStatus_repr___boxed(lean_object* v_x_137_, lean_object* v_prec_138_){
_start:
{
lean_object* v_res_139_; 
v_res_139_ = l_Lean_Meta_Grind_instReprSplitStatus_repr(v_x_137_, v_prec_138_);
lean_dec(v_prec_138_);
lean_dec(v_x_137_);
return v_res_139_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___redArg(lean_object* v_c_142_, lean_object* v_a_143_, lean_object* v_a_144_, lean_object* v_a_145_, lean_object* v_a_146_, lean_object* v_a_147_, lean_object* v_a_148_){
_start:
{
lean_object* v___y_153_; uint8_t v___y_154_; 
lean_inc_ref(v_c_142_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_c_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_);
v___y_153_ = _res.v0;
v___y_154_ = _res.v1;
}
if (v___y_154_ == 0)
{
uint8_t v___x_155_; 
v___x_155_ = lean_unbox(v___y_153_);
lean_dec(v___y_153_);
if (v___x_155_ == 0)
{
lean_object* v___y_156_; uint8_t v___y_157_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_c_142_, v_a_143_, v_a_144_, v_a_145_, v_a_146_, v_a_147_, v_a_148_);
v___y_156_ = _res.v0;
v___y_157_ = _res.v1;
}
if (v___y_157_ == 0)
{
uint8_t v___x_158_; 
v___x_158_ = lean_unbox(v___y_156_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; uint8_t v___x_161_; uint8_t v___x_162_; uint8_t v_tag_163_; 
v___x_159_ = lean_unsigned_to_nat(2u);
v___x_160_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_160_, 0, v___x_159_);
v___x_161_ = lean_unbox(v___y_156_);
lean_ctor_set_uint8(v___x_160_, sizeof(void*)*1, v___x_161_);
v___x_162_ = lean_unbox(v___y_156_);
lean_dec(v___y_156_);
lean_ctor_set_uint8(v___x_160_, sizeof(void*)*1 + 1, v___x_162_);
v_tag_163_ = 0;
struct lean_results_1 _res = {v___x_160_, v_tag_163_};
return _res;
}
else
{
lean_dec(v___y_156_);
goto v___jp_150_;
}
}
else
{
uint8_t v_tag_164_; 
v_tag_164_ = 1;
struct lean_results_1 _res = {v___y_156_, v_tag_164_};
return _res;
}
}
else
{
lean_dec_ref(v_c_142_);
goto v___jp_150_;
}
}
else
{
uint8_t v_tag_165_; 
lean_dec_ref(v_c_142_);
v_tag_165_ = 1;
struct lean_results_1 _res = {v___y_153_, v_tag_165_};
return _res;
}
v___jp_150_:
{
lean_object* v___x_151_; uint8_t v_tag_152_; 
v___x_151_ = lean_box(0);
v_tag_152_ = 0;
struct lean_results_1 _res = {v___x_151_, v_tag_152_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___redArg___boxed(lean_object* v_c_166_, lean_object* v_a_167_, lean_object* v_a_168_, lean_object* v_a_169_, lean_object* v_a_170_, lean_object* v_a_171_, lean_object* v_a_172_, lean_object* v_a_173_){
_start:
{
lean_object* v_res_174_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___redArg(v_c_166_, v_a_167_, v_a_168_, v_a_169_, v_a_170_, v_a_171_, v_a_172_);
v_res_174_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_174_, 0, _res.v0);
}
lean_dec(v_a_172_);
lean_dec_ref(v_a_171_);
lean_dec(v_a_170_);
lean_dec_ref(v_a_169_);
lean_dec_ref(v_a_168_);
lean_dec(v_a_167_);
return v_res_174_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus(lean_object* v_c_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_, lean_object* v_a_182_, lean_object* v_a_183_, lean_object* v_a_184_, lean_object* v_a_185_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___redArg(v_c_175_, v_a_176_, v_a_180_, v_a_182_, v_a_183_, v_a_184_, v_a_185_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___boxed(lean_object* v_c_189_, lean_object* v_a_190_, lean_object* v_a_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_, lean_object* v_a_197_, lean_object* v_a_198_, lean_object* v_a_199_, lean_object* v_a_200_){
_start:
{
lean_object* v_res_201_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus(v_c_189_, v_a_190_, v_a_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_, v_a_196_, v_a_197_, v_a_198_, v_a_199_);
v_res_201_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_201_, 0, _res.v0);
}
lean_dec(v_a_199_);
lean_dec_ref(v_a_198_);
lean_dec(v_a_197_);
lean_dec_ref(v_a_196_);
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
lean_dec(v_a_191_);
lean_dec(v_a_190_);
return v_res_201_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___redArg(lean_object* v_e_202_, lean_object* v_a_203_, lean_object* v_b_204_, lean_object* v_a_205_, lean_object* v_a_206_, lean_object* v_a_207_, lean_object* v_a_208_, lean_object* v_a_209_, lean_object* v_a_210_){
_start:
{
lean_object* v___y_215_; uint8_t v___y_216_; 
lean_inc_ref(v_e_202_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_202_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v___y_215_ = _res.v0;
v___y_216_ = _res.v1;
}
if (v___y_216_ == 0)
{
uint8_t v___x_217_; 
v___x_217_ = lean_unbox(v___y_215_);
lean_dec(v___y_215_);
if (v___x_217_ == 0)
{
lean_object* v___y_218_; uint8_t v___y_219_; 
lean_dec_ref(v_b_204_);
lean_dec_ref(v_a_203_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_202_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v___y_218_ = _res.v0;
v___y_219_ = _res.v1;
}
if (v___y_219_ == 0)
{
uint8_t v___x_220_; 
v___x_220_ = lean_unbox(v___y_218_);
lean_dec(v___y_218_);
if (v___x_220_ == 0)
{
lean_object* v___x_221_; uint8_t v_tag_222_; 
v___x_221_ = lean_box(1);
v_tag_222_ = 0;
struct lean_results_1 _res = {v___x_221_, v_tag_222_};
return _res;
}
else
{
lean_object* v___x_223_; uint8_t v_tag_224_; 
v___x_223_ = lean_box(0);
v_tag_224_ = 0;
struct lean_results_1 _res = {v___x_223_, v_tag_224_};
return _res;
}
}
else
{
uint8_t v_tag_225_; 
v_tag_225_ = 1;
struct lean_results_1 _res = {v___y_218_, v_tag_225_};
return _res;
}
}
else
{
lean_object* v___y_226_; uint8_t v___y_227_; 
lean_dec_ref(v_e_202_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_a_203_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v___y_226_ = _res.v0;
v___y_227_ = _res.v1;
}
if (v___y_227_ == 0)
{
uint8_t v___x_228_; 
v___x_228_ = lean_unbox(v___y_226_);
lean_dec(v___y_226_);
if (v___x_228_ == 0)
{
lean_object* v___y_229_; uint8_t v___y_230_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_b_204_, v_a_205_, v_a_206_, v_a_207_, v_a_208_, v_a_209_, v_a_210_);
v___y_229_ = _res.v0;
v___y_230_ = _res.v1;
}
if (v___y_230_ == 0)
{
uint8_t v___x_231_; 
v___x_231_ = lean_unbox(v___y_229_);
if (v___x_231_ == 0)
{
lean_object* v___x_232_; lean_object* v___x_233_; uint8_t v___x_234_; uint8_t v___x_235_; uint8_t v_tag_236_; 
v___x_232_ = lean_unsigned_to_nat(2u);
v___x_233_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_233_, 0, v___x_232_);
v___x_234_ = lean_unbox(v___y_229_);
lean_ctor_set_uint8(v___x_233_, sizeof(void*)*1, v___x_234_);
v___x_235_ = lean_unbox(v___y_229_);
lean_dec(v___y_229_);
lean_ctor_set_uint8(v___x_233_, sizeof(void*)*1 + 1, v___x_235_);
v_tag_236_ = 0;
struct lean_results_1 _res = {v___x_233_, v_tag_236_};
return _res;
}
else
{
lean_dec(v___y_229_);
goto v___jp_212_;
}
}
else
{
uint8_t v_tag_237_; 
v_tag_237_ = 1;
struct lean_results_1 _res = {v___y_229_, v_tag_237_};
return _res;
}
}
else
{
lean_dec_ref(v_b_204_);
goto v___jp_212_;
}
}
else
{
uint8_t v_tag_238_; 
lean_dec_ref(v_b_204_);
v_tag_238_ = 1;
struct lean_results_1 _res = {v___y_226_, v_tag_238_};
return _res;
}
}
}
else
{
uint8_t v_tag_239_; 
lean_dec_ref(v_b_204_);
lean_dec_ref(v_a_203_);
lean_dec_ref(v_e_202_);
v_tag_239_ = 1;
struct lean_results_1 _res = {v___y_215_, v_tag_239_};
return _res;
}
v___jp_212_:
{
lean_object* v___x_213_; uint8_t v_tag_214_; 
v___x_213_ = lean_box(0);
v_tag_214_ = 0;
struct lean_results_1 _res = {v___x_213_, v_tag_214_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___redArg___boxed(lean_object* v_e_240_, lean_object* v_a_241_, lean_object* v_b_242_, lean_object* v_a_243_, lean_object* v_a_244_, lean_object* v_a_245_, lean_object* v_a_246_, lean_object* v_a_247_, lean_object* v_a_248_, lean_object* v_a_249_){
_start:
{
lean_object* v_res_250_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___redArg(v_e_240_, v_a_241_, v_b_242_, v_a_243_, v_a_244_, v_a_245_, v_a_246_, v_a_247_, v_a_248_);
v_res_250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_250_, 0, _res.v0);
}
lean_dec(v_a_248_);
lean_dec_ref(v_a_247_);
lean_dec(v_a_246_);
lean_dec_ref(v_a_245_);
lean_dec_ref(v_a_244_);
lean_dec(v_a_243_);
return v_res_250_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus(lean_object* v_e_251_, lean_object* v_a_252_, lean_object* v_b_253_, lean_object* v_a_254_, lean_object* v_a_255_, lean_object* v_a_256_, lean_object* v_a_257_, lean_object* v_a_258_, lean_object* v_a_259_, lean_object* v_a_260_, lean_object* v_a_261_, lean_object* v_a_262_, lean_object* v_a_263_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___redArg(v_e_251_, v_a_252_, v_b_253_, v_a_254_, v_a_258_, v_a_260_, v_a_261_, v_a_262_, v_a_263_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___boxed(lean_object* v_e_267_, lean_object* v_a_268_, lean_object* v_b_269_, lean_object* v_a_270_, lean_object* v_a_271_, lean_object* v_a_272_, lean_object* v_a_273_, lean_object* v_a_274_, lean_object* v_a_275_, lean_object* v_a_276_, lean_object* v_a_277_, lean_object* v_a_278_, lean_object* v_a_279_, lean_object* v_a_280_){
_start:
{
lean_object* v_res_281_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus(v_e_267_, v_a_268_, v_b_269_, v_a_270_, v_a_271_, v_a_272_, v_a_273_, v_a_274_, v_a_275_, v_a_276_, v_a_277_, v_a_278_, v_a_279_);
v_res_281_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_281_, 0, _res.v0);
}
lean_dec(v_a_279_);
lean_dec_ref(v_a_278_);
lean_dec(v_a_277_);
lean_dec_ref(v_a_276_);
lean_dec(v_a_275_);
lean_dec_ref(v_a_274_);
lean_dec(v_a_273_);
lean_dec_ref(v_a_272_);
lean_dec(v_a_271_);
lean_dec(v_a_270_);
return v_res_281_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___redArg(lean_object* v_e_282_, lean_object* v_a_283_, lean_object* v_b_284_, lean_object* v_a_285_, lean_object* v_a_286_, lean_object* v_a_287_, lean_object* v_a_288_, lean_object* v_a_289_, lean_object* v_a_290_){
_start:
{
lean_object* v___y_295_; uint8_t v___y_296_; 
lean_inc_ref(v_e_282_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_282_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_);
v___y_295_ = _res.v0;
v___y_296_ = _res.v1;
}
if (v___y_296_ == 0)
{
uint8_t v___x_297_; 
v___x_297_ = lean_unbox(v___y_295_);
lean_dec(v___y_295_);
if (v___x_297_ == 0)
{
lean_object* v___y_298_; uint8_t v___y_299_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_282_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_);
v___y_298_ = _res.v0;
v___y_299_ = _res.v1;
}
if (v___y_299_ == 0)
{
uint8_t v___x_300_; 
v___x_300_ = lean_unbox(v___y_298_);
lean_dec(v___y_298_);
if (v___x_300_ == 0)
{
lean_object* v___x_301_; uint8_t v_tag_302_; 
lean_dec_ref(v_b_284_);
lean_dec_ref(v_a_283_);
v___x_301_ = lean_box(1);
v_tag_302_ = 0;
struct lean_results_1 _res = {v___x_301_, v_tag_302_};
return _res;
}
else
{
lean_object* v___y_303_; uint8_t v___y_304_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_a_283_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_);
v___y_303_ = _res.v0;
v___y_304_ = _res.v1;
}
if (v___y_304_ == 0)
{
uint8_t v___x_305_; 
v___x_305_ = lean_unbox(v___y_303_);
lean_dec(v___y_303_);
if (v___x_305_ == 0)
{
lean_object* v___y_306_; uint8_t v___y_307_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_b_284_, v_a_285_, v_a_286_, v_a_287_, v_a_288_, v_a_289_, v_a_290_);
v___y_306_ = _res.v0;
v___y_307_ = _res.v1;
}
if (v___y_307_ == 0)
{
uint8_t v___x_308_; 
v___x_308_ = lean_unbox(v___y_306_);
if (v___x_308_ == 0)
{
lean_object* v___x_309_; lean_object* v___x_310_; uint8_t v___x_311_; uint8_t v___x_312_; uint8_t v_tag_313_; 
v___x_309_ = lean_unsigned_to_nat(2u);
v___x_310_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_310_, 0, v___x_309_);
v___x_311_ = lean_unbox(v___y_306_);
lean_ctor_set_uint8(v___x_310_, sizeof(void*)*1, v___x_311_);
v___x_312_ = lean_unbox(v___y_306_);
lean_dec(v___y_306_);
lean_ctor_set_uint8(v___x_310_, sizeof(void*)*1 + 1, v___x_312_);
v_tag_313_ = 0;
struct lean_results_1 _res = {v___x_310_, v_tag_313_};
return _res;
}
else
{
lean_dec(v___y_306_);
goto v___jp_292_;
}
}
else
{
uint8_t v_tag_314_; 
v_tag_314_ = 1;
struct lean_results_1 _res = {v___y_306_, v_tag_314_};
return _res;
}
}
else
{
lean_dec_ref(v_b_284_);
goto v___jp_292_;
}
}
else
{
uint8_t v_tag_315_; 
lean_dec_ref(v_b_284_);
v_tag_315_ = 1;
struct lean_results_1 _res = {v___y_303_, v_tag_315_};
return _res;
}
}
}
else
{
uint8_t v_tag_316_; 
lean_dec_ref(v_b_284_);
lean_dec_ref(v_a_283_);
v_tag_316_ = 1;
struct lean_results_1 _res = {v___y_298_, v_tag_316_};
return _res;
}
}
else
{
lean_object* v___x_317_; uint8_t v_tag_318_; 
lean_dec_ref(v_b_284_);
lean_dec_ref(v_a_283_);
lean_dec_ref(v_e_282_);
v___x_317_ = lean_box(0);
v_tag_318_ = 0;
struct lean_results_1 _res = {v___x_317_, v_tag_318_};
return _res;
}
}
else
{
uint8_t v_tag_319_; 
lean_dec_ref(v_b_284_);
lean_dec_ref(v_a_283_);
lean_dec_ref(v_e_282_);
v_tag_319_ = 1;
struct lean_results_1 _res = {v___y_295_, v_tag_319_};
return _res;
}
v___jp_292_:
{
lean_object* v___x_293_; uint8_t v_tag_294_; 
v___x_293_ = lean_box(0);
v_tag_294_ = 0;
struct lean_results_1 _res = {v___x_293_, v_tag_294_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___redArg___boxed(lean_object* v_e_320_, lean_object* v_a_321_, lean_object* v_b_322_, lean_object* v_a_323_, lean_object* v_a_324_, lean_object* v_a_325_, lean_object* v_a_326_, lean_object* v_a_327_, lean_object* v_a_328_, lean_object* v_a_329_){
_start:
{
lean_object* v_res_330_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___redArg(v_e_320_, v_a_321_, v_b_322_, v_a_323_, v_a_324_, v_a_325_, v_a_326_, v_a_327_, v_a_328_);
v_res_330_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_330_, 0, _res.v0);
}
lean_dec(v_a_328_);
lean_dec_ref(v_a_327_);
lean_dec(v_a_326_);
lean_dec_ref(v_a_325_);
lean_dec_ref(v_a_324_);
lean_dec(v_a_323_);
return v_res_330_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus(lean_object* v_e_331_, lean_object* v_a_332_, lean_object* v_b_333_, lean_object* v_a_334_, lean_object* v_a_335_, lean_object* v_a_336_, lean_object* v_a_337_, lean_object* v_a_338_, lean_object* v_a_339_, lean_object* v_a_340_, lean_object* v_a_341_, lean_object* v_a_342_, lean_object* v_a_343_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___redArg(v_e_331_, v_a_332_, v_b_333_, v_a_334_, v_a_338_, v_a_340_, v_a_341_, v_a_342_, v_a_343_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___boxed(lean_object* v_e_347_, lean_object* v_a_348_, lean_object* v_b_349_, lean_object* v_a_350_, lean_object* v_a_351_, lean_object* v_a_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_, lean_object* v_a_357_, lean_object* v_a_358_, lean_object* v_a_359_, lean_object* v_a_360_){
_start:
{
lean_object* v_res_361_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus(v_e_347_, v_a_348_, v_b_349_, v_a_350_, v_a_351_, v_a_352_, v_a_353_, v_a_354_, v_a_355_, v_a_356_, v_a_357_, v_a_358_, v_a_359_);
v_res_361_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_361_, 0, _res.v0);
}
lean_dec(v_a_359_);
lean_dec_ref(v_a_358_);
lean_dec(v_a_357_);
lean_dec_ref(v_a_356_);
lean_dec(v_a_355_);
lean_dec_ref(v_a_354_);
lean_dec(v_a_353_);
lean_dec_ref(v_a_352_);
lean_dec(v_a_351_);
lean_dec(v_a_350_);
return v_res_361_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___redArg(lean_object* v_e_362_, lean_object* v_a_363_, lean_object* v_b_364_, lean_object* v_a_365_, lean_object* v_a_366_, lean_object* v_a_367_, lean_object* v_a_368_, lean_object* v_a_369_, lean_object* v_a_370_){
_start:
{
uint8_t v_a_373_; uint8_t v_a_392_; lean_object* v___y_410_; uint8_t v___y_411_; 
lean_inc_ref(v_e_362_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_362_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_410_ = _res.v0;
v___y_411_ = _res.v1;
}
if (v___y_411_ == 0)
{
uint8_t v___x_412_; 
v___x_412_ = lean_unbox(v___y_410_);
lean_dec(v___y_410_);
if (v___x_412_ == 0)
{
lean_object* v___y_413_; uint8_t v___y_414_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_e_362_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_413_ = _res.v0;
v___y_414_ = _res.v1;
}
if (v___y_414_ == 0)
{
uint8_t v___x_415_; 
v___x_415_ = lean_unbox(v___y_413_);
lean_dec(v___y_413_);
if (v___x_415_ == 0)
{
lean_object* v___x_416_; uint8_t v_tag_417_; 
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
v___x_416_ = lean_box(1);
v_tag_417_ = 0;
struct lean_results_1 _res = {v___x_416_, v_tag_417_};
return _res;
}
else
{
lean_object* v___y_418_; uint8_t v___y_419_; 
lean_inc_ref(v_a_363_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_a_363_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_418_ = _res.v0;
v___y_419_ = _res.v1;
}
if (v___y_419_ == 0)
{
uint8_t v___x_420_; 
v___x_420_ = lean_unbox(v___y_418_);
lean_dec(v___y_418_);
if (v___x_420_ == 0)
{
goto v___jp_380_;
}
else
{
lean_object* v___y_421_; uint8_t v___y_422_; 
lean_inc_ref(v_b_364_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_b_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_421_ = _res.v0;
v___y_422_ = _res.v1;
}
if (v___y_422_ == 0)
{
uint8_t v___x_423_; 
v___x_423_ = lean_unbox(v___y_421_);
lean_dec(v___y_421_);
if (v___x_423_ == 0)
{
goto v___jp_380_;
}
else
{
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
goto v___jp_377_;
}
}
else
{
uint8_t v_tag_424_; 
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
v_tag_424_ = 1;
struct lean_results_1 _res = {v___y_421_, v_tag_424_};
return _res;
}
}
}
else
{
uint8_t v_tag_425_; 
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
v_tag_425_ = 1;
struct lean_results_1 _res = {v___y_418_, v_tag_425_};
return _res;
}
}
}
else
{
uint8_t v_tag_426_; 
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
v_tag_426_ = 1;
struct lean_results_1 _res = {v___y_413_, v_tag_426_};
return _res;
}
}
else
{
lean_object* v___y_427_; uint8_t v___y_428_; 
lean_dec_ref(v_e_362_);
lean_inc_ref(v_a_363_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_a_363_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_427_ = _res.v0;
v___y_428_ = _res.v1;
}
if (v___y_428_ == 0)
{
uint8_t v___x_429_; 
v___x_429_ = lean_unbox(v___y_427_);
lean_dec(v___y_427_);
if (v___x_429_ == 0)
{
goto v___jp_399_;
}
else
{
lean_object* v___y_430_; uint8_t v___y_431_; 
lean_inc_ref(v_b_364_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_b_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_430_ = _res.v0;
v___y_431_ = _res.v1;
}
if (v___y_431_ == 0)
{
uint8_t v___x_432_; 
v___x_432_ = lean_unbox(v___y_430_);
lean_dec(v___y_430_);
if (v___x_432_ == 0)
{
goto v___jp_399_;
}
else
{
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
goto v___jp_396_;
}
}
else
{
uint8_t v_tag_433_; 
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
v_tag_433_ = 1;
struct lean_results_1 _res = {v___y_430_, v_tag_433_};
return _res;
}
}
}
else
{
uint8_t v_tag_434_; 
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
v_tag_434_ = 1;
struct lean_results_1 _res = {v___y_427_, v_tag_434_};
return _res;
}
}
}
else
{
uint8_t v_tag_435_; 
lean_dec_ref(v_b_364_);
lean_dec_ref(v_a_363_);
lean_dec_ref(v_e_362_);
v_tag_435_ = 1;
struct lean_results_1 _res = {v___y_410_, v_tag_435_};
return _res;
}
v___jp_372_:
{
lean_object* v___x_374_; lean_object* v___x_375_; uint8_t v_tag_376_; 
v___x_374_ = lean_unsigned_to_nat(2u);
v___x_375_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_375_, 0, v___x_374_);
lean_ctor_set_uint8(v___x_375_, sizeof(void*)*1, v_a_373_);
lean_ctor_set_uint8(v___x_375_, sizeof(void*)*1 + 1, v_a_373_);
v_tag_376_ = 0;
struct lean_results_1 _res = {v___x_375_, v_tag_376_};
return _res;
}
v___jp_377_:
{
lean_object* v___x_378_; uint8_t v_tag_379_; 
v___x_378_ = lean_box(0);
v_tag_379_ = 0;
struct lean_results_1 _res = {v___x_378_, v_tag_379_};
return _res;
}
v___jp_380_:
{
lean_object* v___y_381_; uint8_t v___y_382_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_a_363_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_381_ = _res.v0;
v___y_382_ = _res.v1;
}
if (v___y_382_ == 0)
{
uint8_t v___x_383_; 
v___x_383_ = lean_unbox(v___y_381_);
if (v___x_383_ == 0)
{
uint8_t v___x_384_; 
lean_dec_ref(v_b_364_);
v___x_384_ = lean_unbox(v___y_381_);
lean_dec(v___y_381_);
v_a_373_ = v___x_384_;
goto v___jp_372_;
}
else
{
lean_object* v___y_385_; uint8_t v___y_386_; 
lean_dec(v___y_381_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_b_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_385_ = _res.v0;
v___y_386_ = _res.v1;
}
if (v___y_386_ == 0)
{
uint8_t v___x_387_; 
v___x_387_ = lean_unbox(v___y_385_);
if (v___x_387_ == 0)
{
uint8_t v___x_388_; 
v___x_388_ = lean_unbox(v___y_385_);
lean_dec(v___y_385_);
v_a_373_ = v___x_388_;
goto v___jp_372_;
}
else
{
lean_dec(v___y_385_);
goto v___jp_377_;
}
}
else
{
uint8_t v_tag_389_; 
v_tag_389_ = 1;
struct lean_results_1 _res = {v___y_385_, v_tag_389_};
return _res;
}
}
}
else
{
uint8_t v_tag_390_; 
lean_dec_ref(v_b_364_);
v_tag_390_ = 1;
struct lean_results_1 _res = {v___y_381_, v_tag_390_};
return _res;
}
}
v___jp_391_:
{
lean_object* v___x_393_; lean_object* v___x_394_; uint8_t v_tag_395_; 
v___x_393_ = lean_unsigned_to_nat(2u);
v___x_394_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_394_, 0, v___x_393_);
lean_ctor_set_uint8(v___x_394_, sizeof(void*)*1, v_a_392_);
lean_ctor_set_uint8(v___x_394_, sizeof(void*)*1 + 1, v_a_392_);
v_tag_395_ = 0;
struct lean_results_1 _res = {v___x_394_, v_tag_395_};
return _res;
}
v___jp_396_:
{
lean_object* v___x_397_; uint8_t v_tag_398_; 
v___x_397_ = lean_box(0);
v_tag_398_ = 0;
struct lean_results_1 _res = {v___x_397_, v_tag_398_};
return _res;
}
v___jp_399_:
{
lean_object* v___y_400_; uint8_t v___y_401_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_a_363_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_400_ = _res.v0;
v___y_401_ = _res.v1;
}
if (v___y_401_ == 0)
{
uint8_t v___x_402_; 
v___x_402_ = lean_unbox(v___y_400_);
if (v___x_402_ == 0)
{
uint8_t v___x_403_; 
lean_dec_ref(v_b_364_);
v___x_403_ = lean_unbox(v___y_400_);
lean_dec(v___y_400_);
v_a_392_ = v___x_403_;
goto v___jp_391_;
}
else
{
lean_object* v___y_404_; uint8_t v___y_405_; 
lean_dec(v___y_400_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_b_364_, v_a_365_, v_a_366_, v_a_367_, v_a_368_, v_a_369_, v_a_370_);
v___y_404_ = _res.v0;
v___y_405_ = _res.v1;
}
if (v___y_405_ == 0)
{
uint8_t v___x_406_; 
v___x_406_ = lean_unbox(v___y_404_);
if (v___x_406_ == 0)
{
uint8_t v___x_407_; 
v___x_407_ = lean_unbox(v___y_404_);
lean_dec(v___y_404_);
v_a_392_ = v___x_407_;
goto v___jp_391_;
}
else
{
lean_dec(v___y_404_);
goto v___jp_396_;
}
}
else
{
uint8_t v_tag_408_; 
v_tag_408_ = 1;
struct lean_results_1 _res = {v___y_404_, v_tag_408_};
return _res;
}
}
}
else
{
uint8_t v_tag_409_; 
lean_dec_ref(v_b_364_);
v_tag_409_ = 1;
struct lean_results_1 _res = {v___y_400_, v_tag_409_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___redArg___boxed(lean_object* v_e_436_, lean_object* v_a_437_, lean_object* v_b_438_, lean_object* v_a_439_, lean_object* v_a_440_, lean_object* v_a_441_, lean_object* v_a_442_, lean_object* v_a_443_, lean_object* v_a_444_, lean_object* v_a_445_){
_start:
{
lean_object* v_res_446_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___redArg(v_e_436_, v_a_437_, v_b_438_, v_a_439_, v_a_440_, v_a_441_, v_a_442_, v_a_443_, v_a_444_);
v_res_446_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_446_, 0, _res.v0);
}
lean_dec(v_a_444_);
lean_dec_ref(v_a_443_);
lean_dec(v_a_442_);
lean_dec_ref(v_a_441_);
lean_dec_ref(v_a_440_);
lean_dec(v_a_439_);
return v_res_446_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus(lean_object* v_e_447_, lean_object* v_a_448_, lean_object* v_b_449_, lean_object* v_a_450_, lean_object* v_a_451_, lean_object* v_a_452_, lean_object* v_a_453_, lean_object* v_a_454_, lean_object* v_a_455_, lean_object* v_a_456_, lean_object* v_a_457_, lean_object* v_a_458_, lean_object* v_a_459_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___redArg(v_e_447_, v_a_448_, v_b_449_, v_a_450_, v_a_454_, v_a_456_, v_a_457_, v_a_458_, v_a_459_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___boxed(lean_object* v_e_463_, lean_object* v_a_464_, lean_object* v_b_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_, lean_object* v_a_469_, lean_object* v_a_470_, lean_object* v_a_471_, lean_object* v_a_472_, lean_object* v_a_473_, lean_object* v_a_474_, lean_object* v_a_475_, lean_object* v_a_476_){
_start:
{
lean_object* v_res_477_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus(v_e_463_, v_a_464_, v_b_465_, v_a_466_, v_a_467_, v_a_468_, v_a_469_, v_a_470_, v_a_471_, v_a_472_, v_a_473_, v_a_474_, v_a_475_);
v_res_477_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_477_, 0, _res.v0);
}
lean_dec(v_a_475_);
lean_dec_ref(v_a_474_);
lean_dec(v_a_473_);
lean_dec_ref(v_a_472_);
lean_dec(v_a_471_);
lean_dec_ref(v_a_470_);
lean_dec(v_a_469_);
lean_dec_ref(v_a_468_);
lean_dec(v_a_467_);
lean_dec(v_a_466_);
return v_res_477_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___redArg(lean_object* v___x_478_, lean_object* v_x_479_, lean_object* v_x_480_){
_start:
{
if (!lean_is_scalar(v_x_480_))
{
lean_object* v_key_481_; lean_object* v_value_482_; lean_object* v_tail_483_; lean_object* v___x_485_; uint8_t v_isShared_486_; uint8_t v_isSharedCheck_506_; 
v_key_481_ = lean_ctor_get(v_x_480_, 0);
v_value_482_ = lean_ctor_get(v_x_480_, 1);
v_tail_483_ = lean_ctor_get(v_x_480_, 2);
v_isSharedCheck_506_ = !lean_is_exclusive(v_x_480_);
if (v_isSharedCheck_506_ == 0)
{
v___x_485_ = v_x_480_;
v_isShared_486_ = v_isSharedCheck_506_;
goto v_resetjp_484_;
}
else
{
lean_inc(v_tail_483_);
lean_inc(v_value_482_);
lean_inc(v_key_481_);
lean_dec(v_x_480_);
v___x_485_ = lean_box(0);
v_isShared_486_ = v_isSharedCheck_506_;
goto v_resetjp_484_;
}
v_resetjp_484_:
{
lean_object* v___x_487_; uint64_t v___x_488_; uint64_t v___x_489_; uint64_t v___x_490_; uint64_t v_fold_491_; uint64_t v___x_492_; uint64_t v___x_493_; uint64_t v___x_494_; size_t v___x_495_; size_t v___x_496_; size_t v___x_497_; size_t v___x_498_; size_t v___x_499_; lean_object* v___x_500_; lean_object* v___x_502_; 
v___x_487_ = lean_array_get_size(v_x_479_);
v___x_488_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_478_, v_key_481_);
v___x_489_ = 32ULL;
v___x_490_ = lean_uint64_shift_right(v___x_488_, v___x_489_);
v_fold_491_ = lean_uint64_xor(v___x_488_, v___x_490_);
v___x_492_ = 16ULL;
v___x_493_ = lean_uint64_shift_right(v_fold_491_, v___x_492_);
v___x_494_ = lean_uint64_xor(v_fold_491_, v___x_493_);
v___x_495_ = lean_uint64_to_usize(v___x_494_);
v___x_496_ = lean_usize_of_nat(v___x_487_);
v___x_497_ = ((size_t)1ULL);
v___x_498_ = lean_usize_sub(v___x_496_, v___x_497_);
v___x_499_ = lean_usize_land(v___x_495_, v___x_498_);
v___x_500_ = lean_array_uget_borrowed(v_x_479_, v___x_499_);
lean_inc(v___x_500_);
if (v_isShared_486_ == 0)
{
lean_ctor_set(v___x_485_, 2, v___x_500_);
v___x_502_ = v___x_485_;
goto v_reusejp_501_;
}
else
{
lean_object* v_reuseFailAlloc_505_; 
v_reuseFailAlloc_505_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_505_, 0, v_key_481_);
lean_ctor_set(v_reuseFailAlloc_505_, 1, v_value_482_);
lean_ctor_set(v_reuseFailAlloc_505_, 2, v___x_500_);
v___x_502_ = v_reuseFailAlloc_505_;
goto v_reusejp_501_;
}
v_reusejp_501_:
{
lean_object* v___x_503_; 
v___x_503_ = lean_array_uset(v_x_479_, v___x_499_, v___x_502_);
v_x_479_ = v___x_503_;
v_x_480_ = v_tail_483_;
goto _start;
}
}
}
else
{
return v_x_479_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v___x_507_, lean_object* v_x_508_, lean_object* v_x_509_){
_start:
{
lean_object* v_res_510_; 
v_res_510_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___redArg(v___x_507_, v_x_508_, v_x_509_);
lean_dec_ref(v___x_507_);
return v_res_510_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___redArg(lean_object* v___x_511_, lean_object* v_i_512_, lean_object* v_source_513_, lean_object* v_target_514_){
_start:
{
lean_object* v___x_515_; uint8_t v___x_516_; 
v___x_515_ = lean_array_get_size(v_source_513_);
v___x_516_ = lean_nat_dec_lt(v_i_512_, v___x_515_);
if (v___x_516_ == 0)
{
lean_dec_ref(v_source_513_);
lean_dec(v_i_512_);
return v_target_514_;
}
else
{
lean_object* v_xs_517_; lean_object* v_es_518_; lean_object* v___x_519_; lean_object* v_source_520_; lean_object* v_target_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
v_xs_517_ = lean_ensure_exclusive_array(v_source_513_);
v_es_518_ = lean_array_fget_borrowed(v_xs_517_, v_i_512_);
v___x_519_ = lean_box(0);
v_source_520_ = lean_array_fset_exclusive_no_dec(v_xs_517_, v_i_512_, v___x_519_);
v_target_521_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___redArg(v___x_511_, v_target_514_, v_es_518_);
v___x_522_ = lean_unsigned_to_nat(1u);
v___x_523_ = lean_nat_add(v_i_512_, v___x_522_);
lean_dec(v_i_512_);
v_i_512_ = v___x_523_;
v_source_513_ = v_source_520_;
v_target_514_ = v_target_521_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v___x_525_, lean_object* v_i_526_, lean_object* v_source_527_, lean_object* v_target_528_){
_start:
{
lean_object* v_res_529_; 
v_res_529_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___redArg(v___x_525_, v_i_526_, v_source_527_, v_target_528_);
lean_dec_ref(v___x_525_);
return v_res_529_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___redArg(lean_object* v___x_530_, lean_object* v_data_531_){
_start:
{
lean_object* v___x_532_; lean_object* v___x_533_; lean_object* v_nbuckets_534_; lean_object* v___x_535_; lean_object* v___x_536_; lean_object* v___x_537_; lean_object* v___x_538_; lean_object* v___x_539_; 
v___x_532_ = lean_array_get_size(v_data_531_);
v___x_533_ = lean_unsigned_to_nat(2u);
v_nbuckets_534_ = lean_nat_mul(v___x_532_, v___x_533_);
v___x_535_ = lean_unsigned_to_nat(0u);
v___x_536_ = lean_box(0);
v___x_537_ = lean_mk_array(v_nbuckets_534_, v___x_536_);
v___x_538_ = lean_array_propagate_mark(v_data_531_, v___x_537_);
v___x_539_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___redArg(v___x_530_, v___x_535_, v_data_531_, v___x_538_);
return v___x_539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___redArg___boxed(lean_object* v___x_540_, lean_object* v_data_541_){
_start:
{
lean_object* v_res_542_; 
v_res_542_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___redArg(v___x_540_, v_data_541_);
lean_dec_ref(v___x_540_);
return v_res_542_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___redArg(lean_object* v___x_543_, lean_object* v_a_544_, lean_object* v_x_545_){
_start:
{
if (!lean_is_scalar(v_x_545_))
{
lean_object* v_key_547_; lean_object* v_tail_548_; uint8_t v___x_549_; 
v_key_547_ = lean_ctor_get(v_x_545_, 0);
lean_inc(v_key_547_);
v_tail_548_ = lean_ctor_get(v_x_545_, 2);
lean_inc(v_tail_548_);
lean_dec_ref_known(v_x_545_, 3);
lean_inc_ref(v_a_544_);
v___x_549_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_isCongruent(v___x_543_, v_key_547_, v_a_544_);
if (v___x_549_ == 0)
{
v_x_545_ = v_tail_548_;
goto _start;
}
else
{
lean_dec(v_tail_548_);
lean_dec_ref(v_a_544_);
return v___x_549_;
}
}
else
{
uint8_t v___x_546_; 
lean_dec_ref(v_a_544_);
v___x_546_ = 0;
return v___x_546_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___redArg___boxed(lean_object* v___x_551_, lean_object* v_a_552_, lean_object* v_x_553_){
_start:
{
uint8_t v_res_554_; lean_object* v_r_555_; 
v_res_554_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___redArg(v___x_551_, v_a_552_, v_x_553_);
lean_dec_ref(v___x_551_);
v_r_555_ = lean_box(v_res_554_);
return v_r_555_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___redArg(lean_object* v___x_556_, lean_object* v_m_557_, lean_object* v_a_558_, lean_object* v_b_559_){
_start:
{
lean_object* v_size_560_; lean_object* v_buckets_561_; lean_object* v___x_562_; uint64_t v___x_563_; uint64_t v___x_564_; uint64_t v___x_565_; uint64_t v_fold_566_; uint64_t v___x_567_; uint64_t v___x_568_; uint64_t v___x_569_; size_t v___x_570_; size_t v___x_571_; size_t v___x_572_; size_t v___x_573_; size_t v___x_574_; lean_object* v_bkt_575_; uint8_t v___x_576_; 
v_size_560_ = lean_ctor_get(v_m_557_, 0);
v_buckets_561_ = lean_ctor_get(v_m_557_, 1);
v___x_562_ = lean_array_get_size(v_buckets_561_);
v___x_563_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_556_, v_a_558_);
v___x_564_ = 32ULL;
v___x_565_ = lean_uint64_shift_right(v___x_563_, v___x_564_);
v_fold_566_ = lean_uint64_xor(v___x_563_, v___x_565_);
v___x_567_ = 16ULL;
v___x_568_ = lean_uint64_shift_right(v_fold_566_, v___x_567_);
v___x_569_ = lean_uint64_xor(v_fold_566_, v___x_568_);
v___x_570_ = lean_uint64_to_usize(v___x_569_);
v___x_571_ = lean_usize_of_nat(v___x_562_);
v___x_572_ = ((size_t)1ULL);
v___x_573_ = lean_usize_sub(v___x_571_, v___x_572_);
v___x_574_ = lean_usize_land(v___x_570_, v___x_573_);
v_bkt_575_ = lean_array_uget_borrowed(v_buckets_561_, v___x_574_);
lean_inc(v_bkt_575_);
lean_inc_ref(v_a_558_);
v___x_576_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___redArg(v___x_556_, v_a_558_, v_bkt_575_);
if (v___x_576_ == 0)
{
lean_object* v___x_578_; uint8_t v_isShared_579_; uint8_t v_isSharedCheck_597_; 
lean_inc_ref(v_buckets_561_);
lean_inc(v_size_560_);
v_isSharedCheck_597_ = !lean_is_exclusive(v_m_557_);
if (v_isSharedCheck_597_ == 0)
{
lean_object* v_unused_598_; lean_object* v_unused_599_; 
v_unused_598_ = lean_ctor_get(v_m_557_, 1);
lean_dec(v_unused_598_);
v_unused_599_ = lean_ctor_get(v_m_557_, 0);
lean_dec(v_unused_599_);
v___x_578_ = v_m_557_;
v_isShared_579_ = v_isSharedCheck_597_;
goto v_resetjp_577_;
}
else
{
lean_dec(v_m_557_);
v___x_578_ = lean_box(0);
v_isShared_579_ = v_isSharedCheck_597_;
goto v_resetjp_577_;
}
v_resetjp_577_:
{
lean_object* v___x_580_; lean_object* v_size_x27_581_; lean_object* v___x_582_; lean_object* v_buckets_x27_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; lean_object* v___x_587_; lean_object* v___x_588_; uint8_t v___x_589_; 
v___x_580_ = lean_unsigned_to_nat(1u);
v_size_x27_581_ = lean_nat_add(v_size_560_, v___x_580_);
lean_dec(v_size_560_);
lean_inc(v_bkt_575_);
v___x_582_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_582_, 0, v_a_558_);
lean_ctor_set(v___x_582_, 1, v_b_559_);
lean_ctor_set(v___x_582_, 2, v_bkt_575_);
v_buckets_x27_583_ = lean_array_uset(v_buckets_561_, v___x_574_, v___x_582_);
v___x_584_ = lean_unsigned_to_nat(4u);
v___x_585_ = lean_nat_mul(v_size_x27_581_, v___x_584_);
v___x_586_ = lean_unsigned_to_nat(3u);
v___x_587_ = lean_nat_div(v___x_585_, v___x_586_);
lean_dec(v___x_585_);
v___x_588_ = lean_array_get_size(v_buckets_x27_583_);
v___x_589_ = lean_nat_dec_le(v___x_587_, v___x_588_);
lean_dec(v___x_587_);
if (v___x_589_ == 0)
{
lean_object* v_val_590_; lean_object* v___x_592_; 
v_val_590_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___redArg(v___x_556_, v_buckets_x27_583_);
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 1, v_val_590_);
lean_ctor_set(v___x_578_, 0, v_size_x27_581_);
v___x_592_ = v___x_578_;
goto v_reusejp_591_;
}
else
{
lean_object* v_reuseFailAlloc_593_; 
v_reuseFailAlloc_593_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_593_, 0, v_size_x27_581_);
lean_ctor_set(v_reuseFailAlloc_593_, 1, v_val_590_);
v___x_592_ = v_reuseFailAlloc_593_;
goto v_reusejp_591_;
}
v_reusejp_591_:
{
return v___x_592_;
}
}
else
{
lean_object* v___x_595_; 
if (v_isShared_579_ == 0)
{
lean_ctor_set(v___x_578_, 1, v_buckets_x27_583_);
lean_ctor_set(v___x_578_, 0, v_size_x27_581_);
v___x_595_ = v___x_578_;
goto v_reusejp_594_;
}
else
{
lean_object* v_reuseFailAlloc_596_; 
v_reuseFailAlloc_596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_596_, 0, v_size_x27_581_);
lean_ctor_set(v_reuseFailAlloc_596_, 1, v_buckets_x27_583_);
v___x_595_ = v_reuseFailAlloc_596_;
goto v_reusejp_594_;
}
v_reusejp_594_:
{
return v___x_595_;
}
}
}
}
else
{
lean_dec(v_b_559_);
lean_dec_ref(v_a_558_);
return v_m_557_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___redArg___boxed(lean_object* v___x_600_, lean_object* v_m_601_, lean_object* v_a_602_, lean_object* v_b_603_){
_start:
{
lean_object* v_res_604_; 
v_res_604_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___redArg(v___x_600_, v_m_601_, v_a_602_, v_b_603_);
lean_dec_ref(v___x_600_);
return v_res_604_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__0(lean_object* v_enodeMap_605_, lean_object* v_d_606_, lean_object* v_a_607_, lean_object* v_x_608_){
_start:
{
uint8_t v___x_609_; 
v___x_609_ = l_Lean_Expr_isApp(v_a_607_);
if (v___x_609_ == 0)
{
lean_dec_ref(v_a_607_);
return v_d_606_;
}
else
{
lean_object* v___x_610_; lean_object* v___x_611_; 
v___x_610_ = lean_box(0);
v___x_611_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___redArg(v_enodeMap_605_, v_d_606_, v_a_607_, v___x_610_);
return v___x_611_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__0___boxed(lean_object* v_enodeMap_612_, lean_object* v_d_613_, lean_object* v_a_614_, lean_object* v_x_615_){
_start:
{
lean_object* v_res_616_; 
v_res_616_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__0(v_enodeMap_612_, v_d_613_, v_a_614_, v_x_615_);
lean_dec_ref(v_enodeMap_612_);
return v_res_616_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___redArg(lean_object* v_f_617_, lean_object* v_keys_618_, lean_object* v_vals_619_, lean_object* v_i_620_, lean_object* v_acc_621_){
_start:
{
lean_object* v___x_622_; uint8_t v___x_623_; 
v___x_622_ = lean_array_get_size(v_keys_618_);
v___x_623_ = lean_nat_dec_lt(v_i_620_, v___x_622_);
if (v___x_623_ == 0)
{
lean_dec(v_i_620_);
lean_dec(v_f_617_);
return v_acc_621_;
}
else
{
lean_object* v_k_624_; lean_object* v_v_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; 
v_k_624_ = lean_array_fget_borrowed(v_keys_618_, v_i_620_);
v_v_625_ = lean_array_fget_borrowed(v_vals_619_, v_i_620_);
lean_inc(v_f_617_);
lean_inc(v_v_625_);
lean_inc(v_k_624_);
v___x_626_ = lean_apply_3(v_f_617_, v_acc_621_, v_k_624_, v_v_625_);
v___x_627_ = lean_unsigned_to_nat(1u);
v___x_628_ = lean_nat_add(v_i_620_, v___x_627_);
lean_dec(v_i_620_);
v_i_620_ = v___x_628_;
v_acc_621_ = v___x_626_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___redArg___boxed(lean_object* v_f_630_, lean_object* v_keys_631_, lean_object* v_vals_632_, lean_object* v_i_633_, lean_object* v_acc_634_){
_start:
{
lean_object* v_res_635_; 
v_res_635_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___redArg(v_f_630_, v_keys_631_, v_vals_632_, v_i_633_, v_acc_634_);
lean_dec_ref(v_vals_632_);
lean_dec_ref(v_keys_631_);
return v_res_635_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___redArg(lean_object* v_f_636_, lean_object* v_as_637_, size_t v_i_638_, size_t v_stop_639_, lean_object* v_b_640_){
_start:
{
lean_object* v___y_642_; uint8_t v___x_646_; 
v___x_646_ = lean_usize_dec_eq(v_i_638_, v_stop_639_);
if (v___x_646_ == 0)
{
lean_object* v___x_647_; 
v___x_647_ = lean_array_uget_borrowed(v_as_637_, v_i_638_);
switch(lean_obj_tag(v___x_647_))
{
case 0:
{
lean_object* v_key_648_; lean_object* v_val_649_; lean_object* v___x_650_; 
v_key_648_ = lean_ctor_get(v___x_647_, 0);
v_val_649_ = lean_ctor_get(v___x_647_, 1);
lean_inc(v_f_636_);
lean_inc(v_val_649_);
lean_inc(v_key_648_);
v___x_650_ = lean_apply_3(v_f_636_, v_b_640_, v_key_648_, v_val_649_);
v___y_642_ = v___x_650_;
goto v___jp_641_;
}
case 1:
{
lean_object* v_node_651_; lean_object* v___x_652_; 
v_node_651_ = lean_ctor_get(v___x_647_, 0);
lean_inc(v_f_636_);
v___x_652_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg(v_f_636_, v_node_651_, v_b_640_);
v___y_642_ = v___x_652_;
goto v___jp_641_;
}
case 2:
{
v___y_642_ = v_b_640_;
goto v___jp_641_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_dec(v_f_636_);
return v_b_640_;
}
v___jp_641_:
{
size_t v___x_643_; size_t v___x_644_; 
v___x_643_ = ((size_t)1ULL);
v___x_644_ = lean_usize_add(v_i_638_, v___x_643_);
v_i_638_ = v___x_644_;
v_b_640_ = v___y_642_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg(lean_object* v_f_653_, lean_object* v_x_654_, lean_object* v_x_655_){
_start:
{
if (lean_ptr_tag(v_x_654_) == 0)
{
lean_object* v_es_656_; lean_object* v___x_657_; lean_object* v___x_658_; uint8_t v___x_659_; 
v_es_656_ = lean_ctor_get(v_x_654_, 0);
v___x_657_ = lean_unsigned_to_nat(0u);
v___x_658_ = lean_array_get_size(v_es_656_);
v___x_659_ = lean_nat_dec_lt(v___x_657_, v___x_658_);
if (v___x_659_ == 0)
{
lean_dec(v_f_653_);
return v_x_655_;
}
else
{
size_t v___x_660_; size_t v___x_661_; lean_object* v___x_662_; 
v___x_660_ = ((size_t)0ULL);
v___x_661_ = lean_usize_of_nat(v___x_658_);
v___x_662_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___redArg(v_f_653_, v_es_656_, v___x_660_, v___x_661_, v_x_655_);
return v___x_662_;
}
}
else
{
lean_object* v_ks_663_; lean_object* v_vs_664_; lean_object* v___x_665_; lean_object* v___x_666_; 
v_ks_663_ = lean_ctor_get(v_x_654_, 0);
v_vs_664_ = lean_ctor_get(v_x_654_, 1);
v___x_665_ = lean_unsigned_to_nat(0u);
v___x_666_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___redArg(v_f_653_, v_ks_663_, v_vs_664_, v___x_665_, v_x_655_);
return v___x_666_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg___boxed(lean_object* v_f_667_, lean_object* v_x_668_, lean_object* v_x_669_){
_start:
{
lean_object* v_res_670_; 
v_res_670_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg(v_f_667_, v_x_668_, v_x_669_);
lean_dec_ref(v_x_668_);
return v_res_670_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___redArg___boxed(lean_object* v_f_671_, lean_object* v_as_672_, lean_object* v_i_673_, lean_object* v_stop_674_, lean_object* v_b_675_){
_start:
{
size_t v_i_boxed_676_; size_t v_stop_boxed_677_; lean_object* v_res_678_; 
v_i_boxed_676_ = lean_unbox_usize(v_i_673_);
lean_dec(v_i_673_);
v_stop_boxed_677_ = lean_unbox_usize(v_stop_674_);
lean_dec(v_stop_674_);
v_res_678_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___redArg(v_f_671_, v_as_672_, v_i_boxed_676_, v_stop_boxed_677_, v_b_675_);
lean_dec_ref(v_as_672_);
return v_res_678_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__0(void){
_start:
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v___x_681_; 
v___x_679_ = lean_box(0);
v___x_680_ = lean_unsigned_to_nat(16u);
v___x_681_ = lean_mk_array(v___x_680_, v___x_679_);
return v___x_681_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_682_; lean_object* v___x_683_; lean_object* v___x_684_; 
v___x_682_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__0, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__0);
v___x_683_ = lean_unsigned_to_nat(0u);
v___x_684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_684_, 0, v___x_683_);
lean_ctor_set(v___x_684_, 1, v___x_682_);
return v___x_684_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1(lean_object* v___f_685_, lean_object* v_resolved_686_, lean_object* v_x_687_){
_start:
{
lean_object* v___x_688_; lean_object* v___x_689_; 
v___x_688_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__1, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___closed__1);
v___x_689_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg(v___f_685_, v_resolved_686_, v___x_688_);
return v___x_689_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___boxed(lean_object* v___f_690_, lean_object* v_resolved_691_, lean_object* v_x_692_){
_start:
{
lean_object* v_res_693_; 
v_res_693_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1(v___f_690_, v_resolved_691_, v_x_692_);
lean_dec_ref(v_resolved_691_);
return v_res_693_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___redArg(lean_object* v___x_694_, lean_object* v_m_695_, lean_object* v_a_696_){
_start:
{
lean_object* v_buckets_697_; lean_object* v___x_698_; uint64_t v___x_699_; uint64_t v___x_700_; uint64_t v___x_701_; uint64_t v_fold_702_; uint64_t v___x_703_; uint64_t v___x_704_; uint64_t v___x_705_; size_t v___x_706_; size_t v___x_707_; size_t v___x_708_; size_t v___x_709_; size_t v___x_710_; lean_object* v___x_711_; uint8_t v___x_712_; 
v_buckets_697_ = lean_ctor_get(v_m_695_, 1);
v___x_698_ = lean_array_get_size(v_buckets_697_);
v___x_699_ = l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_congrHash(v___x_694_, v_a_696_);
v___x_700_ = 32ULL;
v___x_701_ = lean_uint64_shift_right(v___x_699_, v___x_700_);
v_fold_702_ = lean_uint64_xor(v___x_699_, v___x_701_);
v___x_703_ = 16ULL;
v___x_704_ = lean_uint64_shift_right(v_fold_702_, v___x_703_);
v___x_705_ = lean_uint64_xor(v_fold_702_, v___x_704_);
v___x_706_ = lean_uint64_to_usize(v___x_705_);
v___x_707_ = lean_usize_of_nat(v___x_698_);
v___x_708_ = ((size_t)1ULL);
v___x_709_ = lean_usize_sub(v___x_707_, v___x_708_);
v___x_710_ = lean_usize_land(v___x_706_, v___x_709_);
v___x_711_ = lean_array_uget_borrowed(v_buckets_697_, v___x_710_);
lean_inc(v___x_711_);
v___x_712_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___redArg(v___x_694_, v_a_696_, v___x_711_);
return v___x_712_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___redArg___boxed(lean_object* v___x_713_, lean_object* v_m_714_, lean_object* v_a_715_){
_start:
{
uint8_t v_res_716_; lean_object* v_r_717_; 
v_res_716_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___redArg(v___x_713_, v_m_714_, v_a_715_);
lean_dec_ref(v_m_714_);
lean_dec_ref(v___x_713_);
v_r_717_ = lean_box(v_res_716_);
return v_r_717_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__2(lean_object* v___x_718_, lean_object* v_enodeMap_719_, lean_object* v_c_720_){
_start:
{
uint8_t v___x_721_; 
v___x_721_ = l_Lean_Expr_isApp(v_c_720_);
if (v___x_721_ == 0)
{
lean_dec_ref(v_c_720_);
return v___x_721_;
}
else
{
lean_object* v___x_722_; uint8_t v___x_723_; 
v___x_722_ = lean_thunk_get_own(v___x_718_);
v___x_723_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___redArg(v_enodeMap_719_, v___x_722_, v_c_720_);
lean_dec(v___x_722_);
return v___x_723_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__2___boxed(lean_object* v___x_724_, lean_object* v_enodeMap_725_, lean_object* v_c_726_){
_start:
{
uint8_t v_res_727_; lean_object* v_r_728_; 
v_res_727_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__2(v___x_724_, v_enodeMap_725_, v_c_726_);
lean_dec_ref(v_enodeMap_725_);
lean_dec_ref(v___x_724_);
v_r_728_ = lean_box(v_res_727_);
return v_r_728_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg(lean_object* v_a_729_){
_start:
{
lean_object* v___x_731_; lean_object* v_toGoalState_732_; lean_object* v_split_733_; lean_object* v_enodeMap_734_; lean_object* v_resolved_735_; lean_object* v___f_736_; lean_object* v___f_737_; lean_object* v___x_738_; lean_object* v___f_739_; uint8_t v_tag_740_; 
v___x_731_ = lean_st_ref_get(v_a_729_);
v_toGoalState_732_ = lean_ctor_get(v___x_731_, 0);
lean_inc_ref(v_toGoalState_732_);
lean_dec(v___x_731_);
v_split_733_ = lean_ctor_get(v_toGoalState_732_, 16);
lean_inc_ref(v_split_733_);
v_enodeMap_734_ = lean_ctor_get(v_toGoalState_732_, 1);
lean_inc_ref_n(v_enodeMap_734_, 2);
lean_dec_ref(v_toGoalState_732_);
v_resolved_735_ = lean_ctor_get(v_split_733_, 2);
lean_inc_ref(v_resolved_735_);
lean_dec_ref(v_split_733_);
v___f_736_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__0___boxed), 4, 1);
lean_closure_set(v___f_736_, 0, v_enodeMap_734_);
v___f_737_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__1___boxed), 3, 2);
lean_closure_set(v___f_737_, 0, v___f_736_);
lean_closure_set(v___f_737_, 1, v_resolved_735_);
v___x_738_ = lean_mk_thunk(v___f_737_);
v___f_739_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___lam__2___boxed), 3, 2);
lean_closure_set(v___f_739_, 0, v___x_738_);
lean_closure_set(v___f_739_, 1, v_enodeMap_734_);
v_tag_740_ = 0;
struct lean_results_1 _res = {v___f_739_, v_tag_740_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg___boxed(lean_object* v_a_741_, lean_object* v_a_742_){
_start:
{
lean_object* v_res_743_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg(v_a_741_);
v_res_743_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_743_, 0, _res.v0);
}
lean_dec(v_a_741_);
return v_res_743_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit(lean_object* v_a_744_, lean_object* v_a_745_, lean_object* v_a_746_, lean_object* v_a_747_, lean_object* v_a_748_, lean_object* v_a_749_, lean_object* v_a_750_, lean_object* v_a_751_, lean_object* v_a_752_, lean_object* v_a_753_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg(v_a_744_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___boxed(lean_object* v_a_757_, lean_object* v_a_758_, lean_object* v_a_759_, lean_object* v_a_760_, lean_object* v_a_761_, lean_object* v_a_762_, lean_object* v_a_763_, lean_object* v_a_764_, lean_object* v_a_765_, lean_object* v_a_766_, lean_object* v_a_767_){
_start:
{
lean_object* v_res_768_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit(v_a_757_, v_a_758_, v_a_759_, v_a_760_, v_a_761_, v_a_762_, v_a_763_, v_a_764_, v_a_765_, v_a_766_);
v_res_768_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_768_, 0, _res.v0);
}
lean_dec(v_a_766_);
lean_dec_ref(v_a_765_);
lean_dec(v_a_764_);
lean_dec_ref(v_a_763_);
lean_dec(v_a_762_);
lean_dec_ref(v_a_761_);
lean_dec(v_a_760_);
lean_dec_ref(v_a_759_);
lean_dec(v_a_758_);
lean_dec(v_a_757_);
return v_res_768_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0(lean_object* v___x_769_, lean_object* v_00_u03b2_770_, lean_object* v_m_771_, lean_object* v_a_772_, lean_object* v_b_773_){
_start:
{
lean_object* v___x_774_; 
v___x_774_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___redArg(v___x_769_, v_m_771_, v_a_772_, v_b_773_);
return v___x_774_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0___boxed(lean_object* v___x_775_, lean_object* v_00_u03b2_776_, lean_object* v_m_777_, lean_object* v_a_778_, lean_object* v_b_779_){
_start:
{
lean_object* v_res_780_; 
v_res_780_ = l_Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0(v___x_775_, v_00_u03b2_776_, v_m_777_, v_a_778_, v_b_779_);
lean_dec_ref(v___x_775_);
return v_res_780_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1___redArg(lean_object* v_map_781_, lean_object* v_f_782_, lean_object* v_init_783_){
_start:
{
lean_object* v___x_784_; 
v___x_784_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg(v_f_782_, v_map_781_, v_init_783_);
return v___x_784_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1___redArg___boxed(lean_object* v_map_785_, lean_object* v_f_786_, lean_object* v_init_787_){
_start:
{
lean_object* v_res_788_; 
v_res_788_ = l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1___redArg(v_map_785_, v_f_786_, v_init_787_);
lean_dec_ref(v_map_785_);
return v_res_788_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1(lean_object* v_00_u03c3_789_, lean_object* v_00_u03b2_790_, lean_object* v_map_791_, lean_object* v_f_792_, lean_object* v_init_793_){
_start:
{
lean_object* v___x_794_; 
v___x_794_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg(v_f_792_, v_map_791_, v_init_793_);
return v___x_794_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1___boxed(lean_object* v_00_u03c3_795_, lean_object* v_00_u03b2_796_, lean_object* v_map_797_, lean_object* v_f_798_, lean_object* v_init_799_){
_start:
{
lean_object* v_res_800_; 
v_res_800_ = l_Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1(v_00_u03c3_795_, v_00_u03b2_796_, v_map_797_, v_f_798_, v_init_799_);
lean_dec_ref(v_map_797_);
return v_res_800_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2(lean_object* v___x_801_, lean_object* v_00_u03b2_802_, lean_object* v_m_803_, lean_object* v_a_804_){
_start:
{
uint8_t v___x_805_; 
v___x_805_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___redArg(v___x_801_, v_m_803_, v_a_804_);
return v___x_805_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2___boxed(lean_object* v___x_806_, lean_object* v_00_u03b2_807_, lean_object* v_m_808_, lean_object* v_a_809_){
_start:
{
uint8_t v_res_810_; lean_object* v_r_811_; 
v_res_810_ = l_Std_DHashMap_Internal_Raw_u2080_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__2(v___x_806_, v_00_u03b2_807_, v_m_808_, v_a_809_);
lean_dec_ref(v_m_808_);
lean_dec_ref(v___x_806_);
v_r_811_ = lean_box(v_res_810_);
return v_r_811_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0(lean_object* v___x_812_, lean_object* v_00_u03b2_813_, lean_object* v_a_814_, lean_object* v_x_815_){
_start:
{
uint8_t v___x_816_; 
v___x_816_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___redArg(v___x_812_, v_a_814_, v_x_815_);
return v___x_816_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0___boxed(lean_object* v___x_817_, lean_object* v_00_u03b2_818_, lean_object* v_a_819_, lean_object* v_x_820_){
_start:
{
uint8_t v_res_821_; lean_object* v_r_822_; 
v_res_821_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__0(v___x_817_, v_00_u03b2_818_, v_a_819_, v_x_820_);
lean_dec_ref(v___x_817_);
v_r_822_ = lean_box(v_res_821_);
return v_r_822_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1(lean_object* v___x_823_, lean_object* v_00_u03b2_824_, lean_object* v_data_825_){
_start:
{
lean_object* v___x_826_; 
v___x_826_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___redArg(v___x_823_, v_data_825_);
return v___x_826_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1___boxed(lean_object* v___x_827_, lean_object* v_00_u03b2_828_, lean_object* v_data_829_){
_start:
{
lean_object* v_res_830_; 
v_res_830_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1(v___x_827_, v_00_u03b2_828_, v_data_829_);
lean_dec_ref(v___x_827_);
return v_res_830_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3(lean_object* v_00_u03c3_831_, lean_object* v_00_u03b1_832_, lean_object* v_00_u03b2_833_, lean_object* v_f_834_, lean_object* v_x_835_, lean_object* v_x_836_){
_start:
{
lean_object* v___x_837_; 
v___x_837_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___redArg(v_f_834_, v_x_835_, v_x_836_);
return v___x_837_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3___boxed(lean_object* v_00_u03c3_838_, lean_object* v_00_u03b1_839_, lean_object* v_00_u03b2_840_, lean_object* v_f_841_, lean_object* v_x_842_, lean_object* v_x_843_){
_start:
{
lean_object* v_res_844_; 
v_res_844_ = l_Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3(v_00_u03c3_838_, v_00_u03b1_839_, v_00_u03b2_840_, v_f_841_, v_x_842_, v_x_843_);
lean_dec_ref(v_x_842_);
return v_res_844_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2(lean_object* v___x_845_, lean_object* v_00_u03b2_846_, lean_object* v_i_847_, lean_object* v_source_848_, lean_object* v_target_849_){
_start:
{
lean_object* v___x_850_; 
v___x_850_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___redArg(v___x_845_, v_i_847_, v_source_848_, v_target_849_);
return v___x_850_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2___boxed(lean_object* v___x_851_, lean_object* v_00_u03b2_852_, lean_object* v_i_853_, lean_object* v_source_854_, lean_object* v_target_855_){
_start:
{
lean_object* v_res_856_; 
v_res_856_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2(v___x_851_, v_00_u03b2_852_, v_i_853_, v_source_854_, v_target_855_);
lean_dec_ref(v___x_851_);
return v_res_856_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5(lean_object* v_00_u03b1_857_, lean_object* v_00_u03b2_858_, lean_object* v_00_u03c3_859_, lean_object* v_f_860_, lean_object* v_as_861_, size_t v_i_862_, size_t v_stop_863_, lean_object* v_b_864_){
_start:
{
lean_object* v___x_865_; 
v___x_865_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___redArg(v_f_860_, v_as_861_, v_i_862_, v_stop_863_, v_b_864_);
return v___x_865_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5___boxed(lean_object* v_00_u03b1_866_, lean_object* v_00_u03b2_867_, lean_object* v_00_u03c3_868_, lean_object* v_f_869_, lean_object* v_as_870_, lean_object* v_i_871_, lean_object* v_stop_872_, lean_object* v_b_873_){
_start:
{
size_t v_i_boxed_874_; size_t v_stop_boxed_875_; lean_object* v_res_876_; 
v_i_boxed_874_ = lean_unbox_usize(v_i_871_);
lean_dec(v_i_871_);
v_stop_boxed_875_ = lean_unbox_usize(v_stop_872_);
lean_dec(v_stop_872_);
v_res_876_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__5(v_00_u03b1_866_, v_00_u03b2_867_, v_00_u03c3_868_, v_f_869_, v_as_870_, v_i_boxed_874_, v_stop_boxed_875_, v_b_873_);
lean_dec_ref(v_as_870_);
return v_res_876_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6(lean_object* v_00_u03c3_877_, lean_object* v_00_u03b1_878_, lean_object* v_00_u03b2_879_, lean_object* v_f_880_, lean_object* v_keys_881_, lean_object* v_vals_882_, lean_object* v_heq_883_, lean_object* v_i_884_, lean_object* v_acc_885_){
_start:
{
lean_object* v___x_886_; 
v___x_886_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___redArg(v_f_880_, v_keys_881_, v_vals_882_, v_i_884_, v_acc_885_);
return v___x_886_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6___boxed(lean_object* v_00_u03c3_887_, lean_object* v_00_u03b1_888_, lean_object* v_00_u03b2_889_, lean_object* v_f_890_, lean_object* v_keys_891_, lean_object* v_vals_892_, lean_object* v_heq_893_, lean_object* v_i_894_, lean_object* v_acc_895_){
_start:
{
lean_object* v_res_896_; 
v_res_896_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_foldlMAux_traverse___at___00Lean_PersistentHashMap_foldlMAux___at___00Lean_PersistentHashMap_foldlM___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__1_spec__3_spec__6(v_00_u03c3_887_, v_00_u03b1_888_, v_00_u03b2_889_, v_f_890_, v_keys_891_, v_vals_892_, v_heq_893_, v_i_894_, v_acc_895_);
lean_dec_ref(v_vals_892_);
lean_dec_ref(v_keys_891_);
return v_res_896_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_897_, lean_object* v___x_898_, lean_object* v_x_899_, lean_object* v_x_900_){
_start:
{
lean_object* v___x_901_; 
v___x_901_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___redArg(v___x_898_, v_x_899_, v_x_900_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_902_, lean_object* v___x_903_, lean_object* v_x_904_, lean_object* v_x_905_){
_start:
{
lean_object* v_res_906_; 
v_res_906_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insertIfNew___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit_spec__0_spec__1_spec__2_spec__5(v_00_u03b2_902_, v___x_903_, v_x_904_, v_x_905_);
lean_dec_ref(v___x_903_);
return v_res_906_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__0(void){
_start:
{
lean_object* v___x_907_; 
v___x_907_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_907_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1(void){
_start:
{
lean_object* v___x_908_; lean_object* v___x_909_; 
v___x_908_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__0);
v___x_909_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_909_, 0, v___x_908_);
return v___x_909_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__2(void){
_start:
{
lean_object* v___x_910_; lean_object* v___x_911_; lean_object* v___x_912_; 
v___x_910_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1);
v___x_911_ = lean_unsigned_to_nat(0u);
v___x_912_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_912_, 0, v___x_911_);
lean_ctor_set(v___x_912_, 1, v___x_911_);
lean_ctor_set(v___x_912_, 2, v___x_911_);
lean_ctor_set(v___x_912_, 3, v___x_911_);
lean_ctor_set(v___x_912_, 4, v___x_910_);
lean_ctor_set(v___x_912_, 5, v___x_910_);
lean_ctor_set(v___x_912_, 6, v___x_910_);
lean_ctor_set(v___x_912_, 7, v___x_910_);
lean_ctor_set(v___x_912_, 8, v___x_910_);
lean_ctor_set(v___x_912_, 9, v___x_910_);
lean_ctor_set(v___x_912_, 10, v___x_910_);
return v___x_912_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__3(void){
_start:
{
lean_object* v___x_913_; lean_object* v___x_914_; lean_object* v___x_915_; 
v___x_913_ = lean_unsigned_to_nat(32u);
v___x_914_ = lean_mk_empty_array_with_capacity(v___x_913_);
v___x_915_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_915_, 0, v___x_914_);
return v___x_915_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__4(void){
_start:
{
size_t v___x_916_; lean_object* v___x_917_; lean_object* v___x_918_; lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; 
v___x_916_ = ((size_t)5ULL);
v___x_917_ = lean_unsigned_to_nat(0u);
v___x_918_ = lean_unsigned_to_nat(32u);
v___x_919_ = lean_mk_empty_array_with_capacity(v___x_918_);
v___x_920_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__3);
v___x_921_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_921_, 0, v___x_920_);
lean_ctor_set(v___x_921_, 1, v___x_919_);
lean_ctor_set(v___x_921_, 2, v___x_917_);
lean_ctor_set(v___x_921_, 3, v___x_917_);
lean_ctor_set_usize(v___x_921_, 4, v___x_916_);
return v___x_921_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__5(void){
_start:
{
lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v___x_924_; lean_object* v___x_925_; 
v___x_922_ = lean_box(1);
v___x_923_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__4);
v___x_924_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__1);
v___x_925_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_925_, 0, v___x_924_);
lean_ctor_set(v___x_925_, 1, v___x_923_);
lean_ctor_set(v___x_925_, 2, v___x_922_);
return v___x_925_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7(void){
_start:
{
lean_object* v___x_927_; lean_object* v___x_928_; 
v___x_927_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__6));
v___x_928_ = l_Lean_stringToMessageData(v___x_927_);
return v___x_928_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__9(void){
_start:
{
lean_object* v___x_930_; lean_object* v___x_931_; 
v___x_930_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__8));
v___x_931_ = l_Lean_stringToMessageData(v___x_930_);
return v___x_931_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__11(void){
_start:
{
lean_object* v___x_933_; lean_object* v___x_934_; 
v___x_933_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__10));
v___x_934_ = l_Lean_stringToMessageData(v___x_933_);
return v___x_934_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__13(void){
_start:
{
lean_object* v___x_936_; lean_object* v___x_937_; 
v___x_936_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__12));
v___x_937_ = l_Lean_stringToMessageData(v___x_936_);
return v___x_937_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__15(void){
_start:
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__14));
v___x_940_ = l_Lean_stringToMessageData(v___x_939_);
return v___x_940_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__17(void){
_start:
{
lean_object* v___x_942_; lean_object* v___x_943_; 
v___x_942_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__16));
v___x_943_ = l_Lean_stringToMessageData(v___x_942_);
return v___x_943_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__19(void){
_start:
{
lean_object* v___x_945_; lean_object* v___x_946_; 
v___x_945_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__18));
v___x_946_ = l_Lean_stringToMessageData(v___x_945_);
return v___x_946_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__21(void){
_start:
{
lean_object* v___x_948_; lean_object* v___x_949_; 
v___x_948_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__20));
v___x_949_ = l_Lean_stringToMessageData(v___x_948_);
return v___x_949_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__23(void){
_start:
{
lean_object* v___x_951_; lean_object* v___x_952_; 
v___x_951_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__22));
v___x_952_ = l_Lean_stringToMessageData(v___x_951_);
return v___x_952_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__25(void){
_start:
{
lean_object* v___x_954_; lean_object* v___x_955_; 
v___x_954_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__24));
v___x_955_ = l_Lean_stringToMessageData(v___x_954_);
return v___x_955_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__27(void){
_start:
{
lean_object* v___x_957_; lean_object* v___x_958_; 
v___x_957_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__26));
v___x_958_ = l_Lean_stringToMessageData(v___x_957_);
return v___x_958_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(lean_object* v_msg_959_, lean_object* v_declHint_960_, lean_object* v___y_961_){
_start:
{
lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v_env_965_; uint8_t v___x_966_; 
v___x_963_ = lean_box(0);
v___x_964_ = lean_st_ref_get(v___y_961_);
v_env_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc_ref(v_env_965_);
lean_dec(v___x_964_);
v___x_966_ = l_Lean_Name_isAnonymous(v_declHint_960_);
if (v___x_966_ == 0)
{
uint8_t v_isExporting_967_; 
v_isExporting_967_ = lean_ctor_get_uint8(v_env_965_, sizeof(void*)*13);
if (v_isExporting_967_ == 0)
{
uint8_t v_tag_968_; 
lean_dec_ref(v_env_965_);
lean_dec(v_declHint_960_);
v_tag_968_ = 0;
struct lean_results_1 _res = {v_msg_959_, v_tag_968_};
return _res;
}
else
{
lean_object* v___x_969_; uint8_t v___x_970_; 
lean_inc_ref(v_env_965_);
v___x_969_ = l_Lean_Environment_setExporting(v_env_965_, v___x_966_);
v___x_970_ = l_Lean_Environment_contains(v___x_969_, v_declHint_960_, v_isExporting_967_);
if (v___x_970_ == 0)
{
uint8_t v_tag_971_; 
lean_dec_ref(v___x_969_);
lean_dec_ref(v_env_965_);
lean_dec(v_declHint_960_);
v_tag_971_ = 0;
struct lean_results_1 _res = {v_msg_959_, v_tag_971_};
return _res;
}
else
{
lean_object* v___x_972_; lean_object* v___x_973_; lean_object* v___x_974_; lean_object* v___x_975_; lean_object* v___x_976_; lean_object* v_c_977_; lean_object* v___x_978_; 
v___x_972_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__2);
v___x_973_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__5);
v___x_974_ = l_Lean_Options_empty;
lean_inc_ref(v___x_969_);
v___x_975_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_975_, 0, v___x_969_);
lean_ctor_set(v___x_975_, 1, v___x_972_);
lean_ctor_set(v___x_975_, 2, v___x_973_);
lean_ctor_set(v___x_975_, 3, v___x_974_);
lean_inc(v_declHint_960_);
v___x_976_ = l_Lean_MessageData_ofConstName(v_declHint_960_, v___x_966_);
v_c_977_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_977_, 0, v___x_975_);
lean_ctor_set(v_c_977_, 1, v___x_976_);
v___x_978_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_969_, v_declHint_960_);
lean_dec_ref(v___x_969_);
if (!lean_is_scalar(v___x_978_))
{
lean_object* v_val_986_; lean_object* v___x_987_; lean_object* v_modules_988_; lean_object* v_moduleNames_989_; lean_object* v_mod_990_; uint8_t v___x_1003_; 
v_val_986_ = lean_ctor_get(v___x_978_, 0);
lean_inc(v_val_986_);
lean_dec_ref_known(v___x_978_, 1);
v___x_987_ = l_Lean_Environment_header(v_env_965_);
lean_dec_ref(v_env_965_);
v_modules_988_ = lean_ctor_get(v___x_987_, 3);
lean_inc_ref(v_modules_988_);
v_moduleNames_989_ = lean_ctor_get(v___x_987_, 4);
lean_inc_ref(v_moduleNames_989_);
lean_dec_ref(v___x_987_);
v_mod_990_ = lean_array_get(v___x_963_, v_moduleNames_989_, v_val_986_);
lean_dec_ref(v_moduleNames_989_);
v___x_1003_ = l_Lean_isPrivateName(v_declHint_960_);
lean_dec(v_declHint_960_);
if (v___x_1003_ == 0)
{
lean_object* v___x_1004_; uint8_t v___x_1005_; 
v___x_1004_ = lean_array_get_size(v_modules_988_);
v___x_1005_ = lean_nat_dec_lt(v_val_986_, v___x_1004_);
if (v___x_1005_ == 0)
{
lean_dec_ref(v_modules_988_);
lean_dec(v_val_986_);
goto v___jp_991_;
}
else
{
lean_object* v___x_1006_; lean_object* v_toImport_1007_; uint8_t v_isExported_1008_; 
v___x_1006_ = lean_array_fget(v_modules_988_, v_val_986_);
lean_dec(v_val_986_);
lean_dec_ref(v_modules_988_);
v_toImport_1007_ = lean_ctor_get(v___x_1006_, 0);
lean_inc_ref(v_toImport_1007_);
lean_dec(v___x_1006_);
v_isExported_1008_ = lean_ctor_get_uint8(v_toImport_1007_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1007_);
if (v_isExported_1008_ == 0)
{
goto v___jp_991_;
}
else
{
lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; uint8_t v_tag_1022_; 
v___x_1009_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__17);
v___x_1010_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1010_, 0, v___x_1009_);
lean_ctor_set(v___x_1010_, 1, v_c_977_);
v___x_1011_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__19);
v___x_1012_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1012_, 0, v___x_1010_);
lean_ctor_set(v___x_1012_, 1, v___x_1011_);
v___x_1013_ = l_Lean_MessageData_ofName(v_mod_990_);
lean_inc_ref(v___x_1013_);
v___x_1014_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1014_, 0, v___x_1012_);
lean_ctor_set(v___x_1014_, 1, v___x_1013_);
v___x_1015_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__21);
v___x_1016_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1016_, 0, v___x_1014_);
lean_ctor_set(v___x_1016_, 1, v___x_1015_);
v___x_1017_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1016_);
lean_ctor_set(v___x_1017_, 1, v___x_1013_);
v___x_1018_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__23);
v___x_1019_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1019_, 0, v___x_1017_);
lean_ctor_set(v___x_1019_, 1, v___x_1018_);
v___x_1020_ = l_Lean_MessageData_note(v___x_1019_);
v___x_1021_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1021_, 0, v_msg_959_);
lean_ctor_set(v___x_1021_, 1, v___x_1020_);
v_tag_1022_ = 0;
struct lean_results_1 _res = {v___x_1021_, v_tag_1022_};
return _res;
}
}
}
else
{
lean_object* v___x_1023_; lean_object* v___x_1024_; lean_object* v___x_1025_; lean_object* v___x_1026_; lean_object* v___x_1027_; lean_object* v___x_1028_; lean_object* v___x_1029_; lean_object* v___x_1030_; lean_object* v___x_1031_; lean_object* v___x_1032_; uint8_t v_tag_1033_; 
lean_dec_ref(v_modules_988_);
lean_dec(v_val_986_);
v___x_1023_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7);
v___x_1024_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1024_, 0, v___x_1023_);
lean_ctor_set(v___x_1024_, 1, v_c_977_);
v___x_1025_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__25);
v___x_1026_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1026_, 0, v___x_1024_);
lean_ctor_set(v___x_1026_, 1, v___x_1025_);
v___x_1027_ = l_Lean_MessageData_ofName(v_mod_990_);
v___x_1028_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1028_, 0, v___x_1026_);
lean_ctor_set(v___x_1028_, 1, v___x_1027_);
v___x_1029_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__27);
v___x_1030_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1030_, 0, v___x_1028_);
lean_ctor_set(v___x_1030_, 1, v___x_1029_);
v___x_1031_ = l_Lean_MessageData_note(v___x_1030_);
v___x_1032_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1032_, 0, v_msg_959_);
lean_ctor_set(v___x_1032_, 1, v___x_1031_);
v_tag_1033_ = 0;
struct lean_results_1 _res = {v___x_1032_, v_tag_1033_};
return _res;
}
v___jp_991_:
{
lean_object* v___x_992_; lean_object* v___x_993_; lean_object* v___x_994_; lean_object* v___x_995_; lean_object* v___x_996_; lean_object* v___x_997_; lean_object* v___x_998_; lean_object* v___x_999_; lean_object* v___x_1000_; lean_object* v___x_1001_; uint8_t v_tag_1002_; 
v___x_992_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__11);
v___x_993_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_993_, 0, v___x_992_);
lean_ctor_set(v___x_993_, 1, v_c_977_);
v___x_994_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__13);
v___x_995_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_995_, 0, v___x_993_);
lean_ctor_set(v___x_995_, 1, v___x_994_);
v___x_996_ = l_Lean_MessageData_ofName(v_mod_990_);
v___x_997_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_997_, 0, v___x_995_);
lean_ctor_set(v___x_997_, 1, v___x_996_);
v___x_998_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__15);
v___x_999_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_999_, 0, v___x_997_);
lean_ctor_set(v___x_999_, 1, v___x_998_);
v___x_1000_ = l_Lean_MessageData_note(v___x_999_);
v___x_1001_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1001_, 0, v_msg_959_);
lean_ctor_set(v___x_1001_, 1, v___x_1000_);
v_tag_1002_ = 0;
struct lean_results_1 _res = {v___x_1001_, v_tag_1002_};
return _res;
}
}
else
{
lean_object* v___x_979_; lean_object* v___x_980_; lean_object* v___x_981_; lean_object* v___x_982_; lean_object* v___x_983_; lean_object* v___x_984_; uint8_t v_tag_985_; 
lean_dec_ref(v_env_965_);
lean_dec(v_declHint_960_);
v___x_979_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__7);
v___x_980_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_980_, 0, v___x_979_);
lean_ctor_set(v___x_980_, 1, v_c_977_);
v___x_981_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___closed__9);
v___x_982_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_982_, 0, v___x_980_);
lean_ctor_set(v___x_982_, 1, v___x_981_);
v___x_983_ = l_Lean_MessageData_note(v___x_982_);
v___x_984_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_984_, 0, v_msg_959_);
lean_ctor_set(v___x_984_, 1, v___x_983_);
v_tag_985_ = 0;
struct lean_results_1 _res = {v___x_984_, v_tag_985_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1034_; 
lean_dec_ref(v_env_965_);
lean_dec(v_declHint_960_);
v_tag_1034_ = 0;
struct lean_results_1 _res = {v_msg_959_, v_tag_1034_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg___boxed(lean_object* v_msg_1035_, lean_object* v_declHint_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_){
_start:
{
lean_object* v_res_1039_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_msg_1035_, v_declHint_1036_, v___y_1037_);
v_res_1039_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1039_, 0, _res.v0);
}
lean_dec(v___y_1037_);
return v_res_1039_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5(lean_object* v_msg_1040_, lean_object* v_declHint_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_, lean_object* v___y_1048_, lean_object* v___y_1049_, lean_object* v___y_1050_, lean_object* v___y_1051_){
_start:
{
lean_object* v___y_1053_; uint8_t v___y_1054_; lean_object* v___x_1055_; lean_object* v___x_1056_; uint8_t v_tag_1057_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_msg_1040_, v_declHint_1041_, v___y_1051_);
v___y_1053_ = _res.v0;
v___y_1054_ = _res.v1;
}
v___x_1055_ = l_Lean_unknownIdentifierMessageTag;
v___x_1056_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1056_, 0, v___x_1055_);
lean_ctor_set(v___x_1056_, 1, v___y_1053_);
v_tag_1057_ = 0;
struct lean_results_1 _res = {v___x_1056_, v_tag_1057_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5___boxed(lean_object* v_msg_1058_, lean_object* v_declHint_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_, lean_object* v___y_1070_){
_start:
{
lean_object* v_res_1071_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5(v_msg_1058_, v_declHint_1059_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v_res_1071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1071_, 0, _res.v0);
}
lean_dec(v___y_1069_);
lean_dec_ref(v___y_1068_);
lean_dec(v___y_1067_);
lean_dec_ref(v___y_1066_);
lean_dec(v___y_1065_);
lean_dec_ref(v___y_1064_);
lean_dec(v___y_1063_);
lean_dec_ref(v___y_1062_);
lean_dec(v___y_1061_);
lean_dec(v___y_1060_);
return v_res_1071_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1_spec__2(lean_object* v_msgData_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_){
_start:
{
lean_object* v___x_1078_; lean_object* v_env_1079_; uint8_t v___x_1080_; lean_object* v_env_1081_; lean_object* v___x_1082_; lean_object* v_toCold_1083_; lean_object* v_mctx_1084_; lean_object* v_lctx_1085_; lean_object* v_options_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; uint8_t v_tag_1089_; 
v___x_1078_ = lean_st_ref_get(v___y_1076_);
v_env_1079_ = lean_ctor_get(v___x_1078_, 0);
lean_inc_ref(v_env_1079_);
lean_dec(v___x_1078_);
v___x_1080_ = 0;
v_env_1081_ = l_Lean_Environment_setRecordingDeps(v_env_1079_, v___x_1080_);
v___x_1082_ = lean_st_ref_get(v___y_1074_);
v_toCold_1083_ = lean_ctor_get(v___y_1075_, 0);
v_mctx_1084_ = lean_ctor_get(v___x_1082_, 0);
lean_inc_ref(v_mctx_1084_);
lean_dec(v___x_1082_);
v_lctx_1085_ = lean_ctor_get(v___y_1073_, 2);
v_options_1086_ = lean_ctor_get(v_toCold_1083_, 2);
lean_inc_ref(v_options_1086_);
lean_inc_ref(v_lctx_1085_);
v___x_1087_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1087_, 0, v_env_1081_);
lean_ctor_set(v___x_1087_, 1, v_mctx_1084_);
lean_ctor_set(v___x_1087_, 2, v_lctx_1085_);
lean_ctor_set(v___x_1087_, 3, v_options_1086_);
v___x_1088_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1088_, 0, v___x_1087_);
lean_ctor_set(v___x_1088_, 1, v_msgData_1072_);
v_tag_1089_ = 0;
struct lean_results_1 _res = {v___x_1088_, v_tag_1089_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1_spec__2___boxed(lean_object* v_msgData_1090_, lean_object* v___y_1091_, lean_object* v___y_1092_, lean_object* v___y_1093_, lean_object* v___y_1094_, lean_object* v___y_1095_){
_start:
{
lean_object* v_res_1096_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1_spec__2(v_msgData_1090_, v___y_1091_, v___y_1092_, v___y_1093_, v___y_1094_);
v_res_1096_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1096_, 0, _res.v0);
}
lean_dec(v___y_1094_);
lean_dec_ref(v___y_1093_);
lean_dec(v___y_1092_);
lean_dec_ref(v___y_1091_);
return v_res_1096_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(lean_object* v_msg_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_, lean_object* v___y_1101_){
_start:
{
lean_object* v_ref_1103_; lean_object* v___y_1104_; uint8_t v___y_1105_; lean_object* v___x_1106_; uint8_t v_tag_1107_; 
v_ref_1103_ = lean_ctor_get(v___y_1100_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1_spec__2(v_msg_1097_, v___y_1098_, v___y_1099_, v___y_1100_, v___y_1101_);
v___y_1104_ = _res.v0;
v___y_1105_ = _res.v1;
}
lean_inc(v_ref_1103_);
v___x_1106_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1106_, 0, v_ref_1103_);
lean_ctor_set(v___x_1106_, 1, v___y_1104_);
v_tag_1107_ = 1;
struct lean_results_1 _res = {v___x_1106_, v_tag_1107_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg___boxed(lean_object* v_msg_1108_, lean_object* v___y_1109_, lean_object* v___y_1110_, lean_object* v___y_1111_, lean_object* v___y_1112_, lean_object* v___y_1113_){
_start:
{
lean_object* v_res_1114_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(v_msg_1108_, v___y_1109_, v___y_1110_, v___y_1111_, v___y_1112_);
v_res_1114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1114_, 0, _res.v0);
}
lean_dec(v___y_1112_);
lean_dec_ref(v___y_1111_);
lean_dec(v___y_1110_);
lean_dec_ref(v___y_1109_);
return v_res_1114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(lean_object* v_ref_1115_, lean_object* v_msg_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_, lean_object* v___y_1123_, lean_object* v___y_1124_, lean_object* v___y_1125_, lean_object* v___y_1126_){
_start:
{
lean_object* v_toCold_1128_; lean_object* v_currRecDepth_1129_; lean_object* v_ref_1130_; uint16_t v_optionFlags_1131_; uint8_t v_suppressElabErrors_1132_; uint8_t v_checkDeprecated_1133_; uint8_t v_isRecordingDeps_1134_; lean_object* v_ref_1135_; lean_object* v___x_1136_; lean_object* v___y_1137_; uint8_t v___y_1138_; 
v_toCold_1128_ = lean_ctor_get(v___y_1125_, 0);
v_currRecDepth_1129_ = lean_ctor_get(v___y_1125_, 1);
v_ref_1130_ = lean_ctor_get(v___y_1125_, 2);
v_optionFlags_1131_ = lean_ctor_get_uint16(v___y_1125_, sizeof(void*)*3);
v_suppressElabErrors_1132_ = lean_ctor_get_uint8(v___y_1125_, sizeof(void*)*3 + 2);
v_checkDeprecated_1133_ = lean_ctor_get_uint8(v___y_1125_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1134_ = lean_ctor_get_uint8(v___y_1125_, sizeof(void*)*3 + 4);
v_ref_1135_ = l_Lean_replaceRef(v_ref_1115_, v_ref_1130_);
lean_inc(v_currRecDepth_1129_);
lean_inc_ref(v_toCold_1128_);
v___x_1136_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1136_, 0, v_toCold_1128_);
lean_ctor_set(v___x_1136_, 1, v_currRecDepth_1129_);
lean_ctor_set(v___x_1136_, 2, v_ref_1135_);
lean_ctor_set_uint16(v___x_1136_, sizeof(void*)*3, v_optionFlags_1131_);
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*3 + 2, v_suppressElabErrors_1132_);
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*3 + 3, v_checkDeprecated_1133_);
lean_ctor_set_uint8(v___x_1136_, sizeof(void*)*3 + 4, v_isRecordingDeps_1134_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(v_msg_1116_, v___y_1123_, v___y_1124_, v___x_1136_, v___y_1126_);
v___y_1137_ = _res.v0;
v___y_1138_ = _res.v1;
}
lean_dec_ref_known(v___x_1136_, 3);
struct lean_results_1 _res = {v___y_1137_, v___y_1138_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___redArg___boxed(lean_object* v_ref_1139_, lean_object* v_msg_1140_, lean_object* v___y_1141_, lean_object* v___y_1142_, lean_object* v___y_1143_, lean_object* v___y_1144_, lean_object* v___y_1145_, lean_object* v___y_1146_, lean_object* v___y_1147_, lean_object* v___y_1148_, lean_object* v___y_1149_, lean_object* v___y_1150_, lean_object* v___y_1151_){
_start:
{
lean_object* v_res_1152_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(v_ref_1139_, v_msg_1140_, v___y_1141_, v___y_1142_, v___y_1143_, v___y_1144_, v___y_1145_, v___y_1146_, v___y_1147_, v___y_1148_, v___y_1149_, v___y_1150_);
v_res_1152_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1152_, 0, _res.v0);
}
lean_dec(v___y_1150_);
lean_dec_ref(v___y_1149_);
lean_dec(v___y_1148_);
lean_dec_ref(v___y_1147_);
lean_dec(v___y_1146_);
lean_dec_ref(v___y_1145_);
lean_dec(v___y_1144_);
lean_dec_ref(v___y_1143_);
lean_dec(v___y_1142_);
lean_dec(v___y_1141_);
lean_dec(v_ref_1139_);
return v_res_1152_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___redArg(lean_object* v_ref_1153_, lean_object* v_msg_1154_, lean_object* v_declHint_1155_, lean_object* v___y_1156_, lean_object* v___y_1157_, lean_object* v___y_1158_, lean_object* v___y_1159_, lean_object* v___y_1160_, lean_object* v___y_1161_, lean_object* v___y_1162_, lean_object* v___y_1163_, lean_object* v___y_1164_, lean_object* v___y_1165_){
_start:
{
lean_object* v___y_1167_; uint8_t v___y_1168_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5(v_msg_1154_, v_declHint_1155_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
v___y_1167_ = _res.v0;
v___y_1168_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(v_ref_1153_, v___y_1167_, v___y_1156_, v___y_1157_, v___y_1158_, v___y_1159_, v___y_1160_, v___y_1161_, v___y_1162_, v___y_1163_, v___y_1164_, v___y_1165_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___redArg___boxed(lean_object* v_ref_1171_, lean_object* v_msg_1172_, lean_object* v_declHint_1173_, lean_object* v___y_1174_, lean_object* v___y_1175_, lean_object* v___y_1176_, lean_object* v___y_1177_, lean_object* v___y_1178_, lean_object* v___y_1179_, lean_object* v___y_1180_, lean_object* v___y_1181_, lean_object* v___y_1182_, lean_object* v___y_1183_, lean_object* v___y_1184_){
_start:
{
lean_object* v_res_1185_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_1171_, v_msg_1172_, v_declHint_1173_, v___y_1174_, v___y_1175_, v___y_1176_, v___y_1177_, v___y_1178_, v___y_1179_, v___y_1180_, v___y_1181_, v___y_1182_, v___y_1183_);
v_res_1185_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1185_, 0, _res.v0);
}
lean_dec(v___y_1183_);
lean_dec_ref(v___y_1182_);
lean_dec(v___y_1181_);
lean_dec_ref(v___y_1180_);
lean_dec(v___y_1179_);
lean_dec_ref(v___y_1178_);
lean_dec(v___y_1177_);
lean_dec_ref(v___y_1176_);
lean_dec(v___y_1175_);
lean_dec(v___y_1174_);
lean_dec(v_ref_1171_);
return v_res_1185_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_1187_; lean_object* v___x_1188_; 
v___x_1187_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_1188_ = l_Lean_stringToMessageData(v___x_1187_);
return v___x_1188_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_1190_; lean_object* v___x_1191_; 
v___x_1190_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__2));
v___x_1191_ = l_Lean_stringToMessageData(v___x_1190_);
return v___x_1191_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_1192_, lean_object* v_constName_1193_, lean_object* v___y_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_){
_start:
{
lean_object* v___x_1205_; uint8_t v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; 
v___x_1205_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_1206_ = 0;
lean_inc(v_constName_1193_);
v___x_1207_ = l_Lean_MessageData_ofConstName(v_constName_1193_, v___x_1206_);
v___x_1208_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1205_);
lean_ctor_set(v___x_1208_, 1, v___x_1207_);
v___x_1209_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___closed__3);
v___x_1210_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1208_);
lean_ctor_set(v___x_1210_, 1, v___x_1209_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_1192_, v___x_1210_, v_constName_1193_, v___y_1194_, v___y_1195_, v___y_1196_, v___y_1197_, v___y_1198_, v___y_1199_, v___y_1200_, v___y_1201_, v___y_1202_, v___y_1203_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_1213_, lean_object* v_constName_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_, lean_object* v___y_1221_, lean_object* v___y_1222_, lean_object* v___y_1223_, lean_object* v___y_1224_, lean_object* v___y_1225_){
_start:
{
lean_object* v_res_1226_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg(v_ref_1213_, v_constName_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_, v___y_1220_, v___y_1221_, v___y_1222_, v___y_1223_, v___y_1224_);
v_res_1226_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1226_, 0, _res.v0);
}
lean_dec(v___y_1224_);
lean_dec_ref(v___y_1223_);
lean_dec(v___y_1222_);
lean_dec_ref(v___y_1221_);
lean_dec(v___y_1220_);
lean_dec_ref(v___y_1219_);
lean_dec(v___y_1218_);
lean_dec_ref(v___y_1217_);
lean_dec(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec(v_ref_1213_);
return v_res_1226_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___redArg(lean_object* v_constName_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_, lean_object* v___y_1236_, lean_object* v___y_1237_){
_start:
{
lean_object* v_ref_1239_; 
v_ref_1239_ = lean_ctor_get(v___y_1236_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg(v_ref_1239_, v_constName_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_, v___y_1236_, v___y_1237_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___redArg___boxed(lean_object* v_constName_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
lean_object* v_res_1254_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___redArg(v_constName_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v_res_1254_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1254_, 0, _res.v0);
}
lean_dec(v___y_1252_);
lean_dec_ref(v___y_1251_);
lean_dec(v___y_1250_);
lean_dec_ref(v___y_1249_);
lean_dec(v___y_1248_);
lean_dec_ref(v___y_1247_);
lean_dec(v___y_1246_);
lean_dec_ref(v___y_1245_);
lean_dec(v___y_1244_);
lean_dec(v___y_1243_);
return v_res_1254_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0(lean_object* v_constName_1255_, lean_object* v___y_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v___y_1263_, lean_object* v___y_1264_, lean_object* v___y_1265_){
_start:
{
lean_object* v___x_1267_; lean_object* v_env_1268_; uint8_t v___x_1269_; lean_object* v___x_1270_; 
v___x_1267_ = lean_st_ref_get(v___y_1265_);
v_env_1268_ = lean_ctor_get(v___x_1267_, 0);
lean_inc_ref(v_env_1268_);
lean_dec(v___x_1267_);
v___x_1269_ = 0;
v___x_1270_ = l_Lean_Environment_find_x3f(v_env_1268_, v_constName_1255_, v___x_1269_);
lean_dec_ref(v_env_1268_);
if (!lean_is_scalar(v___x_1270_))
{
lean_object* v_val_1273_; uint8_t v_tag_1274_; 
lean_dec(v_constName_1255_);
v_val_1273_ = lean_ctor_get(v___x_1270_, 0);
lean_inc(v_val_1273_);
lean_dec_ref_known(v___x_1270_, 1);
v_tag_1274_ = 0;
struct lean_results_1 _res = {v_val_1273_, v_tag_1274_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___redArg(v_constName_1255_, v___y_1256_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1263_, v___y_1264_, v___y_1265_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0___boxed(lean_object* v_constName_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_, lean_object* v___y_1285_, lean_object* v___y_1286_){
_start:
{
lean_object* v_res_1287_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0(v_constName_1275_, v___y_1276_, v___y_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_, v___y_1284_, v___y_1285_);
v_res_1287_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1287_, 0, _res.v0);
}
lean_dec(v___y_1285_);
lean_dec_ref(v___y_1284_);
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1279_);
lean_dec_ref(v___y_1278_);
lean_dec(v___y_1277_);
lean_dec(v___y_1276_);
return v_res_1287_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg(lean_object* v_cls_1291_, lean_object* v_msg_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_){
_start:
{
lean_object* v_ref_1298_; lean_object* v___y_1299_; uint8_t v___y_1300_; lean_object* v___x_1301_; lean_object* v_traceState_1302_; lean_object* v_env_1303_; lean_object* v_nextMacroScope_1304_; lean_object* v_ngen_1305_; lean_object* v_auxDeclNGen_1306_; lean_object* v_cache_1307_; lean_object* v_recordedDeps_1308_; lean_object* v_messages_1309_; lean_object* v_infoState_1310_; lean_object* v_snapshotTasks_1311_; lean_object* v___x_1313_; uint8_t v_isShared_1314_; uint8_t v_isSharedCheck_1339_; 
v_ref_1298_ = lean_ctor_get(v___y_1295_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1_spec__2(v_msg_1292_, v___y_1293_, v___y_1294_, v___y_1295_, v___y_1296_);
v___y_1299_ = _res.v0;
v___y_1300_ = _res.v1;
}
v___x_1301_ = lean_st_ref_take(v___y_1296_);
v_traceState_1302_ = lean_ctor_get(v___x_1301_, 4);
v_env_1303_ = lean_ctor_get(v___x_1301_, 0);
v_nextMacroScope_1304_ = lean_ctor_get(v___x_1301_, 1);
v_ngen_1305_ = lean_ctor_get(v___x_1301_, 2);
v_auxDeclNGen_1306_ = lean_ctor_get(v___x_1301_, 3);
v_cache_1307_ = lean_ctor_get(v___x_1301_, 5);
v_recordedDeps_1308_ = lean_ctor_get(v___x_1301_, 6);
v_messages_1309_ = lean_ctor_get(v___x_1301_, 7);
v_infoState_1310_ = lean_ctor_get(v___x_1301_, 8);
v_snapshotTasks_1311_ = lean_ctor_get(v___x_1301_, 9);
v_isSharedCheck_1339_ = !lean_is_exclusive(v___x_1301_);
if (v_isSharedCheck_1339_ == 0)
{
v___x_1313_ = v___x_1301_;
v_isShared_1314_ = v_isSharedCheck_1339_;
goto v_resetjp_1312_;
}
else
{
lean_inc(v_snapshotTasks_1311_);
lean_inc(v_infoState_1310_);
lean_inc(v_messages_1309_);
lean_inc(v_recordedDeps_1308_);
lean_inc(v_cache_1307_);
lean_inc(v_traceState_1302_);
lean_inc(v_auxDeclNGen_1306_);
lean_inc(v_ngen_1305_);
lean_inc(v_nextMacroScope_1304_);
lean_inc(v_env_1303_);
lean_dec(v___x_1301_);
v___x_1313_ = lean_box(0);
v_isShared_1314_ = v_isSharedCheck_1339_;
goto v_resetjp_1312_;
}
v_resetjp_1312_:
{
uint64_t v_tid_1315_; lean_object* v_traces_1316_; lean_object* v___x_1318_; uint8_t v_isShared_1319_; uint8_t v_isSharedCheck_1338_; 
v_tid_1315_ = lean_ctor_get_uint64(v_traceState_1302_, sizeof(void*)*1);
v_traces_1316_ = lean_ctor_get(v_traceState_1302_, 0);
v_isSharedCheck_1338_ = !lean_is_exclusive(v_traceState_1302_);
if (v_isSharedCheck_1338_ == 0)
{
v___x_1318_ = v_traceState_1302_;
v_isShared_1319_ = v_isSharedCheck_1338_;
goto v_resetjp_1317_;
}
else
{
lean_inc(v_traces_1316_);
lean_dec(v_traceState_1302_);
v___x_1318_ = lean_box(0);
v_isShared_1319_ = v_isSharedCheck_1338_;
goto v_resetjp_1317_;
}
v_resetjp_1317_:
{
lean_object* v___x_1320_; lean_object* v___x_1321_; double v___x_1322_; uint8_t v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; lean_object* v___x_1331_; 
v___x_1320_ = lean_box(0);
v___x_1321_ = lean_box(0);
v___x_1322_ = lean_float_of_bits(0ULL);
v___x_1323_ = 0;
v___x_1324_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___closed__0));
v___x_1325_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1325_, 0, v_cls_1291_);
lean_ctor_set(v___x_1325_, 1, v___x_1321_);
lean_ctor_set(v___x_1325_, 2, v___x_1324_);
lean_ctor_set_float(v___x_1325_, sizeof(void*)*3, v___x_1322_);
lean_ctor_set_float(v___x_1325_, sizeof(void*)*3 + 8, v___x_1322_);
lean_ctor_set_uint8(v___x_1325_, sizeof(void*)*3 + 16, v___x_1323_);
v___x_1326_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___closed__1));
v___x_1327_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1327_, 0, v___x_1325_);
lean_ctor_set(v___x_1327_, 1, v___y_1299_);
lean_ctor_set(v___x_1327_, 2, v___x_1326_);
lean_inc(v_ref_1298_);
v___x_1328_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1328_, 0, v_ref_1298_);
lean_ctor_set(v___x_1328_, 1, v___x_1327_);
v___x_1329_ = l_Lean_PersistentArray_push___redArg(v_traces_1316_, v___x_1328_);
if (v_isShared_1319_ == 0)
{
lean_ctor_set(v___x_1318_, 0, v___x_1329_);
v___x_1331_ = v___x_1318_;
goto v_reusejp_1330_;
}
else
{
lean_object* v_reuseFailAlloc_1337_; 
v_reuseFailAlloc_1337_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1337_, 0, v___x_1329_);
lean_ctor_set_uint64(v_reuseFailAlloc_1337_, sizeof(void*)*1, v_tid_1315_);
v___x_1331_ = v_reuseFailAlloc_1337_;
goto v_reusejp_1330_;
}
v_reusejp_1330_:
{
lean_object* v___x_1333_; 
if (v_isShared_1314_ == 0)
{
lean_ctor_set(v___x_1313_, 4, v___x_1331_);
v___x_1333_ = v___x_1313_;
goto v_reusejp_1332_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_env_1303_);
lean_ctor_set(v_reuseFailAlloc_1336_, 1, v_nextMacroScope_1304_);
lean_ctor_set(v_reuseFailAlloc_1336_, 2, v_ngen_1305_);
lean_ctor_set(v_reuseFailAlloc_1336_, 3, v_auxDeclNGen_1306_);
lean_ctor_set(v_reuseFailAlloc_1336_, 4, v___x_1331_);
lean_ctor_set(v_reuseFailAlloc_1336_, 5, v_cache_1307_);
lean_ctor_set(v_reuseFailAlloc_1336_, 6, v_recordedDeps_1308_);
lean_ctor_set(v_reuseFailAlloc_1336_, 7, v_messages_1309_);
lean_ctor_set(v_reuseFailAlloc_1336_, 8, v_infoState_1310_);
lean_ctor_set(v_reuseFailAlloc_1336_, 9, v_snapshotTasks_1311_);
v___x_1333_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1332_;
}
v_reusejp_1332_:
{
lean_object* v___x_1334_; uint8_t v_tag_1335_; 
v___x_1334_ = lean_st_ref_put(v___y_1296_, v___x_1333_);
v_tag_1335_ = 0;
struct lean_results_1 _res = {v___x_1320_, v_tag_1335_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg___boxed(lean_object* v_cls_1340_, lean_object* v_msg_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_, lean_object* v___y_1346_){
_start:
{
lean_object* v_res_1347_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg(v_cls_1340_, v_msg_1341_, v___y_1342_, v___y_1343_, v___y_1344_, v___y_1345_);
v_res_1347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1347_, 0, _res.v0);
}
lean_dec(v___y_1345_);
lean_dec_ref(v___y_1344_);
lean_dec(v___y_1343_);
lean_dec_ref(v___y_1342_);
return v_res_1347_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__1(void){
_start:
{
lean_object* v___x_1349_; lean_object* v___x_1350_; 
v___x_1349_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__0));
v___x_1350_ = l_Lean_stringToMessageData(v___x_1349_);
return v___x_1350_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__3(void){
_start:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; 
v___x_1352_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__2));
v___x_1353_ = l_Lean_stringToMessageData(v___x_1352_);
return v___x_1353_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10(void){
_start:
{
lean_object* v___x_1364_; lean_object* v___x_1365_; lean_object* v___x_1366_; 
v___x_1364_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7));
v___x_1365_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__9));
v___x_1366_ = l_Lean_Name_append(v___x_1365_, v___x_1364_);
return v___x_1366_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__12(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; 
v___x_1368_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__11));
v___x_1369_ = l_Lean_stringToMessageData(v___x_1368_);
return v___x_1369_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus(lean_object* v_e_1382_, lean_object* v_isCongrToPrevSplit_1383_, lean_object* v_a_1384_, lean_object* v_a_1385_, lean_object* v_a_1386_, lean_object* v_a_1387_, lean_object* v_a_1388_, lean_object* v_a_1389_, lean_object* v_a_1390_, lean_object* v_a_1391_, lean_object* v_a_1392_, lean_object* v_a_1393_){
_start:
{
lean_object* v___y_1405_; lean_object* v___y_1406_; lean_object* v___y_1407_; lean_object* v___y_1408_; lean_object* v___y_1409_; lean_object* v___y_1410_; uint8_t v___y_1419_; lean_object* v___y_1420_; lean_object* v___y_1421_; lean_object* v___y_1422_; lean_object* v___y_1423_; lean_object* v___y_1424_; lean_object* v___y_1425_; lean_object* v___y_1426_; lean_object* v___y_1427_; lean_object* v___y_1428_; lean_object* v___y_1429_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1476_; lean_object* v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v___y_1481_; lean_object* v___y_1482_; lean_object* v___y_1537_; uint8_t v___y_1538_; 
lean_inc_ref(v_e_1382_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1382_, v_a_1391_);
v___y_1537_ = _res.v0;
v___y_1538_ = _res.v1;
}
if (v___y_1538_ == 0)
{
lean_object* v___x_1539_; uint8_t v___x_1540_; 
v___x_1539_ = l_Lean_Expr_cleanupAnnotations(v___y_1537_);
lean_dec(v___y_1537_);
v___x_1540_ = l_Lean_Expr_isApp(v___x_1539_);
if (v___x_1540_ == 0)
{
lean_dec_ref(v___x_1539_);
v___y_1473_ = v_a_1384_;
v___y_1474_ = v_a_1385_;
v___y_1475_ = v_a_1386_;
v___y_1476_ = v_a_1387_;
v___y_1477_ = v_a_1388_;
v___y_1478_ = v_a_1389_;
v___y_1479_ = v_a_1390_;
v___y_1480_ = v_a_1391_;
v___y_1481_ = v_a_1392_;
v___y_1482_ = v_a_1393_;
goto v___jp_1472_;
}
else
{
lean_object* v_arg_1541_; lean_object* v___x_1542_; lean_object* v___x_1543_; uint8_t v___x_1544_; 
v_arg_1541_ = lean_ctor_get(v___x_1539_, 1);
lean_inc_ref(v_arg_1541_);
v___x_1542_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1539_);
lean_dec_ref(v___x_1539_);
v___x_1543_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__14));
v___x_1544_ = l_Lean_Expr_isConstOf(v___x_1542_, v___x_1543_);
if (v___x_1544_ == 0)
{
uint8_t v___x_1545_; 
v___x_1545_ = l_Lean_Expr_isApp(v___x_1542_);
if (v___x_1545_ == 0)
{
lean_dec_ref(v___x_1542_);
lean_dec_ref(v_arg_1541_);
v___y_1473_ = v_a_1384_;
v___y_1474_ = v_a_1385_;
v___y_1475_ = v_a_1386_;
v___y_1476_ = v_a_1387_;
v___y_1477_ = v_a_1388_;
v___y_1478_ = v_a_1389_;
v___y_1479_ = v_a_1390_;
v___y_1480_ = v_a_1391_;
v___y_1481_ = v_a_1392_;
v___y_1482_ = v_a_1393_;
goto v___jp_1472_;
}
else
{
lean_object* v_arg_1546_; lean_object* v___x_1547_; lean_object* v___x_1548_; uint8_t v___x_1549_; 
v_arg_1546_ = lean_ctor_get(v___x_1542_, 1);
lean_inc_ref(v_arg_1546_);
v___x_1547_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1542_);
lean_dec_ref(v___x_1542_);
v___x_1548_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__16));
v___x_1549_ = l_Lean_Expr_isConstOf(v___x_1547_, v___x_1548_);
if (v___x_1549_ == 0)
{
lean_object* v___x_1550_; uint8_t v___x_1551_; 
v___x_1550_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__18));
v___x_1551_ = l_Lean_Expr_isConstOf(v___x_1547_, v___x_1550_);
if (v___x_1551_ == 0)
{
uint8_t v___x_1552_; 
v___x_1552_ = l_Lean_Expr_isApp(v___x_1547_);
if (v___x_1552_ == 0)
{
lean_dec_ref(v___x_1547_);
lean_dec_ref(v_arg_1546_);
lean_dec_ref(v_arg_1541_);
v___y_1473_ = v_a_1384_;
v___y_1474_ = v_a_1385_;
v___y_1475_ = v_a_1386_;
v___y_1476_ = v_a_1387_;
v___y_1477_ = v_a_1388_;
v___y_1478_ = v_a_1389_;
v___y_1479_ = v_a_1390_;
v___y_1480_ = v_a_1391_;
v___y_1481_ = v_a_1392_;
v___y_1482_ = v_a_1393_;
goto v___jp_1472_;
}
else
{
lean_object* v___x_1553_; lean_object* v___x_1554_; uint8_t v___x_1555_; 
v___x_1553_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1547_);
lean_dec_ref(v___x_1547_);
v___x_1554_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__20));
v___x_1555_ = l_Lean_Expr_isConstOf(v___x_1553_, v___x_1554_);
lean_dec_ref(v___x_1553_);
if (v___x_1555_ == 0)
{
lean_dec_ref(v_arg_1546_);
lean_dec_ref(v_arg_1541_);
v___y_1473_ = v_a_1384_;
v___y_1474_ = v_a_1385_;
v___y_1475_ = v_a_1386_;
v___y_1476_ = v_a_1387_;
v___y_1477_ = v_a_1388_;
v___y_1478_ = v_a_1389_;
v___y_1479_ = v_a_1390_;
v___y_1480_ = v_a_1391_;
v___y_1481_ = v_a_1392_;
v___y_1482_ = v_a_1393_;
goto v___jp_1472_;
}
else
{
uint8_t v___x_1556_; 
lean_dec_ref(v_isCongrToPrevSplit_1383_);
v___x_1556_ = l_Lean_Meta_Grind_isMorallyIff(v_e_1382_);
if (v___x_1556_ == 0)
{
lean_object* v___x_1557_; lean_object* v___x_1558_; uint8_t v_tag_1559_; 
lean_dec_ref(v_arg_1546_);
lean_dec_ref(v_arg_1541_);
lean_dec_ref(v_e_1382_);
v___x_1557_ = lean_unsigned_to_nat(2u);
v___x_1558_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_1558_, 0, v___x_1557_);
lean_ctor_set_uint8(v___x_1558_, sizeof(void*)*1, v___x_1556_);
lean_ctor_set_uint8(v___x_1558_, sizeof(void*)*1 + 1, v___x_1556_);
v_tag_1559_ = 0;
struct lean_results_1 _res = {v___x_1558_, v_tag_1559_};
return _res;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkIffStatus___redArg(v_e_1382_, v_arg_1546_, v_arg_1541_, v_a_1384_, v_a_1388_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_);
}
}
}
}
else
{
lean_dec_ref(v___x_1547_);
lean_dec_ref(v_isCongrToPrevSplit_1383_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDisjunctStatus___redArg(v_e_1382_, v_arg_1546_, v_arg_1541_, v_a_1384_, v_a_1388_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_);
}
}
else
{
lean_dec_ref(v___x_1547_);
lean_dec_ref(v_isCongrToPrevSplit_1383_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkConjunctStatus___redArg(v_e_1382_, v_arg_1546_, v_arg_1541_, v_a_1384_, v_a_1388_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_);
}
}
}
else
{
lean_dec_ref(v___x_1542_);
lean_dec_ref(v_isCongrToPrevSplit_1383_);
lean_dec_ref(v_e_1382_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___redArg(v_arg_1541_, v_a_1384_, v_a_1388_, v_a_1390_, v_a_1391_, v_a_1392_, v_a_1393_);
}
}
}
else
{
uint8_t v_tag_1568_; 
lean_dec_ref(v_isCongrToPrevSplit_1383_);
lean_dec_ref(v_e_1382_);
v_tag_1568_ = 1;
struct lean_results_1 _res = {v___y_1537_, v_tag_1568_};
return _res;
}
v___jp_1395_:
{
lean_object* v___x_1396_; uint8_t v_tag_1397_; 
v___x_1396_ = lean_box(0);
v_tag_1397_ = 0;
struct lean_results_1 _res = {v___x_1396_, v_tag_1397_};
return _res;
}
v___jp_1398_:
{
lean_object* v___x_1399_; uint8_t v_tag_1400_; 
v___x_1399_ = lean_box(0);
v_tag_1400_ = 0;
struct lean_results_1 _res = {v___x_1399_, v_tag_1400_};
return _res;
}
v___jp_1401_:
{
lean_object* v___x_1402_; uint8_t v_tag_1403_; 
v___x_1402_ = lean_box(0);
v_tag_1403_ = 0;
struct lean_results_1 _res = {v___x_1402_, v_tag_1403_};
return _res;
}
v___jp_1404_:
{
lean_object* v___x_1411_; lean_object* v___x_1412_; lean_object* v___x_1413_; lean_object* v___x_1414_; lean_object* v___x_1415_; 
v___x_1411_ = lean_unsigned_to_nat(1u);
v___x_1412_ = l_Lean_Expr_getAppNumArgs(v_e_1382_);
v___x_1413_ = lean_nat_sub(v___x_1412_, v___x_1411_);
lean_dec(v___x_1412_);
v___x_1414_ = lean_nat_sub(v___x_1413_, v___x_1411_);
lean_dec(v___x_1413_);
v___x_1415_ = l_Lean_Expr_getRevArg_x21(v_e_1382_, v___x_1414_);
lean_dec_ref(v_e_1382_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkEMStatus___redArg(v___x_1415_, v___y_1408_, v___y_1409_, v___y_1405_, v___y_1410_, v___y_1407_, v___y_1406_);
}
v___jp_1418_:
{
uint8_t v___x_1430_; 
v___x_1430_ = l_Lean_Expr_isFVar(v_e_1382_);
if (v___x_1430_ == 0)
{
lean_object* v___x_1431_; uint8_t v_tag_1432_; 
lean_dec_ref(v_e_1382_);
v___x_1431_ = lean_box(1);
v_tag_1432_ = 0;
struct lean_results_1 _res = {v___x_1431_, v_tag_1432_};
return _res;
}
else
{
lean_object* v___x_1433_; 
lean_inc_ref(v_e_1382_);
v___x_1433_ = lean_infer_type(v_e_1382_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
if (lean_ptr_tag(v___x_1433_) == 0)
{
lean_object* v_a_1434_; lean_object* v___y_1435_; uint8_t v___y_1436_; 
v_a_1434_ = lean_ctor_get(v___x_1433_, 0);
lean_inc(v_a_1434_);
lean_dec_ref_known(v___x_1433_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_1434_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v___y_1435_ = _res.v0;
v___y_1436_ = _res.v1;
}
if (v___y_1436_ == 0)
{
lean_object* v___x_1437_; lean_object* v___x_1438_; lean_object* v___x_1439_; lean_object* v___x_1440_; lean_object* v___x_1441_; lean_object* v___x_1442_; lean_object* v___x_1443_; lean_object* v___x_1444_; 
v___x_1437_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__1, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__1);
v___x_1438_ = l_Lean_MessageData_ofExpr(v_e_1382_);
v___x_1439_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1439_, 0, v___x_1437_);
lean_ctor_set(v___x_1439_, 1, v___x_1438_);
v___x_1440_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__3, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__3);
v___x_1441_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1441_, 0, v___x_1439_);
lean_ctor_set(v___x_1441_, 1, v___x_1440_);
lean_inc(v___y_1435_);
v___x_1442_ = l_Lean_indentExpr(v___y_1435_);
v___x_1443_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1443_, 0, v___x_1441_);
lean_ctor_set(v___x_1443_, 1, v___x_1442_);
v___x_1444_ = l_Lean_Expr_getAppFn(v___y_1435_);
lean_dec(v___y_1435_);
if (lean_ptr_tag(v___x_1444_) == 4)
{
lean_object* v_declName_1445_; lean_object* v___y_1446_; uint8_t v___y_1447_; 
v_declName_1445_ = lean_ctor_get(v___x_1444_, 0);
lean_inc(v_declName_1445_);
lean_dec_ref_known(v___x_1444_, 2);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0(v_declName_1445_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v___y_1446_ = _res.v0;
v___y_1447_ = _res.v1;
}
if (v___y_1447_ == 0)
{
if (lean_obj_tag(v___y_1446_) == 5)
{
lean_object* v_val_1448_; lean_object* v_ctors_1449_; uint8_t v_isRec_1450_; lean_object* v___x_1451_; lean_object* v___x_1452_; uint8_t v_tag_1453_; 
lean_dec_ref_known(v___x_1443_, 2);
v_val_1448_ = lean_ctor_get(v___y_1446_, 0);
lean_inc_ref(v_val_1448_);
lean_dec_ref_known(v___y_1446_, 1);
v_ctors_1449_ = lean_ctor_get(v_val_1448_, 4);
lean_inc(v_ctors_1449_);
v_isRec_1450_ = lean_ctor_get_uint8(v_val_1448_, sizeof(void*)*6);
lean_dec_ref(v_val_1448_);
v___x_1451_ = l_List_lengthTR___redArg(v_ctors_1449_);
lean_dec(v_ctors_1449_);
v___x_1452_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_1452_, 0, v___x_1451_);
lean_ctor_set_uint8(v___x_1452_, sizeof(void*)*1, v_isRec_1450_);
lean_ctor_set_uint8(v___x_1452_, sizeof(void*)*1 + 1, v___y_1419_);
v_tag_1453_ = 0;
struct lean_results_1 _res = {v___x_1452_, v_tag_1453_};
return _res;
}
else
{
lean_object* v___y_1454_; uint8_t v___y_1455_; 
lean_dec(v___y_1446_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_1424_);
v___y_1454_ = _res.v0;
v___y_1455_ = _res.v1;
}
if (v___y_1455_ == 0)
{
uint8_t v_verbose_1456_; 
v_verbose_1456_ = lean_ctor_get_uint8(v___y_1454_, 0);
lean_dec(v___y_1454_);
if (v_verbose_1456_ == 0)
{
lean_dec_ref_known(v___x_1443_, 2);
goto v___jp_1398_;
}
else
{
lean_object* v___y_1457_; uint8_t v___y_1458_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1443_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v___y_1457_ = _res.v0;
v___y_1458_ = _res.v1;
}
if (v___y_1458_ == 0)
{
lean_dec(v___y_1457_);
goto v___jp_1398_;
}
else
{
uint8_t v_tag_1459_; 
v_tag_1459_ = 1;
struct lean_results_1 _res = {v___y_1457_, v_tag_1459_};
return _res;
}
}
}
else
{
uint8_t v_tag_1460_; 
lean_dec_ref_known(v___x_1443_, 2);
v_tag_1460_ = 1;
struct lean_results_1 _res = {v___y_1454_, v_tag_1460_};
return _res;
}
}
}
else
{
uint8_t v_tag_1461_; 
lean_dec_ref_known(v___x_1443_, 2);
v_tag_1461_ = 1;
struct lean_results_1 _res = {v___y_1446_, v_tag_1461_};
return _res;
}
}
else
{
lean_object* v___y_1462_; uint8_t v___y_1463_; 
lean_dec_ref(v___x_1444_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_1424_);
v___y_1462_ = _res.v0;
v___y_1463_ = _res.v1;
}
if (v___y_1463_ == 0)
{
uint8_t v_verbose_1464_; 
v_verbose_1464_ = lean_ctor_get_uint8(v___y_1462_, 0);
lean_dec(v___y_1462_);
if (v_verbose_1464_ == 0)
{
lean_dec_ref_known(v___x_1443_, 2);
goto v___jp_1401_;
}
else
{
lean_object* v___y_1465_; uint8_t v___y_1466_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1443_, v___y_1424_, v___y_1425_, v___y_1426_, v___y_1427_, v___y_1428_, v___y_1429_);
v___y_1465_ = _res.v0;
v___y_1466_ = _res.v1;
}
if (v___y_1466_ == 0)
{
lean_dec(v___y_1465_);
goto v___jp_1401_;
}
else
{
uint8_t v_tag_1467_; 
v_tag_1467_ = 1;
struct lean_results_1 _res = {v___y_1465_, v_tag_1467_};
return _res;
}
}
}
else
{
uint8_t v_tag_1468_; 
lean_dec_ref_known(v___x_1443_, 2);
v_tag_1468_ = 1;
struct lean_results_1 _res = {v___y_1462_, v_tag_1468_};
return _res;
}
}
}
else
{
uint8_t v_tag_1469_; 
lean_dec_ref(v_e_1382_);
v_tag_1469_ = 1;
struct lean_results_1 _res = {v___y_1435_, v_tag_1469_};
return _res;
}
}
else
{
lean_object* v_a_1470_; uint8_t v_tag_1471_; 
lean_dec_ref(v_e_1382_);
v_a_1470_ = lean_ctor_get(v___x_1433_, 0);
lean_inc(v_a_1470_);
lean_dec_ref_known(v___x_1433_, 1);
v_tag_1471_ = 1;
struct lean_results_1 _res = {v_a_1470_, v_tag_1471_};
return _res;
}
}
}
v___jp_1472_:
{
uint8_t v___x_1483_; 
v___x_1483_ = l_Lean_Meta_Grind_isIte(v_e_1382_);
if (v___x_1483_ == 0)
{
uint8_t v___x_1484_; 
v___x_1484_ = l_Lean_Meta_Grind_isDIte(v_e_1382_);
if (v___x_1484_ == 0)
{
lean_object* v___y_1485_; uint8_t v___y_1486_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isResolvedCaseSplit___redArg(v_e_1382_, v___y_1473_);
v___y_1485_ = _res.v0;
v___y_1486_ = _res.v1;
}
if (v___y_1486_ == 0)
{
uint8_t v___x_1487_; 
v___x_1487_ = lean_unbox(v___y_1485_);
lean_dec(v___y_1485_);
if (v___x_1487_ == 0)
{
lean_object* v___x_1488_; uint8_t v___x_1489_; 
lean_inc_ref(v_e_1382_);
v___x_1488_ = lean_apply_1(v_isCongrToPrevSplit_1383_, v_e_1382_);
v___x_1489_ = lean_unbox(v___x_1488_);
if (v___x_1489_ == 0)
{
lean_object* v___x_1490_; lean_object* v_env_1491_; lean_object* v___x_1492_; 
v___x_1490_ = lean_st_ref_get(v___y_1482_);
v_env_1491_ = lean_ctor_get(v___x_1490_, 0);
lean_inc_ref(v_env_1491_);
lean_dec(v___x_1490_);
v___x_1492_ = l_Lean_Meta_isMatcherAppCore_x3f(v_env_1491_, v_e_1382_);
lean_dec_ref(v_env_1491_);
if (lean_obj_tag(v___x_1492_) == 1)
{
lean_object* v_val_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; uint8_t v___x_1496_; uint8_t v___x_1497_; uint8_t v_tag_1498_; 
lean_dec_ref(v_e_1382_);
v_val_1493_ = lean_ctor_get(v___x_1492_, 0);
lean_inc(v_val_1493_);
lean_dec_ref_known(v___x_1492_, 1);
v___x_1494_ = l_Lean_Meta_Match_MatcherInfo_numAlts(v_val_1493_);
lean_dec(v_val_1493_);
v___x_1495_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_1495_, 0, v___x_1494_);
v___x_1496_ = lean_unbox(v___x_1488_);
lean_ctor_set_uint8(v___x_1495_, sizeof(void*)*1, v___x_1496_);
v___x_1497_ = lean_unbox(v___x_1488_);
lean_ctor_set_uint8(v___x_1495_, sizeof(void*)*1 + 1, v___x_1497_);
v_tag_1498_ = 0;
struct lean_results_1 _res = {v___x_1495_, v_tag_1498_};
return _res;
}
else
{
lean_object* v___x_1499_; 
lean_dec(v___x_1492_);
v___x_1499_ = l_Lean_Expr_getAppFn(v_e_1382_);
if (lean_ptr_tag(v___x_1499_) == 4)
{
lean_object* v_declName_1500_; lean_object* v___y_1501_; uint8_t v___y_1502_; 
v_declName_1500_ = lean_ctor_get(v___x_1499_, 0);
lean_inc(v_declName_1500_);
lean_dec_ref_known(v___x_1499_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_isInductivePredicate_x3f(v_declName_1500_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_);
v___y_1501_ = _res.v0;
v___y_1502_ = _res.v1;
}
lean_dec(v_declName_1500_);
if (v___y_1502_ == 0)
{
if (lean_obj_tag(v___y_1501_) == 1)
{
lean_object* v_val_1503_; lean_object* v___y_1504_; uint8_t v___y_1505_; 
v_val_1503_ = lean_ctor_get(v___y_1501_, 0);
lean_inc(v_val_1503_);
lean_dec_ref_known(v___y_1501_, 1);
lean_inc_ref(v_e_1382_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_1382_, v___y_1473_, v___y_1477_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_);
v___y_1504_ = _res.v0;
v___y_1505_ = _res.v1;
}
if (v___y_1505_ == 0)
{
uint8_t v___x_1506_; 
v___x_1506_ = lean_unbox(v___y_1504_);
lean_dec(v___y_1504_);
if (v___x_1506_ == 0)
{
uint8_t v___x_1507_; 
lean_dec(v_val_1503_);
v___x_1507_ = lean_unbox(v___x_1488_);
v___y_1419_ = v___x_1507_;
v___y_1420_ = v___y_1473_;
v___y_1421_ = v___y_1474_;
v___y_1422_ = v___y_1475_;
v___y_1423_ = v___y_1476_;
v___y_1424_ = v___y_1477_;
v___y_1425_ = v___y_1478_;
v___y_1426_ = v___y_1479_;
v___y_1427_ = v___y_1480_;
v___y_1428_ = v___y_1481_;
v___y_1429_ = v___y_1482_;
goto v___jp_1418_;
}
else
{
lean_object* v_ctors_1508_; uint8_t v_isRec_1509_; lean_object* v___x_1510_; lean_object* v___x_1511_; uint8_t v___x_1512_; uint8_t v_tag_1513_; 
lean_dec_ref(v_e_1382_);
v_ctors_1508_ = lean_ctor_get(v_val_1503_, 4);
lean_inc(v_ctors_1508_);
v_isRec_1509_ = lean_ctor_get_uint8(v_val_1503_, sizeof(void*)*6);
lean_dec(v_val_1503_);
v___x_1510_ = l_List_lengthTR___redArg(v_ctors_1508_);
lean_dec(v_ctors_1508_);
v___x_1511_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_1511_, 0, v___x_1510_);
lean_ctor_set_uint8(v___x_1511_, sizeof(void*)*1, v_isRec_1509_);
v___x_1512_ = lean_unbox(v___x_1488_);
lean_ctor_set_uint8(v___x_1511_, sizeof(void*)*1 + 1, v___x_1512_);
v_tag_1513_ = 0;
struct lean_results_1 _res = {v___x_1511_, v_tag_1513_};
return _res;
}
}
else
{
uint8_t v_tag_1514_; 
lean_dec(v_val_1503_);
lean_dec_ref(v_e_1382_);
v_tag_1514_ = 1;
struct lean_results_1 _res = {v___y_1504_, v_tag_1514_};
return _res;
}
}
else
{
uint8_t v___x_1515_; 
lean_dec(v___y_1501_);
v___x_1515_ = lean_unbox(v___x_1488_);
v___y_1419_ = v___x_1515_;
v___y_1420_ = v___y_1473_;
v___y_1421_ = v___y_1474_;
v___y_1422_ = v___y_1475_;
v___y_1423_ = v___y_1476_;
v___y_1424_ = v___y_1477_;
v___y_1425_ = v___y_1478_;
v___y_1426_ = v___y_1479_;
v___y_1427_ = v___y_1480_;
v___y_1428_ = v___y_1481_;
v___y_1429_ = v___y_1482_;
goto v___jp_1418_;
}
}
else
{
uint8_t v_tag_1516_; 
lean_dec_ref(v_e_1382_);
v_tag_1516_ = 1;
struct lean_results_1 _res = {v___y_1501_, v_tag_1516_};
return _res;
}
}
else
{
uint8_t v___x_1517_; 
lean_dec_ref(v___x_1499_);
v___x_1517_ = lean_unbox(v___x_1488_);
v___y_1419_ = v___x_1517_;
v___y_1420_ = v___y_1473_;
v___y_1421_ = v___y_1474_;
v___y_1422_ = v___y_1475_;
v___y_1423_ = v___y_1476_;
v___y_1424_ = v___y_1477_;
v___y_1425_ = v___y_1478_;
v___y_1426_ = v___y_1479_;
v___y_1427_ = v___y_1480_;
v___y_1428_ = v___y_1481_;
v___y_1429_ = v___y_1482_;
goto v___jp_1418_;
}
}
}
else
{
lean_object* v___x_1518_; uint8_t v_tag_1519_; 
lean_dec_ref(v_e_1382_);
v___x_1518_ = lean_box(0);
v_tag_1519_ = 0;
struct lean_results_1 _res = {v___x_1518_, v_tag_1519_};
return _res;
}
}
else
{
lean_object* v_toCold_1520_; lean_object* v_options_1521_; uint8_t v_hasTrace_1522_; 
lean_dec_ref(v_isCongrToPrevSplit_1383_);
v_toCold_1520_ = lean_ctor_get(v___y_1481_, 0);
v_options_1521_ = lean_ctor_get(v_toCold_1520_, 2);
v_hasTrace_1522_ = lean_ctor_get_uint8(v_options_1521_, sizeof(void*)*1);
if (v_hasTrace_1522_ == 0)
{
lean_dec_ref(v_e_1382_);
goto v___jp_1395_;
}
else
{
lean_object* v_inheritedTraceOptions_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; uint8_t v___x_1526_; 
v_inheritedTraceOptions_1523_ = lean_ctor_get(v_toCold_1520_, 11);
v___x_1524_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7));
v___x_1525_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10);
v___x_1526_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1523_, v_options_1521_, v___x_1525_);
if (v___x_1526_ == 0)
{
lean_dec_ref(v_e_1382_);
goto v___jp_1395_;
}
else
{
lean_object* v___y_1527_; uint8_t v___y_1528_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1473_, v___y_1474_, v___y_1475_, v___y_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_);
v___y_1527_ = _res.v0;
v___y_1528_ = _res.v1;
}
if (v___y_1528_ == 0)
{
lean_object* v___x_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___y_1532_; uint8_t v___y_1533_; 
lean_dec(v___y_1527_);
v___x_1529_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__12, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__12_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__12);
v___x_1530_ = l_Lean_MessageData_ofExpr(v_e_1382_);
v___x_1531_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1531_, 0, v___x_1529_);
lean_ctor_set(v___x_1531_, 1, v___x_1530_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg(v___x_1524_, v___x_1531_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_);
v___y_1532_ = _res.v0;
v___y_1533_ = _res.v1;
}
if (v___y_1533_ == 0)
{
lean_dec(v___y_1532_);
goto v___jp_1395_;
}
else
{
uint8_t v_tag_1534_; 
v_tag_1534_ = 1;
struct lean_results_1 _res = {v___y_1532_, v_tag_1534_};
return _res;
}
}
else
{
uint8_t v_tag_1535_; 
lean_dec_ref(v_e_1382_);
v_tag_1535_ = 1;
struct lean_results_1 _res = {v___y_1527_, v_tag_1535_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1536_; 
lean_dec_ref(v_isCongrToPrevSplit_1383_);
lean_dec_ref(v_e_1382_);
v_tag_1536_ = 1;
struct lean_results_1 _res = {v___y_1485_, v_tag_1536_};
return _res;
}
}
else
{
lean_dec_ref(v_isCongrToPrevSplit_1383_);
v___y_1405_ = v___y_1479_;
v___y_1406_ = v___y_1482_;
v___y_1407_ = v___y_1481_;
v___y_1408_ = v___y_1473_;
v___y_1409_ = v___y_1477_;
v___y_1410_ = v___y_1480_;
goto v___jp_1404_;
}
}
else
{
lean_dec_ref(v_isCongrToPrevSplit_1383_);
v___y_1405_ = v___y_1479_;
v___y_1406_ = v___y_1482_;
v___y_1407_ = v___y_1481_;
v___y_1408_ = v___y_1473_;
v___y_1409_ = v___y_1477_;
v___y_1410_ = v___y_1480_;
goto v___jp_1404_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___boxed(lean_object* v_e_1569_, lean_object* v_isCongrToPrevSplit_1570_, lean_object* v_a_1571_, lean_object* v_a_1572_, lean_object* v_a_1573_, lean_object* v_a_1574_, lean_object* v_a_1575_, lean_object* v_a_1576_, lean_object* v_a_1577_, lean_object* v_a_1578_, lean_object* v_a_1579_, lean_object* v_a_1580_, lean_object* v_a_1581_){
_start:
{
lean_object* v_res_1582_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus(v_e_1569_, v_isCongrToPrevSplit_1570_, v_a_1571_, v_a_1572_, v_a_1573_, v_a_1574_, v_a_1575_, v_a_1576_, v_a_1577_, v_a_1578_, v_a_1579_, v_a_1580_);
v_res_1582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1582_, 0, _res.v0);
}
lean_dec(v_a_1580_);
lean_dec_ref(v_a_1579_);
lean_dec(v_a_1578_);
lean_dec_ref(v_a_1577_);
lean_dec(v_a_1576_);
lean_dec_ref(v_a_1575_);
lean_dec(v_a_1574_);
lean_dec_ref(v_a_1573_);
lean_dec(v_a_1572_);
lean_dec(v_a_1571_);
return v_res_1582_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1(lean_object* v_cls_1583_, lean_object* v_msg_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg(v_cls_1583_, v_msg_1584_, v___y_1591_, v___y_1592_, v___y_1593_, v___y_1594_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___boxed(lean_object* v_cls_1598_, lean_object* v_msg_1599_, lean_object* v___y_1600_, lean_object* v___y_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_){
_start:
{
lean_object* v_res_1611_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1(v_cls_1598_, v_msg_1599_, v___y_1600_, v___y_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_);
v_res_1611_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1611_, 0, _res.v0);
}
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
lean_dec(v___y_1603_);
lean_dec_ref(v___y_1602_);
lean_dec(v___y_1601_);
lean_dec(v___y_1600_);
return v_res_1611_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0(lean_object* v_00_u03b1_1612_, lean_object* v_constName_1613_, lean_object* v___y_1614_, lean_object* v___y_1615_, lean_object* v___y_1616_, lean_object* v___y_1617_, lean_object* v___y_1618_, lean_object* v___y_1619_, lean_object* v___y_1620_, lean_object* v___y_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___redArg(v_constName_1613_, v___y_1614_, v___y_1615_, v___y_1616_, v___y_1617_, v___y_1618_, v___y_1619_, v___y_1620_, v___y_1621_, v___y_1622_, v___y_1623_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1627_, lean_object* v_constName_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_, lean_object* v___y_1632_, lean_object* v___y_1633_, lean_object* v___y_1634_, lean_object* v___y_1635_, lean_object* v___y_1636_, lean_object* v___y_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_){
_start:
{
lean_object* v_res_1640_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0(v_00_u03b1_1627_, v_constName_1628_, v___y_1629_, v___y_1630_, v___y_1631_, v___y_1632_, v___y_1633_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_, v___y_1638_);
v_res_1640_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1640_, 0, _res.v0);
}
lean_dec(v___y_1638_);
lean_dec_ref(v___y_1637_);
lean_dec(v___y_1636_);
lean_dec_ref(v___y_1635_);
lean_dec(v___y_1634_);
lean_dec_ref(v___y_1633_);
lean_dec(v___y_1632_);
lean_dec_ref(v___y_1631_);
lean_dec(v___y_1630_);
lean_dec(v___y_1629_);
return v_res_1640_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_1641_, lean_object* v_ref_1642_, lean_object* v_constName_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___redArg(v_ref_1642_, v_constName_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_, v___y_1653_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_1657_, lean_object* v_ref_1658_, lean_object* v_constName_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_, lean_object* v___y_1666_, lean_object* v___y_1667_, lean_object* v___y_1668_, lean_object* v___y_1669_, lean_object* v___y_1670_){
_start:
{
lean_object* v_res_1671_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1(v_00_u03b1_1657_, v_ref_1658_, v_constName_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_, v___y_1666_, v___y_1667_, v___y_1668_, v___y_1669_);
v_res_1671_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1671_, 0, _res.v0);
}
lean_dec(v___y_1669_);
lean_dec_ref(v___y_1668_);
lean_dec(v___y_1667_);
lean_dec_ref(v___y_1666_);
lean_dec(v___y_1665_);
lean_dec_ref(v___y_1664_);
lean_dec(v___y_1663_);
lean_dec_ref(v___y_1662_);
lean_dec(v___y_1661_);
lean_dec(v___y_1660_);
lean_dec(v_ref_1658_);
return v_res_1671_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4(lean_object* v_00_u03b1_1672_, lean_object* v_ref_1673_, lean_object* v_msg_1674_, lean_object* v_declHint_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_, lean_object* v___y_1682_, lean_object* v___y_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___redArg(v_ref_1673_, v_msg_1674_, v_declHint_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_, v___y_1682_, v___y_1683_, v___y_1684_, v___y_1685_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4___boxed(lean_object* v_00_u03b1_1689_, lean_object* v_ref_1690_, lean_object* v_msg_1691_, lean_object* v_declHint_1692_, lean_object* v___y_1693_, lean_object* v___y_1694_, lean_object* v___y_1695_, lean_object* v___y_1696_, lean_object* v___y_1697_, lean_object* v___y_1698_, lean_object* v___y_1699_, lean_object* v___y_1700_, lean_object* v___y_1701_, lean_object* v___y_1702_, lean_object* v___y_1703_){
_start:
{
lean_object* v_res_1704_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4(v_00_u03b1_1689_, v_ref_1690_, v_msg_1691_, v_declHint_1692_, v___y_1693_, v___y_1694_, v___y_1695_, v___y_1696_, v___y_1697_, v___y_1698_, v___y_1699_, v___y_1700_, v___y_1701_, v___y_1702_);
v_res_1704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1704_, 0, _res.v0);
}
lean_dec(v___y_1702_);
lean_dec_ref(v___y_1701_);
lean_dec(v___y_1700_);
lean_dec_ref(v___y_1699_);
lean_dec(v___y_1698_);
lean_dec_ref(v___y_1697_);
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec(v___y_1693_);
lean_dec(v_ref_1690_);
return v_res_1704_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(lean_object* v_msg_1705_, lean_object* v_declHint_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_, lean_object* v___y_1715_, lean_object* v___y_1716_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___redArg(v_msg_1705_, v_declHint_1706_, v___y_1716_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_1720_, lean_object* v_declHint_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_, lean_object* v___y_1727_, lean_object* v___y_1728_, lean_object* v___y_1729_, lean_object* v___y_1730_, lean_object* v___y_1731_, lean_object* v___y_1732_){
_start:
{
lean_object* v_res_1733_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__5_spec__6(v_msg_1720_, v_declHint_1721_, v___y_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_, v___y_1727_, v___y_1728_, v___y_1729_, v___y_1730_, v___y_1731_);
v_res_1733_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1733_, 0, _res.v0);
}
lean_dec(v___y_1731_);
lean_dec_ref(v___y_1730_);
lean_dec(v___y_1729_);
lean_dec_ref(v___y_1728_);
lean_dec(v___y_1727_);
lean_dec_ref(v___y_1726_);
lean_dec(v___y_1725_);
lean_dec_ref(v___y_1724_);
lean_dec(v___y_1723_);
lean_dec(v___y_1722_);
return v_res_1733_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6(lean_object* v_00_u03b1_1734_, lean_object* v_ref_1735_, lean_object* v_msg_1736_, lean_object* v___y_1737_, lean_object* v___y_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___redArg(v_ref_1735_, v_msg_1736_, v___y_1737_, v___y_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6___boxed(lean_object* v_00_u03b1_1750_, lean_object* v_ref_1751_, lean_object* v_msg_1752_, lean_object* v___y_1753_, lean_object* v___y_1754_, lean_object* v___y_1755_, lean_object* v___y_1756_, lean_object* v___y_1757_, lean_object* v___y_1758_, lean_object* v___y_1759_, lean_object* v___y_1760_, lean_object* v___y_1761_, lean_object* v___y_1762_, lean_object* v___y_1763_){
_start:
{
lean_object* v_res_1764_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6(v_00_u03b1_1750_, v_ref_1751_, v_msg_1752_, v___y_1753_, v___y_1754_, v___y_1755_, v___y_1756_, v___y_1757_, v___y_1758_, v___y_1759_, v___y_1760_, v___y_1761_, v___y_1762_);
v_res_1764_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1764_, 0, _res.v0);
}
lean_dec(v___y_1762_);
lean_dec_ref(v___y_1761_);
lean_dec(v___y_1760_);
lean_dec_ref(v___y_1759_);
lean_dec(v___y_1758_);
lean_dec_ref(v___y_1757_);
lean_dec(v___y_1756_);
lean_dec_ref(v___y_1755_);
lean_dec(v___y_1754_);
lean_dec(v___y_1753_);
lean_dec(v_ref_1751_);
return v_res_1764_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8(lean_object* v_00_u03b1_1765_, lean_object* v_msg_1766_, lean_object* v___y_1767_, lean_object* v___y_1768_, lean_object* v___y_1769_, lean_object* v___y_1770_, lean_object* v___y_1771_, lean_object* v___y_1772_, lean_object* v___y_1773_, lean_object* v___y_1774_, lean_object* v___y_1775_, lean_object* v___y_1776_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___redArg(v_msg_1766_, v___y_1773_, v___y_1774_, v___y_1775_, v___y_1776_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8___boxed(lean_object* v_00_u03b1_1780_, lean_object* v_msg_1781_, lean_object* v___y_1782_, lean_object* v___y_1783_, lean_object* v___y_1784_, lean_object* v___y_1785_, lean_object* v___y_1786_, lean_object* v___y_1787_, lean_object* v___y_1788_, lean_object* v___y_1789_, lean_object* v___y_1790_, lean_object* v___y_1791_, lean_object* v___y_1792_){
_start:
{
lean_object* v_res_1793_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__0_spec__0_spec__1_spec__4_spec__6_spec__8(v_00_u03b1_1780_, v_msg_1781_, v___y_1782_, v___y_1783_, v___y_1784_, v___y_1785_, v___y_1786_, v___y_1787_, v___y_1788_, v___y_1789_, v___y_1790_, v___y_1791_);
v_res_1793_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1793_, 0, _res.v0);
}
lean_dec(v___y_1791_);
lean_dec_ref(v___y_1790_);
lean_dec(v___y_1789_);
lean_dec_ref(v___y_1788_);
lean_dec(v___y_1787_);
lean_dec_ref(v___y_1786_);
lean_dec(v___y_1785_);
lean_dec_ref(v___y_1784_);
lean_dec(v___y_1783_);
lean_dec(v___y_1782_);
return v_res_1793_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___redArg(lean_object* v_a_1794_, lean_object* v_x_1795_){
_start:
{
if (!lean_is_scalar(v_x_1795_))
{
lean_object* v_key_1797_; lean_object* v_value_1798_; lean_object* v_tail_1799_; lean_object* v_fst_1800_; lean_object* v_snd_1801_; lean_object* v_fst_1802_; lean_object* v_snd_1803_; uint8_t v___x_1804_; 
v_key_1797_ = lean_ctor_get(v_x_1795_, 0);
v_value_1798_ = lean_ctor_get(v_x_1795_, 1);
v_tail_1799_ = lean_ctor_get(v_x_1795_, 2);
v_fst_1800_ = lean_ctor_get(v_key_1797_, 0);
v_snd_1801_ = lean_ctor_get(v_key_1797_, 1);
v_fst_1802_ = lean_ctor_get(v_a_1794_, 0);
v_snd_1803_ = lean_ctor_get(v_a_1794_, 1);
v___x_1804_ = lean_expr_eqv(v_fst_1800_, v_fst_1802_);
if (v___x_1804_ == 0)
{
v_x_1795_ = v_tail_1799_;
goto _start;
}
else
{
uint8_t v___x_1806_; 
v___x_1806_ = lean_expr_eqv(v_snd_1801_, v_snd_1803_);
if (v___x_1806_ == 0)
{
v_x_1795_ = v_tail_1799_;
goto _start;
}
else
{
lean_object* v___x_1808_; 
lean_inc(v_value_1798_);
v___x_1808_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1808_, 0, v_value_1798_);
return v___x_1808_;
}
}
}
else
{
lean_object* v___x_1796_; 
v___x_1796_ = lean_box(0);
return v___x_1796_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___redArg___boxed(lean_object* v_a_1809_, lean_object* v_x_1810_){
_start:
{
lean_object* v_res_1811_; 
v_res_1811_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___redArg(v_a_1809_, v_x_1810_);
lean_dec(v_x_1810_);
lean_dec_ref(v_a_1809_);
return v_res_1811_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___redArg(lean_object* v_m_1812_, lean_object* v_a_1813_){
_start:
{
lean_object* v_buckets_1814_; lean_object* v_fst_1815_; lean_object* v_snd_1816_; lean_object* v___x_1817_; uint64_t v___x_1818_; uint64_t v___x_1819_; uint64_t v___x_1820_; uint64_t v___x_1821_; uint64_t v___x_1822_; uint64_t v_fold_1823_; uint64_t v___x_1824_; uint64_t v___x_1825_; uint64_t v___x_1826_; size_t v___x_1827_; size_t v___x_1828_; size_t v___x_1829_; size_t v___x_1830_; size_t v___x_1831_; lean_object* v___x_1832_; lean_object* v___x_1833_; 
v_buckets_1814_ = lean_ctor_get(v_m_1812_, 1);
v_fst_1815_ = lean_ctor_get(v_a_1813_, 0);
v_snd_1816_ = lean_ctor_get(v_a_1813_, 1);
v___x_1817_ = lean_array_get_size(v_buckets_1814_);
v___x_1818_ = l_Lean_Expr_hash(v_fst_1815_);
v___x_1819_ = l_Lean_Expr_hash(v_snd_1816_);
v___x_1820_ = lean_uint64_mix_hash(v___x_1818_, v___x_1819_);
v___x_1821_ = 32ULL;
v___x_1822_ = lean_uint64_shift_right(v___x_1820_, v___x_1821_);
v_fold_1823_ = lean_uint64_xor(v___x_1820_, v___x_1822_);
v___x_1824_ = 16ULL;
v___x_1825_ = lean_uint64_shift_right(v_fold_1823_, v___x_1824_);
v___x_1826_ = lean_uint64_xor(v_fold_1823_, v___x_1825_);
v___x_1827_ = lean_uint64_to_usize(v___x_1826_);
v___x_1828_ = lean_usize_of_nat(v___x_1817_);
v___x_1829_ = ((size_t)1ULL);
v___x_1830_ = lean_usize_sub(v___x_1828_, v___x_1829_);
v___x_1831_ = lean_usize_land(v___x_1827_, v___x_1830_);
v___x_1832_ = lean_array_uget_borrowed(v_buckets_1814_, v___x_1831_);
v___x_1833_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___redArg(v_a_1813_, v___x_1832_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___redArg___boxed(lean_object* v_m_1834_, lean_object* v_a_1835_){
_start:
{
lean_object* v_res_1836_; 
v_res_1836_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___redArg(v_m_1834_, v_a_1835_);
lean_dec_ref(v_a_1835_);
lean_dec_ref(v_m_1834_);
return v_res_1836_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__1(uint8_t v_a_1837_, uint8_t v___x_1838_, lean_object* v_fst_1839_, lean_object* v_snd_1840_, lean_object* v___x_1841_, lean_object* v_____r_1842_, lean_object* v___y_1843_, lean_object* v___y_1844_, lean_object* v___y_1845_, lean_object* v___y_1846_, lean_object* v___y_1847_, lean_object* v___y_1848_, lean_object* v___y_1849_, lean_object* v___y_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_){
_start:
{
lean_object* v___x_1854_; lean_object* v___x_1855_; lean_object* v___x_1856_; lean_object* v___x_1857_; lean_object* v___x_1858_; lean_object* v___x_1859_; lean_object* v___x_1860_; uint8_t v_tag_1861_; 
v___x_1854_ = lean_unsigned_to_nat(2u);
v___x_1855_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_1855_, 0, v___x_1854_);
lean_ctor_set_uint8(v___x_1855_, sizeof(void*)*1, v_a_1837_);
lean_ctor_set_uint8(v___x_1855_, sizeof(void*)*1 + 1, v___x_1838_);
v___x_1856_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1856_, 0, v___x_1855_);
v___x_1857_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1857_, 0, v_fst_1839_);
lean_ctor_set(v___x_1857_, 1, v_snd_1840_);
v___x_1858_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1858_, 0, v___x_1841_);
lean_ctor_set(v___x_1858_, 1, v___x_1857_);
v___x_1859_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1859_, 0, v___x_1856_);
lean_ctor_set(v___x_1859_, 1, v___x_1858_);
v___x_1860_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1860_, 0, v___x_1859_);
v_tag_1861_ = 0;
struct lean_results_1 _res = {v___x_1860_, v_tag_1861_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__1___boxed(lean_object** _args){
lean_object* v_a_1862_ = _args[0];
lean_object* v___x_1863_ = _args[1];
lean_object* v_fst_1864_ = _args[2];
lean_object* v_snd_1865_ = _args[3];
lean_object* v___x_1866_ = _args[4];
lean_object* v_____r_1867_ = _args[5];
lean_object* v___y_1868_ = _args[6];
lean_object* v___y_1869_ = _args[7];
lean_object* v___y_1870_ = _args[8];
lean_object* v___y_1871_ = _args[9];
lean_object* v___y_1872_ = _args[10];
lean_object* v___y_1873_ = _args[11];
lean_object* v___y_1874_ = _args[12];
lean_object* v___y_1875_ = _args[13];
lean_object* v___y_1876_ = _args[14];
lean_object* v___y_1877_ = _args[15];
lean_object* v___y_1878_ = _args[16];
_start:
{
uint8_t v_a_31271__boxed_1879_; uint8_t v___x_31272__boxed_1880_; lean_object* v_res_1881_; 
v_a_31271__boxed_1879_ = lean_unbox(v_a_1862_);
v___x_31272__boxed_1880_ = lean_unbox(v___x_1863_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__1(v_a_31271__boxed_1879_, v___x_31272__boxed_1880_, v_fst_1864_, v_snd_1865_, v___x_1866_, v_____r_1867_, v___y_1868_, v___y_1869_, v___y_1870_, v___y_1871_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_);
v_res_1881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1881_, 0, _res.v0);
}
lean_dec(v___y_1877_);
lean_dec_ref(v___y_1876_);
lean_dec(v___y_1875_);
lean_dec_ref(v___y_1874_);
lean_dec(v___y_1873_);
lean_dec_ref(v___y_1872_);
lean_dec(v___y_1871_);
lean_dec_ref(v___y_1870_);
lean_dec(v___y_1869_);
lean_dec(v___y_1868_);
return v_res_1881_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__0(lean_object* v_fst_1882_, lean_object* v_snd_1883_, lean_object* v___x_1884_, lean_object* v___x_1885_, lean_object* v_____r_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_, lean_object* v___y_1892_, lean_object* v___y_1893_, lean_object* v___y_1894_, lean_object* v___y_1895_, lean_object* v___y_1896_){
_start:
{
lean_object* v___x_1898_; lean_object* v___x_1899_; lean_object* v___x_1900_; lean_object* v___x_1901_; lean_object* v___x_1902_; lean_object* v___x_1903_; uint8_t v_tag_1904_; 
v___x_1898_ = l_Lean_Expr_appFn_x21(v_fst_1882_);
v___x_1899_ = l_Lean_Expr_appFn_x21(v_snd_1883_);
v___x_1900_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1900_, 0, v___x_1898_);
lean_ctor_set(v___x_1900_, 1, v___x_1899_);
v___x_1901_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1901_, 0, v___x_1884_);
lean_ctor_set(v___x_1901_, 1, v___x_1900_);
v___x_1902_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1902_, 0, v___x_1885_);
lean_ctor_set(v___x_1902_, 1, v___x_1901_);
v___x_1903_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1903_, 0, v___x_1902_);
v_tag_1904_ = 0;
struct lean_results_1 _res = {v___x_1903_, v_tag_1904_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__0___boxed(lean_object* v_fst_1905_, lean_object* v_snd_1906_, lean_object* v___x_1907_, lean_object* v___x_1908_, lean_object* v_____r_1909_, lean_object* v___y_1910_, lean_object* v___y_1911_, lean_object* v___y_1912_, lean_object* v___y_1913_, lean_object* v___y_1914_, lean_object* v___y_1915_, lean_object* v___y_1916_, lean_object* v___y_1917_, lean_object* v___y_1918_, lean_object* v___y_1919_, lean_object* v___y_1920_){
_start:
{
lean_object* v_res_1921_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__0(v_fst_1905_, v_snd_1906_, v___x_1907_, v___x_1908_, v_____r_1909_, v___y_1910_, v___y_1911_, v___y_1912_, v___y_1913_, v___y_1914_, v___y_1915_, v___y_1916_, v___y_1917_, v___y_1918_, v___y_1919_);
v_res_1921_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1921_, 0, _res.v0);
}
lean_dec(v___y_1919_);
lean_dec_ref(v___y_1918_);
lean_dec(v___y_1917_);
lean_dec_ref(v___y_1916_);
lean_dec(v___y_1915_);
lean_dec_ref(v___y_1914_);
lean_dec(v___y_1913_);
lean_dec_ref(v___y_1912_);
lean_dec(v___y_1911_);
lean_dec(v___y_1910_);
lean_dec(v_snd_1906_);
lean_dec(v_fst_1905_);
return v_res_1921_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1922_; lean_object* v___f_1923_; 
v___x_1922_ = lean_alloc_closure((void*)(l_instDecidableEqNat___boxed), 2, 0);
v___f_1923_ = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(v___f_1923_, 0, v___x_1922_);
return v___f_1923_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2(void){
_start:
{
lean_object* v___x_1927_; lean_object* v___x_1928_; lean_object* v___x_1929_; 
v___x_1927_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__1));
v___x_1928_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__9));
v___x_1929_ = l_Lean_Name_append(v___x_1928_, v___x_1927_);
return v___x_1929_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__4(void){
_start:
{
lean_object* v___x_1931_; lean_object* v___x_1932_; 
v___x_1931_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__3));
v___x_1932_ = l_Lean_stringToMessageData(v___x_1931_);
return v___x_1932_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__6(void){
_start:
{
lean_object* v___x_1934_; lean_object* v___x_1935_; 
v___x_1934_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__5));
v___x_1935_ = l_Lean_stringToMessageData(v___x_1934_);
return v___x_1935_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__8(void){
_start:
{
lean_object* v___x_1937_; lean_object* v___x_1938_; 
v___x_1937_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__7));
v___x_1938_ = l_Lean_stringToMessageData(v___x_1937_);
return v___x_1938_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__10(void){
_start:
{
lean_object* v___x_1940_; lean_object* v___x_1941_; 
v___x_1940_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__9));
v___x_1941_ = l_Lean_stringToMessageData(v___x_1940_);
return v___x_1941_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__12(void){
_start:
{
lean_object* v___x_1943_; lean_object* v___x_1944_; 
v___x_1943_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__11));
v___x_1944_ = l_Lean_stringToMessageData(v___x_1943_);
return v___x_1944_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__14(void){
_start:
{
lean_object* v___x_1946_; lean_object* v___x_1947_; 
v___x_1946_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__13));
v___x_1947_ = l_Lean_stringToMessageData(v___x_1946_);
return v___x_1947_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg(uint8_t v_a_1948_, lean_object* v___y_1949_, lean_object* v_eq_1950_, lean_object* v_a_1951_, lean_object* v_b_1952_, lean_object* v_a_1953_, lean_object* v___y_1954_, lean_object* v___y_1955_, lean_object* v___y_1956_, lean_object* v___y_1957_, lean_object* v___y_1958_, lean_object* v___y_1959_, lean_object* v___y_1960_, lean_object* v___y_1961_, lean_object* v___y_1962_, lean_object* v___y_1963_){
_start:
{
lean_object* v___y_1966_; lean_object* v_snd_1975_; lean_object* v___x_1977_; uint8_t v_isShared_1978_; uint8_t v_isSharedCheck_2070_; 
v_snd_1975_ = lean_ctor_get(v_a_1953_, 1);
v_isSharedCheck_2070_ = !lean_is_exclusive(v_a_1953_);
if (v_isSharedCheck_2070_ == 0)
{
lean_object* v_unused_2071_; 
v_unused_2071_ = lean_ctor_get(v_a_1953_, 0);
lean_dec(v_unused_2071_);
v___x_1977_ = v_a_1953_;
v_isShared_1978_ = v_isSharedCheck_2070_;
goto v_resetjp_1976_;
}
else
{
lean_inc(v_snd_1975_);
lean_dec(v_a_1953_);
v___x_1977_ = lean_box(0);
v_isShared_1978_ = v_isSharedCheck_2070_;
goto v_resetjp_1976_;
}
v___jp_1965_:
{
if (lean_ptr_tag(v___y_1966_) == 0)
{
lean_object* v_a_1967_; 
v_a_1967_ = lean_ctor_get(v___y_1966_, 0);
lean_inc(v_a_1967_);
lean_dec_ref_known(v___y_1966_, 1);
if (lean_obj_tag(v_a_1967_) == 0)
{
lean_object* v_a_1968_; uint8_t v_tag_1969_; 
lean_dec_ref(v_b_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_eq_1950_);
lean_dec(v___y_1949_);
v_a_1968_ = lean_ctor_get(v_a_1967_, 0);
lean_inc(v_a_1968_);
lean_dec_ref_known(v_a_1967_, 1);
v_tag_1969_ = 0;
struct lean_results_1 _res = {v_a_1968_, v_tag_1969_};
return _res;
}
else
{
lean_object* v_a_1970_; 
v_a_1970_ = lean_ctor_get(v_a_1967_, 0);
lean_inc(v_a_1970_);
lean_dec_ref_known(v_a_1967_, 1);
v_a_1953_ = v_a_1970_;
goto _start;
}
}
else
{
lean_object* v_a_1973_; uint8_t v_tag_1974_; 
lean_dec_ref(v_b_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_eq_1950_);
lean_dec(v___y_1949_);
v_a_1973_ = lean_ctor_get(v___y_1966_, 0);
lean_inc(v_a_1973_);
lean_dec_ref_known(v___y_1966_, 1);
v_tag_1974_ = 1;
struct lean_results_1 _res = {v_a_1973_, v_tag_1974_};
return _res;
}
}
v_resetjp_1976_:
{
lean_object* v_snd_1979_; lean_object* v_fst_1980_; lean_object* v___x_1982_; uint8_t v_isShared_1983_; uint8_t v_isSharedCheck_2069_; 
v_snd_1979_ = lean_ctor_get(v_snd_1975_, 1);
v_fst_1980_ = lean_ctor_get(v_snd_1975_, 0);
v_isSharedCheck_2069_ = !lean_is_exclusive(v_snd_1975_);
if (v_isSharedCheck_2069_ == 0)
{
v___x_1982_ = v_snd_1975_;
v_isShared_1983_ = v_isSharedCheck_2069_;
goto v_resetjp_1981_;
}
else
{
lean_inc(v_snd_1979_);
lean_inc(v_fst_1980_);
lean_dec(v_snd_1975_);
v___x_1982_ = lean_box(0);
v_isShared_1983_ = v_isSharedCheck_2069_;
goto v_resetjp_1981_;
}
v_resetjp_1981_:
{
lean_object* v_fst_1984_; lean_object* v_snd_1985_; lean_object* v___x_1987_; uint8_t v_isShared_1988_; uint8_t v_isSharedCheck_2068_; 
v_fst_1984_ = lean_ctor_get(v_snd_1979_, 0);
v_snd_1985_ = lean_ctor_get(v_snd_1979_, 1);
v_isSharedCheck_2068_ = !lean_is_exclusive(v_snd_1979_);
if (v_isSharedCheck_2068_ == 0)
{
v___x_1987_ = v_snd_1979_;
v_isShared_1988_ = v_isSharedCheck_2068_;
goto v_resetjp_1986_;
}
else
{
lean_inc(v_snd_1985_);
lean_inc(v_fst_1984_);
lean_dec(v_snd_1979_);
v___x_1987_ = lean_box(0);
v_isShared_1988_ = v_isSharedCheck_2068_;
goto v_resetjp_1986_;
}
v_resetjp_1986_:
{
uint8_t v___y_1990_; uint8_t v___x_2004_; 
v___x_2004_ = l_Lean_Expr_isApp(v_fst_1984_);
if (v___x_2004_ == 0)
{
lean_dec_ref(v_b_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_eq_1950_);
lean_dec(v___y_1949_);
v___y_1990_ = v_a_1948_;
goto v___jp_1989_;
}
else
{
uint8_t v___x_2005_; 
v___x_2005_ = l_Lean_Expr_isApp(v_snd_1985_);
if (v___x_2005_ == 0)
{
lean_dec_ref(v_b_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_eq_1950_);
lean_dec(v___y_1949_);
v___y_1990_ = v___x_2005_;
goto v___jp_1989_;
}
else
{
lean_object* v___x_2006_; lean_object* v___x_2007_; lean_object* v___x_2008_; lean_object* v___f_2009_; uint8_t v___x_2010_; 
lean_del_object(v___x_1987_);
lean_del_object(v___x_1982_);
lean_del_object(v___x_1977_);
v___x_2006_ = lean_box(0);
v___x_2007_ = lean_unsigned_to_nat(1u);
v___x_2008_ = lean_nat_sub(v_fst_1980_, v___x_2007_);
lean_dec(v_fst_1980_);
v___f_2009_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__0, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__0_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__0);
lean_inc(v___y_1949_);
lean_inc(v___x_2008_);
v___x_2010_ = l_List_elem___redArg(v___f_2009_, v___x_2008_, v___y_1949_);
if (v___x_2010_ == 0)
{
lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___y_2013_; uint8_t v___y_2014_; 
v___x_2011_ = l_Lean_Expr_appArg_x21(v_fst_1984_);
v___x_2012_ = l_Lean_Expr_appArg_x21(v_snd_1985_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v___x_2011_, v___x_2012_, v___y_1954_);
v___y_2013_ = _res.v0;
v___y_2014_ = _res.v1;
}
if (v___y_2014_ == 0)
{
uint8_t v___x_2015_; 
v___x_2015_ = lean_unbox(v___y_2013_);
if (v___x_2015_ == 0)
{
lean_object* v_toCold_2016_; lean_object* v_options_2017_; lean_object* v_inheritedTraceOptions_2018_; uint8_t v_hasTrace_2019_; 
v_toCold_2016_ = lean_ctor_get(v___y_1962_, 0);
v_options_2017_ = lean_ctor_get(v_toCold_2016_, 2);
v_inheritedTraceOptions_2018_ = lean_ctor_get(v_toCold_2016_, 11);
v_hasTrace_2019_ = lean_ctor_get_uint8(v_options_2017_, sizeof(void*)*1);
if (v_hasTrace_2019_ == 0)
{
lean_dec_ref(v___x_2012_);
lean_dec_ref(v___x_2011_);
goto v___jp_2020_;
}
else
{
lean_object* v___x_2024_; lean_object* v___x_2025_; uint8_t v___x_2026_; 
v___x_2024_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__1));
v___x_2025_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2);
v___x_2026_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2018_, v_options_2017_, v___x_2025_);
if (v___x_2026_ == 0)
{
lean_dec_ref(v___x_2012_);
lean_dec_ref(v___x_2011_);
goto v___jp_2020_;
}
else
{
lean_object* v___y_2027_; uint8_t v___y_2028_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v___y_2027_ = _res.v0;
v___y_2028_ = _res.v1;
}
if (v___y_2028_ == 0)
{
lean_object* v___y_2029_; uint8_t v___y_2030_; 
lean_dec(v___y_2027_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v_eq_1950_, v___y_1954_);
v___y_2029_ = _res.v0;
v___y_2030_ = _res.v1;
}
if (v___y_2030_ == 0)
{
lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___x_2038_; lean_object* v___x_2039_; lean_object* v___x_2040_; lean_object* v___x_2041_; lean_object* v___x_2042_; lean_object* v___x_2043_; lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v___x_2046_; lean_object* v___x_2047_; lean_object* v___x_2048_; lean_object* v___x_2049_; lean_object* v___x_2050_; lean_object* v___x_2051_; lean_object* v___x_2052_; lean_object* v___x_2053_; lean_object* v___x_2054_; lean_object* v___x_2055_; lean_object* v___y_2056_; uint8_t v___y_2057_; 
v___x_2031_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__4, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__4_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__4);
lean_inc_ref(v_a_1951_);
v___x_2032_ = l_Lean_MessageData_ofExpr(v_a_1951_);
v___x_2033_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2033_, 0, v___x_2031_);
lean_ctor_set(v___x_2033_, 1, v___x_2032_);
v___x_2034_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__6, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__6_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__6);
v___x_2035_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2035_, 0, v___x_2033_);
lean_ctor_set(v___x_2035_, 1, v___x_2034_);
lean_inc_ref(v_b_1952_);
v___x_2036_ = l_Lean_MessageData_ofExpr(v_b_1952_);
v___x_2037_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2037_, 0, v___x_2035_);
lean_ctor_set(v___x_2037_, 1, v___x_2036_);
v___x_2038_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__8, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__8_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__8);
v___x_2039_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2039_, 0, v___x_2037_);
lean_ctor_set(v___x_2039_, 1, v___x_2038_);
lean_inc_ref(v_eq_1950_);
v___x_2040_ = l_Lean_MessageData_ofExpr(v_eq_1950_);
v___x_2041_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2041_, 0, v___x_2039_);
lean_ctor_set(v___x_2041_, 1, v___x_2040_);
v___x_2042_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__10, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__10_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__10);
v___x_2043_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2043_, 0, v___x_2041_);
lean_ctor_set(v___x_2043_, 1, v___x_2042_);
v___x_2044_ = l_Lean_MessageData_ofExpr(v___x_2011_);
v___x_2045_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2045_, 0, v___x_2043_);
lean_ctor_set(v___x_2045_, 1, v___x_2044_);
v___x_2046_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__12, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__12_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__12);
v___x_2047_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2047_, 0, v___x_2045_);
lean_ctor_set(v___x_2047_, 1, v___x_2046_);
v___x_2048_ = l_Lean_MessageData_ofExpr(v___x_2012_);
v___x_2049_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2049_, 0, v___x_2047_);
lean_ctor_set(v___x_2049_, 1, v___x_2048_);
v___x_2050_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__14, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__14_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__14);
v___x_2051_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2051_, 0, v___x_2049_);
lean_ctor_set(v___x_2051_, 1, v___x_2050_);
v___x_2052_ = l_Nat_reprFast(v___y_2029_);
lean_dec(v___y_2029_);
v___x_2053_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_2053_, 0, v___x_2052_);
v___x_2054_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2054_, 0, v___x_2053_);
v___x_2055_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2055_, 0, v___x_2051_);
lean_ctor_set(v___x_2055_, 1, v___x_2054_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg(v___x_2024_, v___x_2055_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v___y_2056_ = _res.v0;
v___y_2057_ = _res.v1;
}
if (v___y_2057_ == 0)
{
uint8_t v___x_2058_; lean_object* v___x_2059_; 
v___x_2058_ = lean_unbox(v___y_2013_);
lean_dec(v___y_2013_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__1(v___x_2058_, v___x_2005_, v_fst_1984_, v_snd_1985_, v___x_2008_, v___y_2056_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v___x_2059_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2059_, 0, _res.v0);
}
v___y_1966_ = v___x_2059_;
goto v___jp_1965_;
}
else
{
uint8_t v_tag_2060_; 
lean_dec(v___y_2013_);
lean_dec(v___x_2008_);
lean_dec(v_snd_1985_);
lean_dec(v_fst_1984_);
lean_dec_ref(v_b_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_eq_1950_);
lean_dec(v___y_1949_);
v_tag_2060_ = 1;
struct lean_results_1 _res = {v___y_2056_, v_tag_2060_};
return _res;
}
}
else
{
uint8_t v_tag_2061_; 
lean_dec(v___y_2013_);
lean_dec_ref(v___x_2012_);
lean_dec_ref(v___x_2011_);
lean_dec(v___x_2008_);
lean_dec(v_snd_1985_);
lean_dec(v_fst_1984_);
lean_dec_ref(v_b_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_eq_1950_);
lean_dec(v___y_1949_);
v_tag_2061_ = 1;
struct lean_results_1 _res = {v___y_2029_, v_tag_2061_};
return _res;
}
}
else
{
uint8_t v_tag_2062_; 
lean_dec(v___y_2013_);
lean_dec_ref(v___x_2012_);
lean_dec_ref(v___x_2011_);
lean_dec(v___x_2008_);
lean_dec(v_snd_1985_);
lean_dec(v_fst_1984_);
lean_dec_ref(v_b_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_eq_1950_);
lean_dec(v___y_1949_);
v_tag_2062_ = 1;
struct lean_results_1 _res = {v___y_2027_, v_tag_2062_};
return _res;
}
}
}
v___jp_2020_:
{
lean_object* v___x_2021_; uint8_t v___x_2022_; lean_object* v___x_2023_; 
v___x_2021_ = lean_box(0);
v___x_2022_ = lean_unbox(v___y_2013_);
lean_dec(v___y_2013_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__1(v___x_2022_, v___x_2005_, v_fst_1984_, v_snd_1985_, v___x_2008_, v___x_2021_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v___x_2023_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2023_, 0, _res.v0);
}
v___y_1966_ = v___x_2023_;
goto v___jp_1965_;
}
}
else
{
lean_object* v___x_2063_; lean_object* v___x_2064_; 
lean_dec(v___y_2013_);
lean_dec_ref(v___x_2012_);
lean_dec_ref(v___x_2011_);
v___x_2063_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__0(v_fst_1984_, v_snd_1985_, v___x_2008_, v___x_2006_, v___x_2063_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v___x_2064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2064_, 0, _res.v0);
}
lean_dec(v_snd_1985_);
lean_dec(v_fst_1984_);
v___y_1966_ = v___x_2064_;
goto v___jp_1965_;
}
}
else
{
uint8_t v_tag_2065_; 
lean_dec_ref(v___x_2012_);
lean_dec_ref(v___x_2011_);
lean_dec(v___x_2008_);
lean_dec(v_snd_1985_);
lean_dec(v_fst_1984_);
lean_dec_ref(v_b_1952_);
lean_dec_ref(v_a_1951_);
lean_dec_ref(v_eq_1950_);
lean_dec(v___y_1949_);
v_tag_2065_ = 1;
struct lean_results_1 _res = {v___y_2013_, v_tag_2065_};
return _res;
}
}
else
{
lean_object* v___x_2066_; lean_object* v___x_2067_; 
v___x_2066_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___lam__0(v_fst_1984_, v_snd_1985_, v___x_2008_, v___x_2006_, v___x_2066_, v___y_1954_, v___y_1955_, v___y_1956_, v___y_1957_, v___y_1958_, v___y_1959_, v___y_1960_, v___y_1961_, v___y_1962_, v___y_1963_);
v___x_2067_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2067_, 0, _res.v0);
}
lean_dec(v_snd_1985_);
lean_dec(v_fst_1984_);
v___y_1966_ = v___x_2067_;
goto v___jp_1965_;
}
}
}
v___jp_1989_:
{
lean_object* v___x_1991_; lean_object* v___x_1992_; lean_object* v___x_1993_; lean_object* v___x_1995_; 
v___x_1991_ = lean_unsigned_to_nat(2u);
v___x_1992_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_1992_, 0, v___x_1991_);
lean_ctor_set_uint8(v___x_1992_, sizeof(void*)*1, v___y_1990_);
lean_ctor_set_uint8(v___x_1992_, sizeof(void*)*1 + 1, v___y_1990_);
v___x_1993_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1993_, 0, v___x_1992_);
if (v_isShared_1988_ == 0)
{
v___x_1995_ = v___x_1987_;
goto v_reusejp_1994_;
}
else
{
lean_object* v_reuseFailAlloc_2003_; 
v_reuseFailAlloc_2003_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2003_, 0, v_fst_1984_);
lean_ctor_set(v_reuseFailAlloc_2003_, 1, v_snd_1985_);
v___x_1995_ = v_reuseFailAlloc_2003_;
goto v_reusejp_1994_;
}
v_reusejp_1994_:
{
lean_object* v___x_1997_; 
if (v_isShared_1983_ == 0)
{
lean_ctor_set(v___x_1982_, 1, v___x_1995_);
v___x_1997_ = v___x_1982_;
goto v_reusejp_1996_;
}
else
{
lean_object* v_reuseFailAlloc_2002_; 
v_reuseFailAlloc_2002_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2002_, 0, v_fst_1980_);
lean_ctor_set(v_reuseFailAlloc_2002_, 1, v___x_1995_);
v___x_1997_ = v_reuseFailAlloc_2002_;
goto v_reusejp_1996_;
}
v_reusejp_1996_:
{
lean_object* v___x_1999_; 
if (v_isShared_1978_ == 0)
{
lean_ctor_set(v___x_1977_, 1, v___x_1997_);
lean_ctor_set(v___x_1977_, 0, v___x_1993_);
v___x_1999_ = v___x_1977_;
goto v_reusejp_1998_;
}
else
{
lean_object* v_reuseFailAlloc_2001_; 
v_reuseFailAlloc_2001_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2001_, 0, v___x_1993_);
lean_ctor_set(v_reuseFailAlloc_2001_, 1, v___x_1997_);
v___x_1999_ = v_reuseFailAlloc_2001_;
goto v_reusejp_1998_;
}
v_reusejp_1998_:
{
uint8_t v_tag_2000_; 
v_tag_2000_ = 0;
struct lean_results_1 _res = {v___x_1999_, v_tag_2000_};
return _res;
}
}
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_a_2072_ = _args[0];
lean_object* v___y_2073_ = _args[1];
lean_object* v_eq_2074_ = _args[2];
lean_object* v_a_2075_ = _args[3];
lean_object* v_b_2076_ = _args[4];
lean_object* v_a_2077_ = _args[5];
lean_object* v___y_2078_ = _args[6];
lean_object* v___y_2079_ = _args[7];
lean_object* v___y_2080_ = _args[8];
lean_object* v___y_2081_ = _args[9];
lean_object* v___y_2082_ = _args[10];
lean_object* v___y_2083_ = _args[11];
lean_object* v___y_2084_ = _args[12];
lean_object* v___y_2085_ = _args[13];
lean_object* v___y_2086_ = _args[14];
lean_object* v___y_2087_ = _args[15];
lean_object* v___y_2088_ = _args[16];
_start:
{
uint8_t v_a_31463__boxed_2089_; lean_object* v_res_2090_; 
v_a_31463__boxed_2089_ = lean_unbox(v_a_2072_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg(v_a_31463__boxed_2089_, v___y_2073_, v_eq_2074_, v_a_2075_, v_b_2076_, v_a_2077_, v___y_2078_, v___y_2079_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_);
v_res_2090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2090_, 0, _res.v0);
}
lean_dec(v___y_2087_);
lean_dec_ref(v___y_2086_);
lean_dec(v___y_2085_);
lean_dec_ref(v___y_2084_);
lean_dec(v___y_2083_);
lean_dec_ref(v___y_2082_);
lean_dec(v___y_2081_);
lean_dec_ref(v___y_2080_);
lean_dec(v___y_2079_);
lean_dec(v___y_2078_);
return v_res_2090_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkSplitInfoArgStatus(lean_object* v_a_2091_, lean_object* v_b_2092_, lean_object* v_eq_2093_, lean_object* v_a_2094_, lean_object* v_a_2095_, lean_object* v_a_2096_, lean_object* v_a_2097_, lean_object* v_a_2098_, lean_object* v_a_2099_, lean_object* v_a_2100_, lean_object* v_a_2101_, lean_object* v_a_2102_, lean_object* v_a_2103_){
_start:
{
lean_object* v___y_2108_; uint8_t v___y_2109_; 
lean_inc_ref(v_eq_2093_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_eq_2093_, v_a_2094_, v_a_2098_, v_a_2100_, v_a_2101_, v_a_2102_, v_a_2103_);
v___y_2108_ = _res.v0;
v___y_2109_ = _res.v1;
}
if (v___y_2109_ == 0)
{
uint8_t v___x_2110_; 
v___x_2110_ = lean_unbox(v___y_2108_);
lean_dec(v___y_2108_);
if (v___x_2110_ == 0)
{
lean_object* v___y_2111_; uint8_t v___y_2112_; 
lean_inc_ref(v_eq_2093_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_eq_2093_, v_a_2094_, v_a_2098_, v_a_2100_, v_a_2101_, v_a_2102_, v_a_2103_);
v___y_2111_ = _res.v0;
v___y_2112_ = _res.v1;
}
if (v___y_2112_ == 0)
{
uint8_t v___x_2113_; 
v___x_2113_ = lean_unbox(v___y_2111_);
if (v___x_2113_ == 0)
{
lean_object* v___x_2114_; lean_object* v___y_2116_; lean_object* v_toGoalState_2134_; lean_object* v___x_2136_; uint8_t v_isShared_2137_; uint8_t v_isSharedCheck_2146_; 
v___x_2114_ = lean_st_ref_get(v_a_2094_);
v_toGoalState_2134_ = lean_ctor_get(v___x_2114_, 0);
v_isSharedCheck_2146_ = !lean_is_exclusive(v___x_2114_);
if (v_isSharedCheck_2146_ == 0)
{
lean_object* v_unused_2147_; 
v_unused_2147_ = lean_ctor_get(v___x_2114_, 1);
lean_dec(v_unused_2147_);
v___x_2136_ = v___x_2114_;
v_isShared_2137_ = v_isSharedCheck_2146_;
goto v_resetjp_2135_;
}
else
{
lean_inc(v_toGoalState_2134_);
lean_dec(v___x_2114_);
v___x_2136_ = lean_box(0);
v_isShared_2137_ = v_isSharedCheck_2146_;
goto v_resetjp_2135_;
}
v___jp_2115_:
{
lean_object* v___x_2117_; lean_object* v___x_2118_; lean_object* v___x_2119_; lean_object* v___x_2120_; lean_object* v___x_2121_; uint8_t v___x_2122_; lean_object* v___y_2123_; uint8_t v___y_2124_; 
v___x_2117_ = l_Lean_Expr_getAppNumArgs(v_a_2091_);
v___x_2118_ = lean_box(0);
lean_inc_ref(v_b_2092_);
lean_inc_ref(v_a_2091_);
v___x_2119_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2119_, 0, v_a_2091_);
lean_ctor_set(v___x_2119_, 1, v_b_2092_);
v___x_2120_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2120_, 0, v___x_2117_);
lean_ctor_set(v___x_2120_, 1, v___x_2119_);
v___x_2121_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2121_, 0, v___x_2118_);
lean_ctor_set(v___x_2121_, 1, v___x_2120_);
v___x_2122_ = lean_unbox(v___y_2111_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg(v___x_2122_, v___y_2116_, v_eq_2093_, v_a_2091_, v_b_2092_, v___x_2121_, v_a_2094_, v_a_2095_, v_a_2096_, v_a_2097_, v_a_2098_, v_a_2099_, v_a_2100_, v_a_2101_, v_a_2102_, v_a_2103_);
v___y_2123_ = _res.v0;
v___y_2124_ = _res.v1;
}
if (v___y_2124_ == 0)
{
lean_object* v_fst_2125_; 
v_fst_2125_ = lean_ctor_get(v___y_2123_, 0);
lean_inc(v_fst_2125_);
lean_dec(v___y_2123_);
if (!lean_is_scalar(v_fst_2125_))
{
lean_object* v_val_2131_; uint8_t v_tag_2132_; 
lean_dec(v___y_2111_);
v_val_2131_ = lean_ctor_get(v_fst_2125_, 0);
lean_inc(v_val_2131_);
lean_dec_ref_known(v_fst_2125_, 1);
v_tag_2132_ = 0;
struct lean_results_1 _res = {v_val_2131_, v_tag_2132_};
return _res;
}
else
{
lean_object* v___x_2126_; lean_object* v___x_2127_; uint8_t v___x_2128_; uint8_t v___x_2129_; uint8_t v_tag_2130_; 
v___x_2126_ = lean_unsigned_to_nat(2u);
v___x_2127_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_2127_, 0, v___x_2126_);
v___x_2128_ = lean_unbox(v___y_2111_);
lean_ctor_set_uint8(v___x_2127_, sizeof(void*)*1, v___x_2128_);
v___x_2129_ = lean_unbox(v___y_2111_);
lean_dec(v___y_2111_);
lean_ctor_set_uint8(v___x_2127_, sizeof(void*)*1 + 1, v___x_2129_);
v_tag_2130_ = 0;
struct lean_results_1 _res = {v___x_2127_, v_tag_2130_};
return _res;
}
}
else
{
uint8_t v_tag_2133_; 
lean_dec(v___y_2111_);
v_tag_2133_ = 1;
struct lean_results_1 _res = {v___y_2123_, v_tag_2133_};
return _res;
}
}
v_resetjp_2135_:
{
lean_object* v_split_2138_; lean_object* v_argPosMap_2139_; lean_object* v___x_2141_; 
v_split_2138_ = lean_ctor_get(v_toGoalState_2134_, 16);
lean_inc_ref(v_split_2138_);
lean_dec_ref(v_toGoalState_2134_);
v_argPosMap_2139_ = lean_ctor_get(v_split_2138_, 5);
lean_inc_ref(v_argPosMap_2139_);
lean_dec_ref(v_split_2138_);
lean_inc_ref(v_b_2092_);
lean_inc_ref(v_a_2091_);
if (v_isShared_2137_ == 0)
{
lean_ctor_set(v___x_2136_, 1, v_b_2092_);
lean_ctor_set(v___x_2136_, 0, v_a_2091_);
v___x_2141_ = v___x_2136_;
goto v_reusejp_2140_;
}
else
{
lean_object* v_reuseFailAlloc_2145_; 
v_reuseFailAlloc_2145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2145_, 0, v_a_2091_);
lean_ctor_set(v_reuseFailAlloc_2145_, 1, v_b_2092_);
v___x_2141_ = v_reuseFailAlloc_2145_;
goto v_reusejp_2140_;
}
v_reusejp_2140_:
{
lean_object* v___x_2142_; 
v___x_2142_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___redArg(v_argPosMap_2139_, v___x_2141_);
lean_dec_ref(v___x_2141_);
lean_dec_ref(v_argPosMap_2139_);
if (!lean_is_scalar(v___x_2142_))
{
lean_object* v_val_2144_; 
v_val_2144_ = lean_ctor_get(v___x_2142_, 0);
lean_inc(v_val_2144_);
lean_dec_ref_known(v___x_2142_, 1);
v___y_2116_ = v_val_2144_;
goto v___jp_2115_;
}
else
{
lean_object* v___x_2143_; 
v___x_2143_ = lean_box(0);
v___y_2116_ = v___x_2143_;
goto v___jp_2115_;
}
}
}
}
else
{
lean_dec(v___y_2111_);
lean_dec_ref(v_eq_2093_);
lean_dec_ref(v_b_2092_);
lean_dec_ref(v_a_2091_);
goto v___jp_2105_;
}
}
else
{
uint8_t v_tag_2148_; 
lean_dec_ref(v_eq_2093_);
lean_dec_ref(v_b_2092_);
lean_dec_ref(v_a_2091_);
v_tag_2148_ = 1;
struct lean_results_1 _res = {v___y_2111_, v_tag_2148_};
return _res;
}
}
else
{
lean_dec_ref(v_eq_2093_);
lean_dec_ref(v_b_2092_);
lean_dec_ref(v_a_2091_);
goto v___jp_2105_;
}
}
else
{
uint8_t v_tag_2149_; 
lean_dec_ref(v_eq_2093_);
lean_dec_ref(v_b_2092_);
lean_dec_ref(v_a_2091_);
v_tag_2149_ = 1;
struct lean_results_1 _res = {v___y_2108_, v_tag_2149_};
return _res;
}
v___jp_2105_:
{
lean_object* v___x_2106_; uint8_t v_tag_2107_; 
v___x_2106_ = lean_box(0);
v_tag_2107_ = 0;
struct lean_results_1 _res = {v___x_2106_, v_tag_2107_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkSplitInfoArgStatus___boxed(lean_object* v_a_2150_, lean_object* v_b_2151_, lean_object* v_eq_2152_, lean_object* v_a_2153_, lean_object* v_a_2154_, lean_object* v_a_2155_, lean_object* v_a_2156_, lean_object* v_a_2157_, lean_object* v_a_2158_, lean_object* v_a_2159_, lean_object* v_a_2160_, lean_object* v_a_2161_, lean_object* v_a_2162_, lean_object* v_a_2163_){
_start:
{
lean_object* v_res_2164_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkSplitInfoArgStatus(v_a_2150_, v_b_2151_, v_eq_2152_, v_a_2153_, v_a_2154_, v_a_2155_, v_a_2156_, v_a_2157_, v_a_2158_, v_a_2159_, v_a_2160_, v_a_2161_, v_a_2162_);
v_res_2164_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2164_, 0, _res.v0);
}
lean_dec(v_a_2162_);
lean_dec_ref(v_a_2161_);
lean_dec(v_a_2160_);
lean_dec_ref(v_a_2159_);
lean_dec(v_a_2158_);
lean_dec_ref(v_a_2157_);
lean_dec(v_a_2156_);
lean_dec_ref(v_a_2155_);
lean_dec(v_a_2154_);
lean_dec(v_a_2153_);
return v_res_2164_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0(uint8_t v_a_2165_, lean_object* v___y_2166_, lean_object* v_eq_2167_, lean_object* v_a_2168_, lean_object* v_b_2169_, lean_object* v_inst_2170_, lean_object* v_a_2171_, lean_object* v___y_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg(v_a_2165_, v___y_2166_, v_eq_2167_, v_a_2168_, v_b_2169_, v_a_2171_, v___y_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___boxed(lean_object** _args){
lean_object* v_a_2185_ = _args[0];
lean_object* v___y_2186_ = _args[1];
lean_object* v_eq_2187_ = _args[2];
lean_object* v_a_2188_ = _args[3];
lean_object* v_b_2189_ = _args[4];
lean_object* v_inst_2190_ = _args[5];
lean_object* v_a_2191_ = _args[6];
lean_object* v___y_2192_ = _args[7];
lean_object* v___y_2193_ = _args[8];
lean_object* v___y_2194_ = _args[9];
lean_object* v___y_2195_ = _args[10];
lean_object* v___y_2196_ = _args[11];
lean_object* v___y_2197_ = _args[12];
lean_object* v___y_2198_ = _args[13];
lean_object* v___y_2199_ = _args[14];
lean_object* v___y_2200_ = _args[15];
lean_object* v___y_2201_ = _args[16];
lean_object* v___y_2202_ = _args[17];
_start:
{
uint8_t v_a_31823__boxed_2203_; lean_object* v_res_2204_; 
v_a_31823__boxed_2203_ = lean_unbox(v_a_2185_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0(v_a_31823__boxed_2203_, v___y_2186_, v_eq_2187_, v_a_2188_, v_b_2189_, v_inst_2190_, v_a_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_, v___y_2199_, v___y_2200_, v___y_2201_);
v_res_2204_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2204_, 0, _res.v0);
}
lean_dec(v___y_2201_);
lean_dec_ref(v___y_2200_);
lean_dec(v___y_2199_);
lean_dec_ref(v___y_2198_);
lean_dec(v___y_2197_);
lean_dec_ref(v___y_2196_);
lean_dec(v___y_2195_);
lean_dec_ref(v___y_2194_);
lean_dec(v___y_2193_);
lean_dec(v___y_2192_);
return v_res_2204_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1(lean_object* v_00_u03b2_2205_, lean_object* v_m_2206_, lean_object* v_a_2207_){
_start:
{
lean_object* v___x_2208_; 
v___x_2208_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___redArg(v_m_2206_, v_a_2207_);
return v___x_2208_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1___boxed(lean_object* v_00_u03b2_2209_, lean_object* v_m_2210_, lean_object* v_a_2211_){
_start:
{
lean_object* v_res_2212_; 
v_res_2212_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1(v_00_u03b2_2209_, v_m_2210_, v_a_2211_);
lean_dec_ref(v_a_2211_);
lean_dec_ref(v_m_2210_);
return v_res_2212_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1(lean_object* v_00_u03b2_2213_, lean_object* v_a_2214_, lean_object* v_x_2215_){
_start:
{
lean_object* v___x_2216_; 
v___x_2216_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___redArg(v_a_2214_, v_x_2215_);
return v___x_2216_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1___boxed(lean_object* v_00_u03b2_2217_, lean_object* v_a_2218_, lean_object* v_x_2219_){
_start:
{
lean_object* v_res_2220_; 
v_res_2220_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__1_spec__1(v_00_u03b2_2217_, v_a_2218_, v_x_2219_);
lean_dec(v_x_2219_);
lean_dec_ref(v_a_2218_);
return v_res_2220_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___redArg(lean_object* v_imp_2221_, lean_object* v_a_2222_, lean_object* v_a_2223_, lean_object* v_a_2224_, lean_object* v_a_2225_, lean_object* v_a_2226_, lean_object* v_a_2227_){
_start:
{
lean_object* v___y_2235_; uint8_t v___y_2236_; 
lean_inc_ref(v_imp_2221_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_imp_2221_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
v___y_2235_ = _res.v0;
v___y_2236_ = _res.v1;
}
if (v___y_2236_ == 0)
{
uint8_t v___x_2237_; 
v___x_2237_ = lean_unbox(v___y_2235_);
lean_dec(v___y_2235_);
if (v___x_2237_ == 0)
{
lean_object* v___y_2238_; uint8_t v___y_2239_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_imp_2221_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
v___y_2238_ = _res.v0;
v___y_2239_ = _res.v1;
}
if (v___y_2239_ == 0)
{
uint8_t v___x_2240_; 
v___x_2240_ = lean_unbox(v___y_2238_);
lean_dec(v___y_2238_);
if (v___x_2240_ == 0)
{
lean_object* v___x_2241_; uint8_t v_tag_2242_; 
v___x_2241_ = lean_box(1);
v_tag_2242_ = 0;
struct lean_results_1 _res = {v___x_2241_, v_tag_2242_};
return _res;
}
else
{
lean_object* v___x_2243_; uint8_t v_tag_2244_; 
v___x_2243_ = lean_box(0);
v_tag_2244_ = 0;
struct lean_results_1 _res = {v___x_2243_, v_tag_2244_};
return _res;
}
}
else
{
uint8_t v_tag_2245_; 
v_tag_2245_ = 1;
struct lean_results_1 _res = {v___y_2238_, v_tag_2245_};
return _res;
}
}
else
{
lean_object* v_binderType_2246_; lean_object* v_body_2247_; lean_object* v___y_2248_; uint8_t v___y_2249_; 
v_binderType_2246_ = lean_ctor_get(v_imp_2221_, 1);
lean_inc_ref_n(v_binderType_2246_, 2);
v_body_2247_ = lean_ctor_get(v_imp_2221_, 2);
lean_inc_ref(v_body_2247_);
lean_dec_ref(v_imp_2221_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_binderType_2246_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
v___y_2248_ = _res.v0;
v___y_2249_ = _res.v1;
}
if (v___y_2249_ == 0)
{
uint8_t v___x_2250_; 
v___x_2250_ = lean_unbox(v___y_2248_);
lean_dec(v___y_2248_);
if (v___x_2250_ == 0)
{
lean_object* v___y_2251_; uint8_t v___y_2252_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_binderType_2246_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
v___y_2251_ = _res.v0;
v___y_2252_ = _res.v1;
}
if (v___y_2252_ == 0)
{
uint8_t v___x_2259_; 
v___x_2259_ = lean_unbox(v___y_2251_);
if (v___x_2259_ == 0)
{
uint8_t v___x_2260_; 
v___x_2260_ = l_Lean_Expr_hasLooseBVars(v_body_2247_);
if (v___x_2260_ == 0)
{
lean_object* v___y_2261_; uint8_t v___y_2262_; 
lean_inc_ref(v_body_2247_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_body_2247_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
v___y_2261_ = _res.v0;
v___y_2262_ = _res.v1;
}
if (v___y_2262_ == 0)
{
uint8_t v___x_2263_; 
v___x_2263_ = lean_unbox(v___y_2261_);
lean_dec(v___y_2261_);
if (v___x_2263_ == 0)
{
lean_object* v___y_2264_; uint8_t v___y_2265_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqFalse___redArg(v_body_2247_, v_a_2222_, v_a_2223_, v_a_2224_, v_a_2225_, v_a_2226_, v_a_2227_);
v___y_2264_ = _res.v0;
v___y_2265_ = _res.v1;
}
if (v___y_2265_ == 0)
{
uint8_t v___x_2266_; 
v___x_2266_ = lean_unbox(v___y_2264_);
lean_dec(v___y_2264_);
if (v___x_2266_ == 0)
{
goto v___jp_2253_;
}
else
{
lean_dec(v___y_2251_);
goto v___jp_2229_;
}
}
else
{
uint8_t v_tag_2267_; 
lean_dec(v___y_2251_);
v_tag_2267_ = 1;
struct lean_results_1 _res = {v___y_2264_, v_tag_2267_};
return _res;
}
}
else
{
lean_dec(v___y_2251_);
lean_dec_ref(v_body_2247_);
goto v___jp_2229_;
}
}
else
{
uint8_t v_tag_2268_; 
lean_dec(v___y_2251_);
lean_dec_ref(v_body_2247_);
v_tag_2268_ = 1;
struct lean_results_1 _res = {v___y_2261_, v_tag_2268_};
return _res;
}
}
else
{
lean_dec_ref(v_body_2247_);
goto v___jp_2253_;
}
}
else
{
lean_dec(v___y_2251_);
lean_dec_ref(v_body_2247_);
goto v___jp_2232_;
}
v___jp_2253_:
{
lean_object* v___x_2254_; lean_object* v___x_2255_; uint8_t v___x_2256_; uint8_t v___x_2257_; uint8_t v_tag_2258_; 
v___x_2254_ = lean_unsigned_to_nat(2u);
v___x_2255_ = lean_alloc_ctor(2, 1, 2);
lean_ctor_set(v___x_2255_, 0, v___x_2254_);
v___x_2256_ = lean_unbox(v___y_2251_);
lean_ctor_set_uint8(v___x_2255_, sizeof(void*)*1, v___x_2256_);
v___x_2257_ = lean_unbox(v___y_2251_);
lean_dec(v___y_2251_);
lean_ctor_set_uint8(v___x_2255_, sizeof(void*)*1 + 1, v___x_2257_);
v_tag_2258_ = 0;
struct lean_results_1 _res = {v___x_2255_, v_tag_2258_};
return _res;
}
}
else
{
uint8_t v_tag_2269_; 
lean_dec_ref(v_body_2247_);
v_tag_2269_ = 1;
struct lean_results_1 _res = {v___y_2251_, v_tag_2269_};
return _res;
}
}
else
{
lean_dec_ref(v_body_2247_);
lean_dec_ref(v_binderType_2246_);
goto v___jp_2232_;
}
}
else
{
uint8_t v_tag_2270_; 
lean_dec_ref(v_body_2247_);
lean_dec_ref(v_binderType_2246_);
v_tag_2270_ = 1;
struct lean_results_1 _res = {v___y_2248_, v_tag_2270_};
return _res;
}
}
}
else
{
uint8_t v_tag_2271_; 
lean_dec_ref(v_imp_2221_);
v_tag_2271_ = 1;
struct lean_results_1 _res = {v___y_2235_, v_tag_2271_};
return _res;
}
v___jp_2229_:
{
lean_object* v___x_2230_; uint8_t v_tag_2231_; 
v___x_2230_ = lean_box(0);
v_tag_2231_ = 0;
struct lean_results_1 _res = {v___x_2230_, v_tag_2231_};
return _res;
}
v___jp_2232_:
{
lean_object* v___x_2233_; uint8_t v_tag_2234_; 
v___x_2233_ = lean_box(0);
v_tag_2234_ = 0;
struct lean_results_1 _res = {v___x_2233_, v_tag_2234_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___redArg___boxed(lean_object* v_imp_2272_, lean_object* v_a_2273_, lean_object* v_a_2274_, lean_object* v_a_2275_, lean_object* v_a_2276_, lean_object* v_a_2277_, lean_object* v_a_2278_, lean_object* v_a_2279_){
_start:
{
lean_object* v_res_2280_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___redArg(v_imp_2272_, v_a_2273_, v_a_2274_, v_a_2275_, v_a_2276_, v_a_2277_, v_a_2278_);
v_res_2280_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2280_, 0, _res.v0);
}
lean_dec(v_a_2278_);
lean_dec_ref(v_a_2277_);
lean_dec(v_a_2276_);
lean_dec_ref(v_a_2275_);
lean_dec_ref(v_a_2274_);
lean_dec(v_a_2273_);
return v_res_2280_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus(lean_object* v_imp_2281_, lean_object* v_h_2282_, lean_object* v_a_2283_, lean_object* v_a_2284_, lean_object* v_a_2285_, lean_object* v_a_2286_, lean_object* v_a_2287_, lean_object* v_a_2288_, lean_object* v_a_2289_, lean_object* v_a_2290_, lean_object* v_a_2291_, lean_object* v_a_2292_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___redArg(v_imp_2281_, v_a_2283_, v_a_2287_, v_a_2289_, v_a_2290_, v_a_2291_, v_a_2292_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___boxed(lean_object* v_imp_2296_, lean_object* v_h_2297_, lean_object* v_a_2298_, lean_object* v_a_2299_, lean_object* v_a_2300_, lean_object* v_a_2301_, lean_object* v_a_2302_, lean_object* v_a_2303_, lean_object* v_a_2304_, lean_object* v_a_2305_, lean_object* v_a_2306_, lean_object* v_a_2307_, lean_object* v_a_2308_){
_start:
{
lean_object* v_res_2309_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus(v_imp_2296_, v_h_2297_, v_a_2298_, v_a_2299_, v_a_2300_, v_a_2301_, v_a_2302_, v_a_2303_, v_a_2304_, v_a_2305_, v_a_2306_, v_a_2307_);
v_res_2309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2309_, 0, _res.v0);
}
lean_dec(v_a_2307_);
lean_dec_ref(v_a_2306_);
lean_dec(v_a_2305_);
lean_dec_ref(v_a_2304_);
lean_dec(v_a_2303_);
lean_dec_ref(v_a_2302_);
lean_dec(v_a_2301_);
lean_dec_ref(v_a_2300_);
lean_dec(v_a_2299_);
lean_dec(v_a_2298_);
return v_res_2309_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkSplitStatusCore(lean_object* v_s_2310_, lean_object* v_isCongrToPrevSplit_2311_, lean_object* v_a_2312_, lean_object* v_a_2313_, lean_object* v_a_2314_, lean_object* v_a_2315_, lean_object* v_a_2316_, lean_object* v_a_2317_, lean_object* v_a_2318_, lean_object* v_a_2319_, lean_object* v_a_2320_, lean_object* v_a_2321_){
_start:
{
switch(lean_ptr_tag(v_s_2310_))
{
case 0:
{
lean_object* v_e_2323_; 
v_e_2323_ = lean_ctor_get(v_s_2310_, 0);
lean_inc_ref(v_e_2323_);
lean_dec_ref_known(v_s_2310_, 2);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus(v_e_2323_, v_isCongrToPrevSplit_2311_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_);
}
case 1:
{
lean_object* v_e_2326_; 
lean_dec_ref(v_isCongrToPrevSplit_2311_);
v_e_2326_ = lean_ctor_get(v_s_2310_, 0);
lean_inc_ref(v_e_2326_);
lean_dec_ref_known(v_s_2310_, 2);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkForallStatus___redArg(v_e_2326_, v_a_2312_, v_a_2316_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_);
}
case 2:
{
lean_object* v_a_2329_; lean_object* v_b_2330_; lean_object* v_eq_2331_; 
lean_dec_ref(v_isCongrToPrevSplit_2311_);
v_a_2329_ = lean_ctor_get(v_s_2310_, 0);
lean_inc_ref(v_a_2329_);
v_b_2330_ = lean_ctor_get(v_s_2310_, 1);
lean_inc_ref(v_b_2330_);
v_eq_2331_ = lean_ctor_get(v_s_2310_, 3);
lean_inc_ref(v_eq_2331_);
lean_dec_ref_known(v_s_2310_, 5);
return l_Lean_Meta_Grind_checkSplitInfoArgStatus(v_a_2329_, v_b_2330_, v_eq_2331_, v_a_2312_, v_a_2313_, v_a_2314_, v_a_2315_, v_a_2316_, v_a_2317_, v_a_2318_, v_a_2319_, v_a_2320_, v_a_2321_);
}
default: LEAN_UNREACHABLE();
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkSplitStatusCore___boxed(lean_object* v_s_2334_, lean_object* v_isCongrToPrevSplit_2335_, lean_object* v_a_2336_, lean_object* v_a_2337_, lean_object* v_a_2338_, lean_object* v_a_2339_, lean_object* v_a_2340_, lean_object* v_a_2341_, lean_object* v_a_2342_, lean_object* v_a_2343_, lean_object* v_a_2344_, lean_object* v_a_2345_, lean_object* v_a_2346_){
_start:
{
lean_object* v_res_2347_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkSplitStatusCore(v_s_2334_, v_isCongrToPrevSplit_2335_, v_a_2336_, v_a_2337_, v_a_2338_, v_a_2339_, v_a_2340_, v_a_2341_, v_a_2342_, v_a_2343_, v_a_2344_, v_a_2345_);
v_res_2347_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2347_, 0, _res.v0);
}
lean_dec(v_a_2345_);
lean_dec_ref(v_a_2344_);
lean_dec(v_a_2343_);
lean_dec_ref(v_a_2342_);
lean_dec(v_a_2341_);
lean_dec_ref(v_a_2340_);
lean_dec(v_a_2339_);
lean_dec_ref(v_a_2338_);
lean_dec(v_a_2337_);
lean_dec(v_a_2336_);
return v_res_2347_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_checkSplitStatus(lean_object* v_s_2348_, lean_object* v_a_2349_, lean_object* v_a_2350_, lean_object* v_a_2351_, lean_object* v_a_2352_, lean_object* v_a_2353_, lean_object* v_a_2354_, lean_object* v_a_2355_, lean_object* v_a_2356_, lean_object* v_a_2357_, lean_object* v_a_2358_){
_start:
{
lean_object* v___y_2360_; uint8_t v___y_2361_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg(v_a_2349_);
v___y_2360_ = _res.v0;
v___y_2361_ = _res.v1;
}
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkSplitStatusCore(v_s_2348_, v___y_2360_, v_a_2349_, v_a_2350_, v_a_2351_, v_a_2352_, v_a_2353_, v_a_2354_, v_a_2355_, v_a_2356_, v_a_2357_, v_a_2358_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_checkSplitStatus___boxed(lean_object* v_s_2364_, lean_object* v_a_2365_, lean_object* v_a_2366_, lean_object* v_a_2367_, lean_object* v_a_2368_, lean_object* v_a_2369_, lean_object* v_a_2370_, lean_object* v_a_2371_, lean_object* v_a_2372_, lean_object* v_a_2373_, lean_object* v_a_2374_, lean_object* v_a_2375_){
_start:
{
lean_object* v_res_2376_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkSplitStatus(v_s_2364_, v_a_2365_, v_a_2366_, v_a_2367_, v_a_2368_, v_a_2369_, v_a_2370_, v_a_2371_, v_a_2372_, v_a_2373_, v_a_2374_);
v_res_2376_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2376_, 0, _res.v0);
}
lean_dec(v_a_2374_);
lean_dec_ref(v_a_2373_);
lean_dec(v_a_2372_);
lean_dec_ref(v_a_2371_);
lean_dec(v_a_2370_);
lean_dec_ref(v_a_2369_);
lean_dec(v_a_2368_);
lean_dec_ref(v_a_2367_);
lean_dec(v_a_2366_);
lean_dec(v_a_2365_);
return v_res_2376_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorIdx___impl(lean_object* v_x_2377_){
_start:
{
lean_object* v___x_2378_; 
v___x_2378_ = lean_obj_tag_nat(v_x_2377_);
return v___x_2378_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorIdx___impl___boxed(lean_object* v_x_2379_){
_start:
{
lean_object* v_res_2380_; 
v_res_2380_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorIdx___impl(v_x_2379_);
lean_dec(v_x_2379_);
return v_res_2380_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___redArg(lean_object* v_t_2381_, lean_object* v_k_2382_){
_start:
{
if (!lean_is_scalar(v_t_2381_))
{
lean_object* v_c_2383_; lean_object* v_numCases_2384_; uint8_t v_isRec_2385_; uint8_t v_tryPostpone_2386_; lean_object* v___x_2387_; lean_object* v___x_2388_; lean_object* v___x_2389_; 
v_c_2383_ = lean_ctor_get(v_t_2381_, 0);
lean_inc_ref(v_c_2383_);
v_numCases_2384_ = lean_ctor_get(v_t_2381_, 1);
lean_inc(v_numCases_2384_);
v_isRec_2385_ = lean_ctor_get_uint8(v_t_2381_, sizeof(void*)*2);
v_tryPostpone_2386_ = lean_ctor_get_uint8(v_t_2381_, sizeof(void*)*2 + 1);
lean_dec_ref_known(v_t_2381_, 2);
v___x_2387_ = lean_box(v_isRec_2385_);
v___x_2388_ = lean_box(v_tryPostpone_2386_);
v___x_2389_ = lean_apply_4(v_k_2382_, v_c_2383_, v_numCases_2384_, v___x_2387_, v___x_2388_);
return v___x_2389_;
}
else
{
return v_k_2382_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim(lean_object* v_motive_2390_, lean_object* v_ctorIdx_2391_, lean_object* v_t_2392_, lean_object* v_h_2393_, lean_object* v_k_2394_){
_start:
{
lean_object* v___x_2395_; 
v___x_2395_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___redArg(v_t_2392_, v_k_2394_);
return v___x_2395_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___boxed(lean_object* v_motive_2396_, lean_object* v_ctorIdx_2397_, lean_object* v_t_2398_, lean_object* v_h_2399_, lean_object* v_k_2400_){
_start:
{
lean_object* v_res_2401_; 
v_res_2401_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim(v_motive_2396_, v_ctorIdx_2397_, v_t_2398_, v_h_2399_, v_k_2400_);
lean_dec(v_ctorIdx_2397_);
return v_res_2401_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_none_elim___redArg(lean_object* v_t_2402_, lean_object* v_none_2403_){
_start:
{
lean_object* v___x_2404_; 
v___x_2404_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___redArg(v_t_2402_, v_none_2403_);
return v___x_2404_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_none_elim(lean_object* v_motive_2405_, lean_object* v_t_2406_, lean_object* v_h_2407_, lean_object* v_none_2408_){
_start:
{
lean_object* v___x_2409_; 
v___x_2409_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___redArg(v_t_2406_, v_none_2408_);
return v___x_2409_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_some_elim___redArg(lean_object* v_t_2410_, lean_object* v_some_2411_){
_start:
{
lean_object* v___x_2412_; 
v___x_2412_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___redArg(v_t_2410_, v_some_2411_);
return v___x_2412_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_some_elim(lean_object* v_motive_2413_, lean_object* v_t_2414_, lean_object* v_h_2415_, lean_object* v_some_2416_){
_start:
{
lean_object* v___x_2417_; 
v___x_2417_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_SplitCandidate_ctorElim___redArg(v_t_2414_, v_some_2416_);
return v___x_2417_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs_spec__0(uint64_t v_a_2418_, lean_object* v_as_2419_, size_t v_i_2420_, size_t v_stop_2421_){
_start:
{
uint8_t v___x_2422_; 
v___x_2422_ = lean_usize_dec_eq(v_i_2420_, v_stop_2421_);
if (v___x_2422_ == 0)
{
lean_object* v___x_2423_; uint8_t v___x_2424_; 
v___x_2423_ = lean_array_uget_borrowed(v_as_2419_, v_i_2420_);
v___x_2424_ = l_Lean_Meta_Grind_AnchorRef_matches(v___x_2423_, v_a_2418_);
if (v___x_2424_ == 0)
{
size_t v___x_2425_; size_t v___x_2426_; 
v___x_2425_ = ((size_t)1ULL);
v___x_2426_ = lean_usize_add(v_i_2420_, v___x_2425_);
v_i_2420_ = v___x_2426_;
goto _start;
}
else
{
return v___x_2424_;
}
}
else
{
uint8_t v___x_2428_; 
v___x_2428_ = 0;
return v___x_2428_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs_spec__0___boxed(lean_object* v_a_2429_, lean_object* v_as_2430_, lean_object* v_i_2431_, lean_object* v_stop_2432_){
_start:
{
uint64_t v_a_1993__boxed_2433_; size_t v_i_boxed_2434_; size_t v_stop_boxed_2435_; uint8_t v_res_2436_; lean_object* v_r_2437_; 
v_a_1993__boxed_2433_ = lean_unbox_uint64(v_a_2429_);
lean_dec_ref(v_a_2429_);
v_i_boxed_2434_ = lean_unbox_usize(v_i_2431_);
lean_dec(v_i_2431_);
v_stop_boxed_2435_ = lean_unbox_usize(v_stop_2432_);
lean_dec(v_stop_2432_);
v_res_2436_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs_spec__0(v_a_1993__boxed_2433_, v_as_2430_, v_i_boxed_2434_, v_stop_boxed_2435_);
lean_dec_ref(v_as_2430_);
v_r_2437_ = lean_box(v_res_2436_);
return v_r_2437_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs(lean_object* v_c_2438_, lean_object* v_a_2439_, lean_object* v_a_2440_, lean_object* v_a_2441_, lean_object* v_a_2442_, lean_object* v_a_2443_, lean_object* v_a_2444_, lean_object* v_a_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_){
_start:
{
lean_object* v___y_2449_; uint8_t v___y_2450_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAnchorRefs___redArg(v_a_2440_);
v___y_2449_ = _res.v0;
v___y_2450_ = _res.v1;
}
if (v___y_2450_ == 0)
{
if (lean_obj_tag(v___y_2449_) == 1)
{
lean_object* v_val_2451_; lean_object* v___y_2452_; uint8_t v___y_2453_; 
v_val_2451_ = lean_ctor_get(v___y_2449_, 0);
lean_inc(v_val_2451_);
lean_dec_ref_known(v___y_2449_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitInfo_getAnchor(v_c_2438_, v_a_2439_, v_a_2440_, v_a_2441_, v_a_2442_, v_a_2443_, v_a_2444_, v_a_2445_, v_a_2446_, v_a_2447_);
v___y_2452_ = _res.v0;
v___y_2453_ = _res.v1;
}
if (v___y_2453_ == 0)
{
lean_object* v___x_2454_; lean_object* v___x_2455_; uint8_t v___x_2456_; 
v___x_2454_ = lean_unsigned_to_nat(0u);
v___x_2455_ = lean_array_get_size(v_val_2451_);
v___x_2456_ = lean_nat_dec_lt(v___x_2454_, v___x_2455_);
if (v___x_2456_ == 0)
{
uint8_t v_tag_2457_; lean_object* v___x_2458_; 
lean_dec(v___y_2452_);
lean_dec(v_val_2451_);
v_tag_2457_ = 0;
v___x_2458_ = lean_box(v___x_2456_);
struct lean_results_1 _res = {v___x_2458_, v_tag_2457_};
return _res;
}
else
{
if (v___x_2456_ == 0)
{
uint8_t v_tag_2459_; lean_object* v___x_2460_; 
lean_dec(v___y_2452_);
lean_dec(v_val_2451_);
v_tag_2459_ = 0;
v___x_2460_ = lean_box(v___x_2456_);
struct lean_results_1 _res = {v___x_2460_, v_tag_2459_};
return _res;
}
else
{
size_t v___x_2461_; size_t v___x_2462_; uint64_t v___x_2463_; uint8_t v___x_2464_; uint8_t v_tag_2465_; lean_object* v___x_2466_; 
v___x_2461_ = ((size_t)0ULL);
v___x_2462_ = lean_usize_of_nat(v___x_2455_);
v___x_2463_ = lean_unbox_uint64(v___y_2452_);
lean_dec(v___y_2452_);
v___x_2464_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs_spec__0(v___x_2463_, v_val_2451_, v___x_2461_, v___x_2462_);
lean_dec(v_val_2451_);
v_tag_2465_ = 0;
v___x_2466_ = lean_box(v___x_2464_);
struct lean_results_1 _res = {v___x_2466_, v_tag_2465_};
return _res;
}
}
}
else
{
uint8_t v_tag_2467_; 
lean_dec(v_val_2451_);
v_tag_2467_ = 1;
struct lean_results_1 _res = {v___y_2452_, v_tag_2467_};
return _res;
}
}
else
{
uint8_t v___x_2468_; uint8_t v_tag_2469_; lean_object* v___x_2470_; 
lean_dec(v___y_2449_);
v___x_2468_ = 1;
v_tag_2469_ = 0;
v___x_2470_ = lean_box(v___x_2468_);
struct lean_results_1 _res = {v___x_2470_, v_tag_2469_};
return _res;
}
}
else
{
uint8_t v_tag_2471_; 
v_tag_2471_ = 1;
struct lean_results_1 _res = {v___y_2449_, v_tag_2471_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs___boxed(lean_object* v_c_2472_, lean_object* v_a_2473_, lean_object* v_a_2474_, lean_object* v_a_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_){
_start:
{
lean_object* v_res_2483_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs(v_c_2472_, v_a_2473_, v_a_2474_, v_a_2475_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_);
v_res_2483_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2483_, 0, _res.v0);
}
lean_dec(v_a_2481_);
lean_dec_ref(v_a_2480_);
lean_dec(v_a_2479_);
lean_dec_ref(v_a_2478_);
lean_dec(v_a_2477_);
lean_dec_ref(v_a_2476_);
lean_dec(v_a_2475_);
lean_dec_ref(v_a_2474_);
lean_dec(v_a_2473_);
lean_dec_ref(v_c_2472_);
return v_res_2483_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__1(void){
_start:
{
lean_object* v___x_2485_; lean_object* v___x_2486_; 
v___x_2485_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__0));
v___x_2486_ = l_Lean_stringToMessageData(v___x_2485_);
return v___x_2486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go(lean_object* v_isCongrToPrevSplit_2487_, lean_object* v_cs_2488_, lean_object* v_c_x3f_2489_, lean_object* v_cs_x27_2490_, lean_object* v_a_2491_, lean_object* v_a_2492_, lean_object* v_a_2493_, lean_object* v_a_2494_, lean_object* v_a_2495_, lean_object* v_a_2496_, lean_object* v_a_2497_, lean_object* v_a_2498_, lean_object* v_a_2499_, lean_object* v_a_2500_){
_start:
{
if (!lean_is_scalar(v_cs_2488_))
{
lean_object* v_head_2626_; lean_object* v_tail_2627_; lean_object* v___x_2629_; uint8_t v_isShared_2630_; uint8_t v_isSharedCheck_2807_; 
v_head_2626_ = lean_ctor_get(v_cs_2488_, 0);
v_tail_2627_ = lean_ctor_get(v_cs_2488_, 1);
v_isSharedCheck_2807_ = !lean_is_exclusive(v_cs_2488_);
if (v_isSharedCheck_2807_ == 0)
{
v___x_2629_ = v_cs_2488_;
v_isShared_2630_ = v_isSharedCheck_2807_;
goto v_resetjp_2628_;
}
else
{
lean_inc(v_tail_2627_);
lean_inc(v_head_2626_);
lean_dec(v_cs_2488_);
v___x_2629_ = lean_box(0);
v_isShared_2630_ = v_isSharedCheck_2807_;
goto v_resetjp_2628_;
}
v_resetjp_2628_:
{
lean_object* v___y_2632_; lean_object* v___y_2633_; lean_object* v___y_2634_; lean_object* v___y_2635_; lean_object* v___y_2636_; lean_object* v___y_2637_; lean_object* v___y_2638_; lean_object* v___y_2639_; lean_object* v___y_2640_; lean_object* v___y_2641_; lean_object* v___y_2648_; lean_object* v___y_2649_; lean_object* v___y_2650_; lean_object* v___y_2651_; lean_object* v___y_2652_; lean_object* v___y_2653_; uint8_t v___y_2654_; lean_object* v___y_2655_; lean_object* v___y_2656_; lean_object* v___y_2657_; lean_object* v___y_2658_; lean_object* v___y_2659_; uint8_t v___y_2660_; lean_object* v___y_2661_; lean_object* v___y_2667_; lean_object* v___y_2668_; lean_object* v___y_2669_; lean_object* v___y_2670_; lean_object* v___y_2671_; lean_object* v___y_2672_; uint8_t v___y_2673_; lean_object* v___y_2674_; lean_object* v___y_2675_; lean_object* v___y_2676_; lean_object* v___y_2677_; lean_object* v___y_2678_; lean_object* v___y_2679_; uint8_t v___y_2680_; lean_object* v___y_2681_; lean_object* v___y_2691_; lean_object* v___y_2692_; lean_object* v___y_2693_; lean_object* v___y_2694_; lean_object* v___y_2695_; lean_object* v___y_2696_; uint8_t v___y_2697_; lean_object* v___y_2698_; lean_object* v___y_2699_; lean_object* v___y_2700_; lean_object* v___y_2701_; lean_object* v___y_2702_; lean_object* v___y_2703_; lean_object* v___y_2704_; uint8_t v___y_2705_; lean_object* v___y_2709_; lean_object* v___y_2710_; lean_object* v___y_2711_; lean_object* v___y_2712_; lean_object* v___y_2713_; lean_object* v___y_2714_; uint8_t v___y_2715_; lean_object* v___y_2716_; lean_object* v___y_2717_; lean_object* v___y_2718_; lean_object* v___y_2719_; lean_object* v___y_2720_; lean_object* v___y_2721_; lean_object* v___y_2722_; uint8_t v___y_2723_; uint8_t v___y_2724_; lean_object* v___y_2727_; uint8_t v___y_2728_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkAnchorRefs(v_head_2626_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_, v_a_2497_, v_a_2498_, v_a_2499_, v_a_2500_);
v___y_2727_ = _res.v0;
v___y_2728_ = _res.v1;
}
if (v___y_2728_ == 0)
{
uint8_t v___x_2729_; 
v___x_2729_ = lean_unbox(v___y_2727_);
lean_dec(v___y_2727_);
if (v___x_2729_ == 0)
{
lean_del_object(v___x_2629_);
lean_dec(v_head_2626_);
v_cs_2488_ = v_tail_2627_;
goto _start;
}
else
{
lean_object* v_toCold_2732_; lean_object* v_options_2733_; lean_object* v_inheritedTraceOptions_2734_; uint8_t v_hasTrace_2735_; uint8_t v___x_2736_; lean_object* v___y_2738_; lean_object* v___y_2739_; lean_object* v___y_2740_; lean_object* v___y_2741_; lean_object* v___y_2742_; uint8_t v___y_2743_; lean_object* v___y_2744_; lean_object* v___y_2745_; lean_object* v___y_2746_; lean_object* v___y_2747_; lean_object* v___y_2748_; uint8_t v___y_2749_; lean_object* v___y_2750_; uint8_t v___y_2751_; lean_object* v___y_2763_; lean_object* v___y_2764_; lean_object* v___y_2765_; lean_object* v___y_2766_; lean_object* v___y_2767_; lean_object* v___y_2768_; lean_object* v___y_2769_; lean_object* v___y_2770_; lean_object* v___y_2771_; lean_object* v___y_2772_; 
v_toCold_2732_ = lean_ctor_get(v_a_2499_, 0);
v_options_2733_ = lean_ctor_get(v_toCold_2732_, 2);
v_inheritedTraceOptions_2734_ = lean_ctor_get(v_toCold_2732_, 11);
v_hasTrace_2735_ = lean_ctor_get_uint8(v_options_2733_, sizeof(void*)*1);
v___x_2736_ = 0;
if (v_hasTrace_2735_ == 0)
{
v___y_2763_ = v_a_2491_;
v___y_2764_ = v_a_2492_;
v___y_2765_ = v_a_2493_;
v___y_2766_ = v_a_2494_;
v___y_2767_ = v_a_2495_;
v___y_2768_ = v_a_2496_;
v___y_2769_ = v_a_2497_;
v___y_2770_ = v_a_2498_;
v___y_2771_ = v_a_2499_;
v___y_2772_ = v_a_2500_;
goto v___jp_2762_;
}
else
{
lean_object* v___x_2793_; lean_object* v___x_2794_; uint8_t v___x_2795_; 
v___x_2793_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__7));
v___x_2794_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__10);
v___x_2795_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2734_, v_options_2733_, v___x_2794_);
if (v___x_2795_ == 0)
{
v___y_2763_ = v_a_2491_;
v___y_2764_ = v_a_2492_;
v___y_2765_ = v_a_2493_;
v___y_2766_ = v_a_2494_;
v___y_2767_ = v_a_2495_;
v___y_2768_ = v_a_2496_;
v___y_2769_ = v_a_2497_;
v___y_2770_ = v_a_2498_;
v___y_2771_ = v_a_2499_;
v___y_2772_ = v_a_2500_;
goto v___jp_2762_;
}
else
{
lean_object* v___y_2796_; uint8_t v___y_2797_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_2491_, v_a_2492_, v_a_2493_, v_a_2494_, v_a_2495_, v_a_2496_, v_a_2497_, v_a_2498_, v_a_2499_, v_a_2500_);
v___y_2796_ = _res.v0;
v___y_2797_ = _res.v1;
}
if (v___y_2797_ == 0)
{
lean_object* v___x_2798_; lean_object* v___x_2799_; lean_object* v___x_2800_; lean_object* v___x_2801_; lean_object* v___y_2802_; uint8_t v___y_2803_; 
lean_dec(v___y_2796_);
v___x_2798_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__1, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___closed__1);
v___x_2799_ = l_Lean_Meta_Grind_SplitInfo_getExpr(v_head_2626_);
v___x_2800_ = l_Lean_MessageData_ofExpr(v___x_2799_);
v___x_2801_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2801_, 0, v___x_2798_);
lean_ctor_set(v___x_2801_, 1, v___x_2800_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg(v___x_2793_, v___x_2801_, v_a_2497_, v_a_2498_, v_a_2499_, v_a_2500_);
v___y_2802_ = _res.v0;
v___y_2803_ = _res.v1;
}
if (v___y_2803_ == 0)
{
lean_dec(v___y_2802_);
v___y_2763_ = v_a_2491_;
v___y_2764_ = v_a_2492_;
v___y_2765_ = v_a_2493_;
v___y_2766_ = v_a_2494_;
v___y_2767_ = v_a_2495_;
v___y_2768_ = v_a_2496_;
v___y_2769_ = v_a_2497_;
v___y_2770_ = v_a_2498_;
v___y_2771_ = v_a_2499_;
v___y_2772_ = v_a_2500_;
goto v___jp_2762_;
}
else
{
uint8_t v_tag_2804_; 
lean_del_object(v___x_2629_);
lean_dec(v_tail_2627_);
lean_dec(v_head_2626_);
lean_dec(v_cs_x27_2490_);
lean_dec(v_c_x3f_2489_);
lean_dec_ref(v_isCongrToPrevSplit_2487_);
v_tag_2804_ = 1;
struct lean_results_1 _res = {v___y_2802_, v_tag_2804_};
return _res;
}
}
else
{
uint8_t v_tag_2805_; 
lean_del_object(v___x_2629_);
lean_dec(v_tail_2627_);
lean_dec(v_head_2626_);
lean_dec(v_cs_x27_2490_);
lean_dec(v_c_x3f_2489_);
lean_dec_ref(v_isCongrToPrevSplit_2487_);
v_tag_2805_ = 1;
struct lean_results_1 _res = {v___y_2796_, v_tag_2805_};
return _res;
}
}
}
v___jp_2737_:
{
if (!lean_is_scalar(v_c_x3f_2489_))
{
uint8_t v_tryPostpone_2755_; 
v_tryPostpone_2755_ = lean_ctor_get_uint8(v_c_x3f_2489_, sizeof(void*)*2 + 1);
if (v_tryPostpone_2755_ == 0)
{
if (v___y_2749_ == 0)
{
lean_object* v_c_2756_; lean_object* v_numCases_2757_; 
v_c_2756_ = lean_ctor_get(v_c_x3f_2489_, 0);
v_numCases_2757_ = lean_ctor_get(v_c_x3f_2489_, 1);
lean_inc(v_numCases_2757_);
lean_inc_ref(v_c_2756_);
v___y_2709_ = v___y_2738_;
v___y_2710_ = v___y_2739_;
v___y_2711_ = v___y_2740_;
v___y_2712_ = v___y_2741_;
v___y_2713_ = v___y_2742_;
v___y_2714_ = v_c_2756_;
v___y_2715_ = v___y_2743_;
v___y_2716_ = v___y_2744_;
v___y_2717_ = v_numCases_2757_;
v___y_2718_ = v___y_2745_;
v___y_2719_ = v___y_2747_;
v___y_2720_ = v___y_2746_;
v___y_2721_ = v___y_2748_;
v___y_2722_ = v___y_2750_;
v___y_2723_ = v___y_2749_;
v___y_2724_ = v___x_2736_;
goto v___jp_2708_;
}
else
{
lean_dec(v___y_2744_);
v___y_2632_ = v___y_2738_;
v___y_2633_ = v___y_2739_;
v___y_2634_ = v___y_2745_;
v___y_2635_ = v___y_2747_;
v___y_2636_ = v___y_2740_;
v___y_2637_ = v___y_2746_;
v___y_2638_ = v___y_2741_;
v___y_2639_ = v___y_2742_;
v___y_2640_ = v___y_2748_;
v___y_2641_ = v___y_2750_;
goto v___jp_2631_;
}
}
else
{
if (v___y_2749_ == 0)
{
lean_object* v_c_2758_; 
lean_del_object(v___x_2629_);
v_c_2758_ = lean_ctor_get(v_c_x3f_2489_, 0);
lean_inc_ref(v_c_2758_);
lean_dec_ref_known(v_c_x3f_2489_, 2);
v___y_2648_ = v___y_2738_;
v___y_2649_ = v___y_2739_;
v___y_2650_ = v___y_2740_;
v___y_2651_ = v___y_2741_;
v___y_2652_ = v___y_2742_;
v___y_2653_ = v_c_2758_;
v___y_2654_ = v___y_2743_;
v___y_2655_ = v___y_2744_;
v___y_2656_ = v___y_2745_;
v___y_2657_ = v___y_2747_;
v___y_2658_ = v___y_2746_;
v___y_2659_ = v___y_2748_;
v___y_2660_ = v___y_2749_;
v___y_2661_ = v___y_2750_;
goto v___jp_2647_;
}
else
{
if (v___y_2751_ == 0)
{
lean_object* v_c_2759_; lean_object* v_numCases_2760_; 
v_c_2759_ = lean_ctor_get(v_c_x3f_2489_, 0);
v_numCases_2760_ = lean_ctor_get(v_c_x3f_2489_, 1);
lean_inc(v_numCases_2760_);
lean_inc_ref(v_c_2759_);
v___y_2709_ = v___y_2738_;
v___y_2710_ = v___y_2739_;
v___y_2711_ = v___y_2740_;
v___y_2712_ = v___y_2741_;
v___y_2713_ = v___y_2742_;
v___y_2714_ = v_c_2759_;
v___y_2715_ = v___y_2743_;
v___y_2716_ = v___y_2744_;
v___y_2717_ = v_numCases_2760_;
v___y_2718_ = v___y_2745_;
v___y_2719_ = v___y_2747_;
v___y_2720_ = v___y_2746_;
v___y_2721_ = v___y_2748_;
v___y_2722_ = v___y_2750_;
v___y_2723_ = v___y_2749_;
v___y_2724_ = v___y_2751_;
goto v___jp_2708_;
}
else
{
lean_object* v_c_2761_; 
lean_del_object(v___x_2629_);
v_c_2761_ = lean_ctor_get(v_c_x3f_2489_, 0);
lean_inc_ref(v_c_2761_);
lean_dec_ref_known(v_c_x3f_2489_, 2);
v___y_2648_ = v___y_2738_;
v___y_2649_ = v___y_2739_;
v___y_2650_ = v___y_2740_;
v___y_2651_ = v___y_2741_;
v___y_2652_ = v___y_2742_;
v___y_2653_ = v_c_2761_;
v___y_2654_ = v___y_2743_;
v___y_2655_ = v___y_2744_;
v___y_2656_ = v___y_2745_;
v___y_2657_ = v___y_2747_;
v___y_2658_ = v___y_2746_;
v___y_2659_ = v___y_2748_;
v___y_2660_ = v___y_2749_;
v___y_2661_ = v___y_2750_;
goto v___jp_2647_;
}
}
}
}
else
{
lean_object* v___x_2752_; 
lean_del_object(v___x_2629_);
v___x_2752_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2752_, 0, v_head_2626_);
lean_ctor_set(v___x_2752_, 1, v___y_2744_);
lean_ctor_set_uint8(v___x_2752_, sizeof(void*)*2, v___y_2743_);
lean_ctor_set_uint8(v___x_2752_, sizeof(void*)*2 + 1, v___y_2749_);
v_cs_2488_ = v_tail_2627_;
v_c_x3f_2489_ = v___x_2752_;
v_a_2491_ = v___y_2750_;
v_a_2492_ = v___y_2746_;
v_a_2493_ = v___y_2748_;
v_a_2494_ = v___y_2741_;
v_a_2495_ = v___y_2742_;
v_a_2496_ = v___y_2739_;
v_a_2497_ = v___y_2738_;
v_a_2498_ = v___y_2745_;
v_a_2499_ = v___y_2740_;
v_a_2500_ = v___y_2747_;
goto _start;
}
}
v___jp_2762_:
{
lean_object* v___y_2773_; uint8_t v___y_2774_; 
lean_inc_ref(v_isCongrToPrevSplit_2487_);
lean_inc(v_head_2626_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkSplitStatusCore(v_head_2626_, v_isCongrToPrevSplit_2487_, v___y_2763_, v___y_2764_, v___y_2765_, v___y_2766_, v___y_2767_, v___y_2768_, v___y_2769_, v___y_2770_, v___y_2771_, v___y_2772_);
v___y_2773_ = _res.v0;
v___y_2774_ = _res.v1;
}
if (v___y_2774_ == 0)
{
if (!lean_is_scalar(v___y_2773_))
{
lean_object* v_numCases_2780_; uint8_t v_isRec_2781_; uint8_t v_tryPostpone_2782_; lean_object* v___y_2783_; uint8_t v___y_2784_; 
v_numCases_2780_ = lean_ctor_get(v___y_2773_, 0);
lean_inc(v_numCases_2780_);
v_isRec_2781_ = lean_ctor_get_uint8(v___y_2773_, sizeof(void*)*1);
v_tryPostpone_2782_ = lean_ctor_get_uint8(v___y_2773_, sizeof(void*)*1 + 1);
lean_dec_ref_known(v___y_2773_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_cheapCasesOnly___redArg(v___y_2765_);
v___y_2783_ = _res.v0;
v___y_2784_ = _res.v1;
}
if (v___y_2784_ == 0)
{
uint8_t v___x_2785_; 
v___x_2785_ = lean_unbox(v___y_2783_);
lean_dec(v___y_2783_);
if (v___x_2785_ == 0)
{
v___y_2738_ = v___y_2769_;
v___y_2739_ = v___y_2768_;
v___y_2740_ = v___y_2771_;
v___y_2741_ = v___y_2766_;
v___y_2742_ = v___y_2767_;
v___y_2743_ = v_isRec_2781_;
v___y_2744_ = v_numCases_2780_;
v___y_2745_ = v___y_2770_;
v___y_2746_ = v___y_2764_;
v___y_2747_ = v___y_2772_;
v___y_2748_ = v___y_2765_;
v___y_2749_ = v_tryPostpone_2782_;
v___y_2750_ = v___y_2763_;
v___y_2751_ = v___x_2736_;
goto v___jp_2737_;
}
else
{
lean_object* v___x_2786_; uint8_t v___x_2787_; 
v___x_2786_ = lean_unsigned_to_nat(1u);
v___x_2787_ = lean_nat_dec_lt(v___x_2786_, v_numCases_2780_);
if (v___x_2787_ == 0)
{
v___y_2738_ = v___y_2769_;
v___y_2739_ = v___y_2768_;
v___y_2740_ = v___y_2771_;
v___y_2741_ = v___y_2766_;
v___y_2742_ = v___y_2767_;
v___y_2743_ = v_isRec_2781_;
v___y_2744_ = v_numCases_2780_;
v___y_2745_ = v___y_2770_;
v___y_2746_ = v___y_2764_;
v___y_2747_ = v___y_2772_;
v___y_2748_ = v___y_2765_;
v___y_2749_ = v_tryPostpone_2782_;
v___y_2750_ = v___y_2763_;
v___y_2751_ = v___x_2787_;
goto v___jp_2737_;
}
else
{
lean_object* v___x_2788_; 
lean_dec(v_numCases_2780_);
lean_del_object(v___x_2629_);
v___x_2788_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2788_, 0, v_head_2626_);
lean_ctor_set(v___x_2788_, 1, v_cs_x27_2490_);
v_cs_2488_ = v_tail_2627_;
v_cs_x27_2490_ = v___x_2788_;
v_a_2491_ = v___y_2763_;
v_a_2492_ = v___y_2764_;
v_a_2493_ = v___y_2765_;
v_a_2494_ = v___y_2766_;
v_a_2495_ = v___y_2767_;
v_a_2496_ = v___y_2768_;
v_a_2497_ = v___y_2769_;
v_a_2498_ = v___y_2770_;
v_a_2499_ = v___y_2771_;
v_a_2500_ = v___y_2772_;
goto _start;
}
}
}
else
{
uint8_t v_tag_2791_; 
lean_dec(v_numCases_2780_);
lean_del_object(v___x_2629_);
lean_dec(v_tail_2627_);
lean_dec(v_head_2626_);
lean_dec(v_cs_x27_2490_);
lean_dec(v_c_x3f_2489_);
lean_dec_ref(v_isCongrToPrevSplit_2487_);
v_tag_2791_ = 1;
struct lean_results_1 _res = {v___y_2783_, v_tag_2791_};
return _res;
}
}
else
switch(lean_unbox(v___y_2773_))
{
case 0:
{
lean_del_object(v___x_2629_);
lean_dec(v_head_2626_);
v_cs_2488_ = v_tail_2627_;
v_a_2491_ = v___y_2763_;
v_a_2492_ = v___y_2764_;
v_a_2493_ = v___y_2765_;
v_a_2494_ = v___y_2766_;
v_a_2495_ = v___y_2767_;
v_a_2496_ = v___y_2768_;
v_a_2497_ = v___y_2769_;
v_a_2498_ = v___y_2770_;
v_a_2499_ = v___y_2771_;
v_a_2500_ = v___y_2772_;
goto _start;
}
case 1:
{
lean_object* v___x_2777_; 
lean_del_object(v___x_2629_);
v___x_2777_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2777_, 0, v_head_2626_);
lean_ctor_set(v___x_2777_, 1, v_cs_x27_2490_);
v_cs_2488_ = v_tail_2627_;
v_cs_x27_2490_ = v___x_2777_;
v_a_2491_ = v___y_2763_;
v_a_2492_ = v___y_2764_;
v_a_2493_ = v___y_2765_;
v_a_2494_ = v___y_2766_;
v_a_2495_ = v___y_2767_;
v_a_2496_ = v___y_2768_;
v_a_2497_ = v___y_2769_;
v_a_2498_ = v___y_2770_;
v_a_2499_ = v___y_2771_;
v_a_2500_ = v___y_2772_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_2792_; 
lean_del_object(v___x_2629_);
lean_dec(v_tail_2627_);
lean_dec(v_head_2626_);
lean_dec(v_cs_x27_2490_);
lean_dec(v_c_x3f_2489_);
lean_dec_ref(v_isCongrToPrevSplit_2487_);
v_tag_2792_ = 1;
struct lean_results_1 _res = {v___y_2773_, v_tag_2792_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2806_; 
lean_del_object(v___x_2629_);
lean_dec(v_tail_2627_);
lean_dec(v_head_2626_);
lean_dec(v_cs_x27_2490_);
lean_dec(v_c_x3f_2489_);
lean_dec_ref(v_isCongrToPrevSplit_2487_);
v_tag_2806_ = 1;
struct lean_results_1 _res = {v___y_2727_, v_tag_2806_};
return _res;
}
v___jp_2631_:
{
lean_object* v___x_2643_; 
if (v_isShared_2630_ == 0)
{
lean_ctor_set(v___x_2629_, 1, v_cs_x27_2490_);
v___x_2643_ = v___x_2629_;
goto v_reusejp_2642_;
}
else
{
lean_object* v_reuseFailAlloc_2646_; 
v_reuseFailAlloc_2646_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2646_, 0, v_head_2626_);
lean_ctor_set(v_reuseFailAlloc_2646_, 1, v_cs_x27_2490_);
v___x_2643_ = v_reuseFailAlloc_2646_;
goto v_reusejp_2642_;
}
v_reusejp_2642_:
{
v_cs_2488_ = v_tail_2627_;
v_cs_x27_2490_ = v___x_2643_;
v_a_2491_ = v___y_2641_;
v_a_2492_ = v___y_2637_;
v_a_2493_ = v___y_2640_;
v_a_2494_ = v___y_2638_;
v_a_2495_ = v___y_2639_;
v_a_2496_ = v___y_2633_;
v_a_2497_ = v___y_2632_;
v_a_2498_ = v___y_2634_;
v_a_2499_ = v___y_2636_;
v_a_2500_ = v___y_2635_;
goto _start;
}
}
v___jp_2647_:
{
lean_object* v___x_2662_; lean_object* v___x_2663_; 
v___x_2662_ = lean_alloc_ctor(1, 2, 2);
lean_ctor_set(v___x_2662_, 0, v_head_2626_);
lean_ctor_set(v___x_2662_, 1, v___y_2655_);
lean_ctor_set_uint8(v___x_2662_, sizeof(void*)*2, v___y_2654_);
lean_ctor_set_uint8(v___x_2662_, sizeof(void*)*2 + 1, v___y_2660_);
v___x_2663_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2663_, 0, v___y_2653_);
lean_ctor_set(v___x_2663_, 1, v_cs_x27_2490_);
v_cs_2488_ = v_tail_2627_;
v_c_x3f_2489_ = v___x_2662_;
v_cs_x27_2490_ = v___x_2663_;
v_a_2491_ = v___y_2661_;
v_a_2492_ = v___y_2658_;
v_a_2493_ = v___y_2659_;
v_a_2494_ = v___y_2651_;
v_a_2495_ = v___y_2652_;
v_a_2496_ = v___y_2649_;
v_a_2497_ = v___y_2648_;
v_a_2498_ = v___y_2656_;
v_a_2499_ = v___y_2650_;
v_a_2500_ = v___y_2657_;
goto _start;
}
v___jp_2666_:
{
lean_object* v___y_2682_; uint8_t v___y_2683_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitInfo_getGeneration___redArg(v_head_2626_, v___y_2681_);
v___y_2682_ = _res.v0;
v___y_2683_ = _res.v1;
}
if (v___y_2683_ == 0)
{
lean_object* v___y_2684_; uint8_t v___y_2685_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitInfo_getGeneration___redArg(v___y_2672_, v___y_2681_);
v___y_2684_ = _res.v0;
v___y_2685_ = _res.v1;
}
if (v___y_2685_ == 0)
{
uint8_t v___x_2686_; 
v___x_2686_ = lean_nat_dec_lt(v___y_2682_, v___y_2684_);
lean_dec(v___y_2684_);
lean_dec(v___y_2682_);
if (v___x_2686_ == 0)
{
uint8_t v___x_2687_; 
v___x_2687_ = lean_nat_dec_lt(v___y_2674_, v___y_2675_);
lean_dec(v___y_2675_);
if (v___x_2687_ == 0)
{
lean_dec(v___y_2674_);
lean_dec_ref(v___y_2672_);
v___y_2632_ = v___y_2667_;
v___y_2633_ = v___y_2668_;
v___y_2634_ = v___y_2676_;
v___y_2635_ = v___y_2677_;
v___y_2636_ = v___y_2669_;
v___y_2637_ = v___y_2678_;
v___y_2638_ = v___y_2670_;
v___y_2639_ = v___y_2671_;
v___y_2640_ = v___y_2679_;
v___y_2641_ = v___y_2681_;
goto v___jp_2631_;
}
else
{
lean_del_object(v___x_2629_);
lean_dec(v_c_x3f_2489_);
v___y_2648_ = v___y_2667_;
v___y_2649_ = v___y_2668_;
v___y_2650_ = v___y_2669_;
v___y_2651_ = v___y_2670_;
v___y_2652_ = v___y_2671_;
v___y_2653_ = v___y_2672_;
v___y_2654_ = v___y_2673_;
v___y_2655_ = v___y_2674_;
v___y_2656_ = v___y_2676_;
v___y_2657_ = v___y_2677_;
v___y_2658_ = v___y_2678_;
v___y_2659_ = v___y_2679_;
v___y_2660_ = v___y_2680_;
v___y_2661_ = v___y_2681_;
goto v___jp_2647_;
}
}
else
{
lean_dec(v___y_2675_);
lean_del_object(v___x_2629_);
lean_dec(v_c_x3f_2489_);
v___y_2648_ = v___y_2667_;
v___y_2649_ = v___y_2668_;
v___y_2650_ = v___y_2669_;
v___y_2651_ = v___y_2670_;
v___y_2652_ = v___y_2671_;
v___y_2653_ = v___y_2672_;
v___y_2654_ = v___y_2673_;
v___y_2655_ = v___y_2674_;
v___y_2656_ = v___y_2676_;
v___y_2657_ = v___y_2677_;
v___y_2658_ = v___y_2678_;
v___y_2659_ = v___y_2679_;
v___y_2660_ = v___y_2680_;
v___y_2661_ = v___y_2681_;
goto v___jp_2647_;
}
}
else
{
uint8_t v_tag_2688_; 
lean_dec(v___y_2682_);
lean_dec(v___y_2675_);
lean_dec(v___y_2674_);
lean_dec_ref(v___y_2672_);
lean_del_object(v___x_2629_);
lean_dec(v_tail_2627_);
lean_dec(v_head_2626_);
lean_dec(v_cs_x27_2490_);
lean_dec(v_c_x3f_2489_);
lean_dec_ref(v_isCongrToPrevSplit_2487_);
v_tag_2688_ = 1;
struct lean_results_1 _res = {v___y_2684_, v_tag_2688_};
return _res;
}
}
else
{
uint8_t v_tag_2689_; 
lean_dec(v___y_2675_);
lean_dec(v___y_2674_);
lean_dec_ref(v___y_2672_);
lean_del_object(v___x_2629_);
lean_dec(v_tail_2627_);
lean_dec(v_head_2626_);
lean_dec(v_cs_x27_2490_);
lean_dec(v_c_x3f_2489_);
lean_dec_ref(v_isCongrToPrevSplit_2487_);
v_tag_2689_ = 1;
struct lean_results_1 _res = {v___y_2682_, v_tag_2689_};
return _res;
}
}
v___jp_2690_:
{
lean_object* v___x_2706_; uint8_t v___x_2707_; 
v___x_2706_ = lean_unsigned_to_nat(1u);
v___x_2707_ = lean_nat_dec_lt(v___x_2706_, v___y_2698_);
if (v___x_2707_ == 0)
{
v___y_2667_ = v___y_2691_;
v___y_2668_ = v___y_2692_;
v___y_2669_ = v___y_2693_;
v___y_2670_ = v___y_2694_;
v___y_2671_ = v___y_2695_;
v___y_2672_ = v___y_2696_;
v___y_2673_ = v___y_2697_;
v___y_2674_ = v___y_2699_;
v___y_2675_ = v___y_2698_;
v___y_2676_ = v___y_2700_;
v___y_2677_ = v___y_2701_;
v___y_2678_ = v___y_2702_;
v___y_2679_ = v___y_2703_;
v___y_2680_ = v___y_2705_;
v___y_2681_ = v___y_2704_;
goto v___jp_2666_;
}
else
{
lean_dec(v___y_2698_);
lean_del_object(v___x_2629_);
lean_dec(v_c_x3f_2489_);
v___y_2648_ = v___y_2691_;
v___y_2649_ = v___y_2692_;
v___y_2650_ = v___y_2693_;
v___y_2651_ = v___y_2694_;
v___y_2652_ = v___y_2695_;
v___y_2653_ = v___y_2696_;
v___y_2654_ = v___y_2697_;
v___y_2655_ = v___y_2699_;
v___y_2656_ = v___y_2700_;
v___y_2657_ = v___y_2701_;
v___y_2658_ = v___y_2702_;
v___y_2659_ = v___y_2703_;
v___y_2660_ = v___y_2705_;
v___y_2661_ = v___y_2704_;
goto v___jp_2647_;
}
}
v___jp_2708_:
{
lean_object* v___x_2725_; uint8_t v___x_2726_; 
v___x_2725_ = lean_unsigned_to_nat(1u);
v___x_2726_ = lean_nat_dec_eq(v___y_2716_, v___x_2725_);
if (v___x_2726_ == 0)
{
v___y_2667_ = v___y_2709_;
v___y_2668_ = v___y_2710_;
v___y_2669_ = v___y_2711_;
v___y_2670_ = v___y_2712_;
v___y_2671_ = v___y_2713_;
v___y_2672_ = v___y_2714_;
v___y_2673_ = v___y_2715_;
v___y_2674_ = v___y_2716_;
v___y_2675_ = v___y_2717_;
v___y_2676_ = v___y_2718_;
v___y_2677_ = v___y_2719_;
v___y_2678_ = v___y_2720_;
v___y_2679_ = v___y_2721_;
v___y_2680_ = v___y_2723_;
v___y_2681_ = v___y_2722_;
goto v___jp_2666_;
}
else
{
if (v___y_2715_ == 0)
{
v___y_2691_ = v___y_2709_;
v___y_2692_ = v___y_2710_;
v___y_2693_ = v___y_2711_;
v___y_2694_ = v___y_2712_;
v___y_2695_ = v___y_2713_;
v___y_2696_ = v___y_2714_;
v___y_2697_ = v___y_2715_;
v___y_2698_ = v___y_2717_;
v___y_2699_ = v___y_2716_;
v___y_2700_ = v___y_2718_;
v___y_2701_ = v___y_2719_;
v___y_2702_ = v___y_2720_;
v___y_2703_ = v___y_2721_;
v___y_2704_ = v___y_2722_;
v___y_2705_ = v___y_2723_;
goto v___jp_2690_;
}
else
{
if (v___y_2724_ == 0)
{
v___y_2667_ = v___y_2709_;
v___y_2668_ = v___y_2710_;
v___y_2669_ = v___y_2711_;
v___y_2670_ = v___y_2712_;
v___y_2671_ = v___y_2713_;
v___y_2672_ = v___y_2714_;
v___y_2673_ = v___y_2715_;
v___y_2674_ = v___y_2716_;
v___y_2675_ = v___y_2717_;
v___y_2676_ = v___y_2718_;
v___y_2677_ = v___y_2719_;
v___y_2678_ = v___y_2720_;
v___y_2679_ = v___y_2721_;
v___y_2680_ = v___y_2723_;
v___y_2681_ = v___y_2722_;
goto v___jp_2666_;
}
else
{
v___y_2691_ = v___y_2709_;
v___y_2692_ = v___y_2710_;
v___y_2693_ = v___y_2711_;
v___y_2694_ = v___y_2712_;
v___y_2695_ = v___y_2713_;
v___y_2696_ = v___y_2714_;
v___y_2697_ = v___y_2715_;
v___y_2698_ = v___y_2717_;
v___y_2699_ = v___y_2716_;
v___y_2700_ = v___y_2718_;
v___y_2701_ = v___y_2719_;
v___y_2702_ = v___y_2720_;
v___y_2703_ = v___y_2721_;
v___y_2704_ = v___y_2722_;
v___y_2705_ = v___y_2723_;
goto v___jp_2690_;
}
}
}
}
}
}
else
{
lean_object* v___x_2502_; lean_object* v_toGoalState_2503_; lean_object* v_split_2504_; lean_object* v_mvarId_2505_; lean_object* v___x_2507_; uint8_t v_isShared_2508_; uint8_t v_isSharedCheck_2624_; 
lean_dec_ref(v_isCongrToPrevSplit_2487_);
v___x_2502_ = lean_st_ref_take(v_a_2491_);
v_toGoalState_2503_ = lean_ctor_get(v___x_2502_, 0);
lean_inc_ref(v_toGoalState_2503_);
v_split_2504_ = lean_ctor_get(v_toGoalState_2503_, 16);
lean_inc_ref(v_split_2504_);
v_mvarId_2505_ = lean_ctor_get(v___x_2502_, 1);
v_isSharedCheck_2624_ = !lean_is_exclusive(v___x_2502_);
if (v_isSharedCheck_2624_ == 0)
{
lean_object* v_unused_2625_; 
v_unused_2625_ = lean_ctor_get(v___x_2502_, 0);
lean_dec(v_unused_2625_);
v___x_2507_ = v___x_2502_;
v_isShared_2508_ = v_isSharedCheck_2624_;
goto v_resetjp_2506_;
}
else
{
lean_inc(v_mvarId_2505_);
lean_dec(v___x_2502_);
v___x_2507_ = lean_box(0);
v_isShared_2508_ = v_isSharedCheck_2624_;
goto v_resetjp_2506_;
}
v_resetjp_2506_:
{
lean_object* v_nextDeclIdx_2509_; lean_object* v_enodeMap_2510_; lean_object* v_exprs_2511_; lean_object* v_parents_2512_; lean_object* v_congrTable_2513_; lean_object* v_appMap_2514_; lean_object* v_indicesFound_2515_; lean_object* v_toProcess_2516_; lean_object* v_internalizing_2517_; uint8_t v_inconsistent_2518_; lean_object* v_nextIdx_2519_; lean_object* v_newRawFacts_2520_; lean_object* v_facts_2521_; lean_object* v_extThms_2522_; lean_object* v_numExtInstances_2523_; lean_object* v_ematch_2524_; lean_object* v_inj_2525_; lean_object* v_clean_2526_; lean_object* v_sstates_2527_; lean_object* v_goalStack_2528_; uint64_t v_introBase_2529_; lean_object* v_numIntros_2530_; lean_object* v_relevance_2531_; lean_object* v___x_2533_; uint8_t v_isShared_2534_; uint8_t v_isSharedCheck_2622_; 
v_nextDeclIdx_2509_ = lean_ctor_get(v_toGoalState_2503_, 0);
v_enodeMap_2510_ = lean_ctor_get(v_toGoalState_2503_, 1);
v_exprs_2511_ = lean_ctor_get(v_toGoalState_2503_, 2);
v_parents_2512_ = lean_ctor_get(v_toGoalState_2503_, 3);
v_congrTable_2513_ = lean_ctor_get(v_toGoalState_2503_, 4);
v_appMap_2514_ = lean_ctor_get(v_toGoalState_2503_, 5);
v_indicesFound_2515_ = lean_ctor_get(v_toGoalState_2503_, 6);
v_toProcess_2516_ = lean_ctor_get(v_toGoalState_2503_, 7);
v_internalizing_2517_ = lean_ctor_get(v_toGoalState_2503_, 8);
v_inconsistent_2518_ = lean_ctor_get_uint8(v_toGoalState_2503_, sizeof(void*)*22 + 8);
v_nextIdx_2519_ = lean_ctor_get(v_toGoalState_2503_, 9);
v_newRawFacts_2520_ = lean_ctor_get(v_toGoalState_2503_, 10);
v_facts_2521_ = lean_ctor_get(v_toGoalState_2503_, 11);
v_extThms_2522_ = lean_ctor_get(v_toGoalState_2503_, 12);
v_numExtInstances_2523_ = lean_ctor_get(v_toGoalState_2503_, 13);
v_ematch_2524_ = lean_ctor_get(v_toGoalState_2503_, 14);
v_inj_2525_ = lean_ctor_get(v_toGoalState_2503_, 15);
v_clean_2526_ = lean_ctor_get(v_toGoalState_2503_, 17);
v_sstates_2527_ = lean_ctor_get(v_toGoalState_2503_, 18);
v_goalStack_2528_ = lean_ctor_get(v_toGoalState_2503_, 19);
v_introBase_2529_ = lean_ctor_get_uint64(v_toGoalState_2503_, sizeof(void*)*22);
v_numIntros_2530_ = lean_ctor_get(v_toGoalState_2503_, 20);
v_relevance_2531_ = lean_ctor_get(v_toGoalState_2503_, 21);
v_isSharedCheck_2622_ = !lean_is_exclusive(v_toGoalState_2503_);
if (v_isSharedCheck_2622_ == 0)
{
lean_object* v_unused_2623_; 
v_unused_2623_ = lean_ctor_get(v_toGoalState_2503_, 16);
lean_dec(v_unused_2623_);
v___x_2533_ = v_toGoalState_2503_;
v_isShared_2534_ = v_isSharedCheck_2622_;
goto v_resetjp_2532_;
}
else
{
lean_inc(v_relevance_2531_);
lean_inc(v_numIntros_2530_);
lean_inc(v_goalStack_2528_);
lean_inc(v_sstates_2527_);
lean_inc(v_clean_2526_);
lean_inc(v_inj_2525_);
lean_inc(v_ematch_2524_);
lean_inc(v_numExtInstances_2523_);
lean_inc(v_extThms_2522_);
lean_inc(v_facts_2521_);
lean_inc(v_newRawFacts_2520_);
lean_inc(v_nextIdx_2519_);
lean_inc(v_internalizing_2517_);
lean_inc(v_toProcess_2516_);
lean_inc(v_indicesFound_2515_);
lean_inc(v_appMap_2514_);
lean_inc(v_congrTable_2513_);
lean_inc(v_parents_2512_);
lean_inc(v_exprs_2511_);
lean_inc(v_enodeMap_2510_);
lean_inc(v_nextDeclIdx_2509_);
lean_dec(v_toGoalState_2503_);
v___x_2533_ = lean_box(0);
v_isShared_2534_ = v_isSharedCheck_2622_;
goto v_resetjp_2532_;
}
v_resetjp_2532_:
{
lean_object* v_added_2535_; lean_object* v_resolved_2536_; lean_object* v_trace_2537_; lean_object* v_lookaheads_2538_; lean_object* v_argPosMap_2539_; lean_object* v_argsAt_2540_; lean_object* v___x_2542_; uint8_t v_isShared_2543_; uint8_t v_isSharedCheck_2620_; 
v_added_2535_ = lean_ctor_get(v_split_2504_, 1);
v_resolved_2536_ = lean_ctor_get(v_split_2504_, 2);
v_trace_2537_ = lean_ctor_get(v_split_2504_, 3);
v_lookaheads_2538_ = lean_ctor_get(v_split_2504_, 4);
v_argPosMap_2539_ = lean_ctor_get(v_split_2504_, 5);
v_argsAt_2540_ = lean_ctor_get(v_split_2504_, 6);
v_isSharedCheck_2620_ = !lean_is_exclusive(v_split_2504_);
if (v_isSharedCheck_2620_ == 0)
{
lean_object* v_unused_2621_; 
v_unused_2621_ = lean_ctor_get(v_split_2504_, 0);
lean_dec(v_unused_2621_);
v___x_2542_ = v_split_2504_;
v_isShared_2543_ = v_isSharedCheck_2620_;
goto v_resetjp_2541_;
}
else
{
lean_inc(v_argsAt_2540_);
lean_inc(v_argPosMap_2539_);
lean_inc(v_lookaheads_2538_);
lean_inc(v_trace_2537_);
lean_inc(v_resolved_2536_);
lean_inc(v_added_2535_);
lean_dec(v_split_2504_);
v___x_2542_ = lean_box(0);
v_isShared_2543_ = v_isSharedCheck_2620_;
goto v_resetjp_2541_;
}
v_resetjp_2541_:
{
lean_object* v___x_2544_; lean_object* v___x_2546_; 
v___x_2544_ = l_List_reverse___redArg(v_cs_x27_2490_);
if (v_isShared_2543_ == 0)
{
lean_ctor_set(v___x_2542_, 0, v___x_2544_);
v___x_2546_ = v___x_2542_;
goto v_reusejp_2545_;
}
else
{
lean_object* v_reuseFailAlloc_2619_; 
v_reuseFailAlloc_2619_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_2619_, 0, v___x_2544_);
lean_ctor_set(v_reuseFailAlloc_2619_, 1, v_added_2535_);
lean_ctor_set(v_reuseFailAlloc_2619_, 2, v_resolved_2536_);
lean_ctor_set(v_reuseFailAlloc_2619_, 3, v_trace_2537_);
lean_ctor_set(v_reuseFailAlloc_2619_, 4, v_lookaheads_2538_);
lean_ctor_set(v_reuseFailAlloc_2619_, 5, v_argPosMap_2539_);
lean_ctor_set(v_reuseFailAlloc_2619_, 6, v_argsAt_2540_);
v___x_2546_ = v_reuseFailAlloc_2619_;
goto v_reusejp_2545_;
}
v_reusejp_2545_:
{
lean_object* v___x_2548_; 
if (v_isShared_2534_ == 0)
{
lean_ctor_set(v___x_2533_, 16, v___x_2546_);
v___x_2548_ = v___x_2533_;
goto v_reusejp_2547_;
}
else
{
lean_object* v_reuseFailAlloc_2618_; 
v_reuseFailAlloc_2618_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_2618_, 0, v_nextDeclIdx_2509_);
lean_ctor_set(v_reuseFailAlloc_2618_, 1, v_enodeMap_2510_);
lean_ctor_set(v_reuseFailAlloc_2618_, 2, v_exprs_2511_);
lean_ctor_set(v_reuseFailAlloc_2618_, 3, v_parents_2512_);
lean_ctor_set(v_reuseFailAlloc_2618_, 4, v_congrTable_2513_);
lean_ctor_set(v_reuseFailAlloc_2618_, 5, v_appMap_2514_);
lean_ctor_set(v_reuseFailAlloc_2618_, 6, v_indicesFound_2515_);
lean_ctor_set(v_reuseFailAlloc_2618_, 7, v_toProcess_2516_);
lean_ctor_set(v_reuseFailAlloc_2618_, 8, v_internalizing_2517_);
lean_ctor_set(v_reuseFailAlloc_2618_, 9, v_nextIdx_2519_);
lean_ctor_set(v_reuseFailAlloc_2618_, 10, v_newRawFacts_2520_);
lean_ctor_set(v_reuseFailAlloc_2618_, 11, v_facts_2521_);
lean_ctor_set(v_reuseFailAlloc_2618_, 12, v_extThms_2522_);
lean_ctor_set(v_reuseFailAlloc_2618_, 13, v_numExtInstances_2523_);
lean_ctor_set(v_reuseFailAlloc_2618_, 14, v_ematch_2524_);
lean_ctor_set(v_reuseFailAlloc_2618_, 15, v_inj_2525_);
lean_ctor_set(v_reuseFailAlloc_2618_, 16, v___x_2546_);
lean_ctor_set(v_reuseFailAlloc_2618_, 17, v_clean_2526_);
lean_ctor_set(v_reuseFailAlloc_2618_, 18, v_sstates_2527_);
lean_ctor_set(v_reuseFailAlloc_2618_, 19, v_goalStack_2528_);
lean_ctor_set(v_reuseFailAlloc_2618_, 20, v_numIntros_2530_);
lean_ctor_set(v_reuseFailAlloc_2618_, 21, v_relevance_2531_);
lean_ctor_set_uint8(v_reuseFailAlloc_2618_, sizeof(void*)*22 + 8, v_inconsistent_2518_);
lean_ctor_set_uint64(v_reuseFailAlloc_2618_, sizeof(void*)*22, v_introBase_2529_);
v___x_2548_ = v_reuseFailAlloc_2618_;
goto v_reusejp_2547_;
}
v_reusejp_2547_:
{
lean_object* v___x_2550_; 
if (v_isShared_2508_ == 0)
{
lean_ctor_set(v___x_2507_, 0, v___x_2548_);
v___x_2550_ = v___x_2507_;
goto v_reusejp_2549_;
}
else
{
lean_object* v_reuseFailAlloc_2617_; 
v_reuseFailAlloc_2617_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2617_, 0, v___x_2548_);
lean_ctor_set(v_reuseFailAlloc_2617_, 1, v_mvarId_2505_);
v___x_2550_ = v_reuseFailAlloc_2617_;
goto v_reusejp_2549_;
}
v_reusejp_2549_:
{
lean_object* v___x_2551_; 
v___x_2551_ = lean_st_ref_put(v_a_2491_, v___x_2550_);
if (lean_obj_tag(v_c_x3f_2489_) == 1)
{
lean_object* v___x_2552_; lean_object* v_toGoalState_2553_; lean_object* v_ematch_2554_; lean_object* v_mvarId_2555_; lean_object* v___x_2557_; uint8_t v_isShared_2558_; uint8_t v_isSharedCheck_2614_; 
v___x_2552_ = lean_st_ref_take(v_a_2491_);
v_toGoalState_2553_ = lean_ctor_get(v___x_2552_, 0);
lean_inc_ref(v_toGoalState_2553_);
v_ematch_2554_ = lean_ctor_get(v_toGoalState_2553_, 14);
lean_inc_ref(v_ematch_2554_);
v_mvarId_2555_ = lean_ctor_get(v___x_2552_, 1);
v_isSharedCheck_2614_ = !lean_is_exclusive(v___x_2552_);
if (v_isSharedCheck_2614_ == 0)
{
lean_object* v_unused_2615_; 
v_unused_2615_ = lean_ctor_get(v___x_2552_, 0);
lean_dec(v_unused_2615_);
v___x_2557_ = v___x_2552_;
v_isShared_2558_ = v_isSharedCheck_2614_;
goto v_resetjp_2556_;
}
else
{
lean_inc(v_mvarId_2555_);
lean_dec(v___x_2552_);
v___x_2557_ = lean_box(0);
v_isShared_2558_ = v_isSharedCheck_2614_;
goto v_resetjp_2556_;
}
v_resetjp_2556_:
{
lean_object* v_nextDeclIdx_2559_; lean_object* v_enodeMap_2560_; lean_object* v_exprs_2561_; lean_object* v_parents_2562_; lean_object* v_congrTable_2563_; lean_object* v_appMap_2564_; lean_object* v_indicesFound_2565_; lean_object* v_toProcess_2566_; lean_object* v_internalizing_2567_; uint8_t v_inconsistent_2568_; lean_object* v_nextIdx_2569_; lean_object* v_newRawFacts_2570_; lean_object* v_facts_2571_; lean_object* v_extThms_2572_; lean_object* v_numExtInstances_2573_; lean_object* v_inj_2574_; lean_object* v_split_2575_; lean_object* v_clean_2576_; lean_object* v_sstates_2577_; lean_object* v_goalStack_2578_; uint64_t v_introBase_2579_; lean_object* v_numIntros_2580_; lean_object* v_relevance_2581_; lean_object* v___x_2583_; uint8_t v_isShared_2584_; uint8_t v_isSharedCheck_2612_; 
v_nextDeclIdx_2559_ = lean_ctor_get(v_toGoalState_2553_, 0);
v_enodeMap_2560_ = lean_ctor_get(v_toGoalState_2553_, 1);
v_exprs_2561_ = lean_ctor_get(v_toGoalState_2553_, 2);
v_parents_2562_ = lean_ctor_get(v_toGoalState_2553_, 3);
v_congrTable_2563_ = lean_ctor_get(v_toGoalState_2553_, 4);
v_appMap_2564_ = lean_ctor_get(v_toGoalState_2553_, 5);
v_indicesFound_2565_ = lean_ctor_get(v_toGoalState_2553_, 6);
v_toProcess_2566_ = lean_ctor_get(v_toGoalState_2553_, 7);
v_internalizing_2567_ = lean_ctor_get(v_toGoalState_2553_, 8);
v_inconsistent_2568_ = lean_ctor_get_uint8(v_toGoalState_2553_, sizeof(void*)*22 + 8);
v_nextIdx_2569_ = lean_ctor_get(v_toGoalState_2553_, 9);
v_newRawFacts_2570_ = lean_ctor_get(v_toGoalState_2553_, 10);
v_facts_2571_ = lean_ctor_get(v_toGoalState_2553_, 11);
v_extThms_2572_ = lean_ctor_get(v_toGoalState_2553_, 12);
v_numExtInstances_2573_ = lean_ctor_get(v_toGoalState_2553_, 13);
v_inj_2574_ = lean_ctor_get(v_toGoalState_2553_, 15);
v_split_2575_ = lean_ctor_get(v_toGoalState_2553_, 16);
v_clean_2576_ = lean_ctor_get(v_toGoalState_2553_, 17);
v_sstates_2577_ = lean_ctor_get(v_toGoalState_2553_, 18);
v_goalStack_2578_ = lean_ctor_get(v_toGoalState_2553_, 19);
v_introBase_2579_ = lean_ctor_get_uint64(v_toGoalState_2553_, sizeof(void*)*22);
v_numIntros_2580_ = lean_ctor_get(v_toGoalState_2553_, 20);
v_relevance_2581_ = lean_ctor_get(v_toGoalState_2553_, 21);
v_isSharedCheck_2612_ = !lean_is_exclusive(v_toGoalState_2553_);
if (v_isSharedCheck_2612_ == 0)
{
lean_object* v_unused_2613_; 
v_unused_2613_ = lean_ctor_get(v_toGoalState_2553_, 14);
lean_dec(v_unused_2613_);
v___x_2583_ = v_toGoalState_2553_;
v_isShared_2584_ = v_isSharedCheck_2612_;
goto v_resetjp_2582_;
}
else
{
lean_inc(v_relevance_2581_);
lean_inc(v_numIntros_2580_);
lean_inc(v_goalStack_2578_);
lean_inc(v_sstates_2577_);
lean_inc(v_clean_2576_);
lean_inc(v_split_2575_);
lean_inc(v_inj_2574_);
lean_inc(v_numExtInstances_2573_);
lean_inc(v_extThms_2572_);
lean_inc(v_facts_2571_);
lean_inc(v_newRawFacts_2570_);
lean_inc(v_nextIdx_2569_);
lean_inc(v_internalizing_2567_);
lean_inc(v_toProcess_2566_);
lean_inc(v_indicesFound_2565_);
lean_inc(v_appMap_2564_);
lean_inc(v_congrTable_2563_);
lean_inc(v_parents_2562_);
lean_inc(v_exprs_2561_);
lean_inc(v_enodeMap_2560_);
lean_inc(v_nextDeclIdx_2559_);
lean_dec(v_toGoalState_2553_);
v___x_2583_ = lean_box(0);
v_isShared_2584_ = v_isSharedCheck_2612_;
goto v_resetjp_2582_;
}
v_resetjp_2582_:
{
lean_object* v_thmMap_2585_; lean_object* v_gmt_2586_; lean_object* v_thms_2587_; lean_object* v_newThms_2588_; lean_object* v_numInstances_2589_; lean_object* v_numDelayedInstances_2590_; lean_object* v_preInstances_2591_; lean_object* v_nextThmIdx_2592_; lean_object* v_matchEqNames_2593_; lean_object* v_delayedThmInsts_2594_; lean_object* v___x_2596_; uint8_t v_isShared_2597_; uint8_t v_isSharedCheck_2610_; 
v_thmMap_2585_ = lean_ctor_get(v_ematch_2554_, 0);
v_gmt_2586_ = lean_ctor_get(v_ematch_2554_, 1);
v_thms_2587_ = lean_ctor_get(v_ematch_2554_, 2);
v_newThms_2588_ = lean_ctor_get(v_ematch_2554_, 3);
v_numInstances_2589_ = lean_ctor_get(v_ematch_2554_, 4);
v_numDelayedInstances_2590_ = lean_ctor_get(v_ematch_2554_, 5);
v_preInstances_2591_ = lean_ctor_get(v_ematch_2554_, 7);
v_nextThmIdx_2592_ = lean_ctor_get(v_ematch_2554_, 8);
v_matchEqNames_2593_ = lean_ctor_get(v_ematch_2554_, 9);
v_delayedThmInsts_2594_ = lean_ctor_get(v_ematch_2554_, 10);
v_isSharedCheck_2610_ = !lean_is_exclusive(v_ematch_2554_);
if (v_isSharedCheck_2610_ == 0)
{
lean_object* v_unused_2611_; 
v_unused_2611_ = lean_ctor_get(v_ematch_2554_, 6);
lean_dec(v_unused_2611_);
v___x_2596_ = v_ematch_2554_;
v_isShared_2597_ = v_isSharedCheck_2610_;
goto v_resetjp_2595_;
}
else
{
lean_inc(v_delayedThmInsts_2594_);
lean_inc(v_matchEqNames_2593_);
lean_inc(v_nextThmIdx_2592_);
lean_inc(v_preInstances_2591_);
lean_inc(v_numDelayedInstances_2590_);
lean_inc(v_numInstances_2589_);
lean_inc(v_newThms_2588_);
lean_inc(v_thms_2587_);
lean_inc(v_gmt_2586_);
lean_inc(v_thmMap_2585_);
lean_dec(v_ematch_2554_);
v___x_2596_ = lean_box(0);
v_isShared_2597_ = v_isSharedCheck_2610_;
goto v_resetjp_2595_;
}
v_resetjp_2595_:
{
lean_object* v___x_2598_; lean_object* v___x_2600_; 
v___x_2598_ = lean_unsigned_to_nat(0u);
if (v_isShared_2597_ == 0)
{
lean_ctor_set(v___x_2596_, 6, v___x_2598_);
v___x_2600_ = v___x_2596_;
goto v_reusejp_2599_;
}
else
{
lean_object* v_reuseFailAlloc_2609_; 
v_reuseFailAlloc_2609_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_2609_, 0, v_thmMap_2585_);
lean_ctor_set(v_reuseFailAlloc_2609_, 1, v_gmt_2586_);
lean_ctor_set(v_reuseFailAlloc_2609_, 2, v_thms_2587_);
lean_ctor_set(v_reuseFailAlloc_2609_, 3, v_newThms_2588_);
lean_ctor_set(v_reuseFailAlloc_2609_, 4, v_numInstances_2589_);
lean_ctor_set(v_reuseFailAlloc_2609_, 5, v_numDelayedInstances_2590_);
lean_ctor_set(v_reuseFailAlloc_2609_, 6, v___x_2598_);
lean_ctor_set(v_reuseFailAlloc_2609_, 7, v_preInstances_2591_);
lean_ctor_set(v_reuseFailAlloc_2609_, 8, v_nextThmIdx_2592_);
lean_ctor_set(v_reuseFailAlloc_2609_, 9, v_matchEqNames_2593_);
lean_ctor_set(v_reuseFailAlloc_2609_, 10, v_delayedThmInsts_2594_);
v___x_2600_ = v_reuseFailAlloc_2609_;
goto v_reusejp_2599_;
}
v_reusejp_2599_:
{
lean_object* v___x_2602_; 
if (v_isShared_2584_ == 0)
{
lean_ctor_set(v___x_2583_, 14, v___x_2600_);
v___x_2602_ = v___x_2583_;
goto v_reusejp_2601_;
}
else
{
lean_object* v_reuseFailAlloc_2608_; 
v_reuseFailAlloc_2608_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_2608_, 0, v_nextDeclIdx_2559_);
lean_ctor_set(v_reuseFailAlloc_2608_, 1, v_enodeMap_2560_);
lean_ctor_set(v_reuseFailAlloc_2608_, 2, v_exprs_2561_);
lean_ctor_set(v_reuseFailAlloc_2608_, 3, v_parents_2562_);
lean_ctor_set(v_reuseFailAlloc_2608_, 4, v_congrTable_2563_);
lean_ctor_set(v_reuseFailAlloc_2608_, 5, v_appMap_2564_);
lean_ctor_set(v_reuseFailAlloc_2608_, 6, v_indicesFound_2565_);
lean_ctor_set(v_reuseFailAlloc_2608_, 7, v_toProcess_2566_);
lean_ctor_set(v_reuseFailAlloc_2608_, 8, v_internalizing_2567_);
lean_ctor_set(v_reuseFailAlloc_2608_, 9, v_nextIdx_2569_);
lean_ctor_set(v_reuseFailAlloc_2608_, 10, v_newRawFacts_2570_);
lean_ctor_set(v_reuseFailAlloc_2608_, 11, v_facts_2571_);
lean_ctor_set(v_reuseFailAlloc_2608_, 12, v_extThms_2572_);
lean_ctor_set(v_reuseFailAlloc_2608_, 13, v_numExtInstances_2573_);
lean_ctor_set(v_reuseFailAlloc_2608_, 14, v___x_2600_);
lean_ctor_set(v_reuseFailAlloc_2608_, 15, v_inj_2574_);
lean_ctor_set(v_reuseFailAlloc_2608_, 16, v_split_2575_);
lean_ctor_set(v_reuseFailAlloc_2608_, 17, v_clean_2576_);
lean_ctor_set(v_reuseFailAlloc_2608_, 18, v_sstates_2577_);
lean_ctor_set(v_reuseFailAlloc_2608_, 19, v_goalStack_2578_);
lean_ctor_set(v_reuseFailAlloc_2608_, 20, v_numIntros_2580_);
lean_ctor_set(v_reuseFailAlloc_2608_, 21, v_relevance_2581_);
lean_ctor_set_uint8(v_reuseFailAlloc_2608_, sizeof(void*)*22 + 8, v_inconsistent_2568_);
lean_ctor_set_uint64(v_reuseFailAlloc_2608_, sizeof(void*)*22, v_introBase_2579_);
v___x_2602_ = v_reuseFailAlloc_2608_;
goto v_reusejp_2601_;
}
v_reusejp_2601_:
{
lean_object* v___x_2604_; 
if (v_isShared_2558_ == 0)
{
lean_ctor_set(v___x_2557_, 0, v___x_2602_);
v___x_2604_ = v___x_2557_;
goto v_reusejp_2603_;
}
else
{
lean_object* v_reuseFailAlloc_2607_; 
v_reuseFailAlloc_2607_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2607_, 0, v___x_2602_);
lean_ctor_set(v_reuseFailAlloc_2607_, 1, v_mvarId_2555_);
v___x_2604_ = v_reuseFailAlloc_2607_;
goto v_reusejp_2603_;
}
v_reusejp_2603_:
{
lean_object* v___x_2605_; uint8_t v_tag_2606_; 
v___x_2605_ = lean_st_ref_put(v_a_2491_, v___x_2604_);
v_tag_2606_ = 0;
struct lean_results_1 _res = {v_c_x3f_2489_, v_tag_2606_};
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
uint8_t v_tag_2616_; 
v_tag_2616_ = 0;
struct lean_results_1 _res = {v_c_x3f_2489_, v_tag_2616_};
return _res;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go___boxed(lean_object* v_isCongrToPrevSplit_2808_, lean_object* v_cs_2809_, lean_object* v_c_x3f_2810_, lean_object* v_cs_x27_2811_, lean_object* v_a_2812_, lean_object* v_a_2813_, lean_object* v_a_2814_, lean_object* v_a_2815_, lean_object* v_a_2816_, lean_object* v_a_2817_, lean_object* v_a_2818_, lean_object* v_a_2819_, lean_object* v_a_2820_, lean_object* v_a_2821_, lean_object* v_a_2822_){
_start:
{
lean_object* v_res_2823_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go(v_isCongrToPrevSplit_2808_, v_cs_2809_, v_c_x3f_2810_, v_cs_x27_2811_, v_a_2812_, v_a_2813_, v_a_2814_, v_a_2815_, v_a_2816_, v_a_2817_, v_a_2818_, v_a_2819_, v_a_2820_, v_a_2821_);
v_res_2823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2823_, 0, _res.v0);
}
lean_dec(v_a_2821_);
lean_dec_ref(v_a_2820_);
lean_dec(v_a_2819_);
lean_dec_ref(v_a_2818_);
lean_dec(v_a_2817_);
lean_dec_ref(v_a_2816_);
lean_dec(v_a_2815_);
lean_dec_ref(v_a_2814_);
lean_dec(v_a_2813_);
lean_dec(v_a_2812_);
return v_res_2823_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f(lean_object* v_a_2824_, lean_object* v_a_2825_, lean_object* v_a_2826_, lean_object* v_a_2827_, lean_object* v_a_2828_, lean_object* v_a_2829_, lean_object* v_a_2830_, lean_object* v_a_2831_, lean_object* v_a_2832_, lean_object* v_a_2833_){
_start:
{
lean_object* v___y_2835_; uint8_t v___y_2836_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInconsistent___redArg(v_a_2824_);
v___y_2835_ = _res.v0;
v___y_2836_ = _res.v1;
}
if (v___y_2836_ == 0)
{
uint8_t v___x_2837_; 
v___x_2837_ = lean_unbox(v___y_2835_);
lean_dec(v___y_2835_);
if (v___x_2837_ == 0)
{
lean_object* v___y_2838_; uint8_t v___y_2839_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkMaxCaseSplit___redArg(v_a_2826_, v_a_2827_);
v___y_2838_ = _res.v0;
v___y_2839_ = _res.v1;
}
if (v___y_2839_ == 0)
{
uint8_t v___x_2840_; 
v___x_2840_ = lean_unbox(v___y_2838_);
lean_dec(v___y_2838_);
if (v___x_2840_ == 0)
{
lean_object* v___y_2841_; uint8_t v___y_2842_; lean_object* v___x_2843_; lean_object* v_toGoalState_2844_; lean_object* v_split_2845_; lean_object* v_candidates_2846_; lean_object* v___x_2847_; lean_object* v___x_2848_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkIsCongrToPrevSplit___redArg(v_a_2824_);
v___y_2841_ = _res.v0;
v___y_2842_ = _res.v1;
}
v___x_2843_ = lean_st_ref_get(v_a_2824_);
v_toGoalState_2844_ = lean_ctor_get(v___x_2843_, 0);
lean_inc_ref(v_toGoalState_2844_);
lean_dec(v___x_2843_);
v_split_2845_ = lean_ctor_get(v_toGoalState_2844_, 16);
lean_inc_ref(v_split_2845_);
lean_dec_ref(v_toGoalState_2844_);
v_candidates_2846_ = lean_ctor_get(v_split_2845_, 0);
lean_inc(v_candidates_2846_);
lean_dec_ref(v_split_2845_);
v___x_2847_ = lean_box(0);
v___x_2848_ = lean_box(0);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f_go(v___y_2841_, v_candidates_2846_, v___x_2847_, v___x_2848_, v_a_2824_, v_a_2825_, v_a_2826_, v_a_2827_, v_a_2828_, v_a_2829_, v_a_2830_, v_a_2831_, v_a_2832_, v_a_2833_);
}
else
{
lean_object* v___x_2851_; uint8_t v_tag_2852_; 
v___x_2851_ = lean_box(0);
v_tag_2852_ = 0;
struct lean_results_1 _res = {v___x_2851_, v_tag_2852_};
return _res;
}
}
else
{
uint8_t v_tag_2853_; 
v_tag_2853_ = 1;
struct lean_results_1 _res = {v___y_2838_, v_tag_2853_};
return _res;
}
}
else
{
lean_object* v___x_2854_; uint8_t v_tag_2855_; 
v___x_2854_ = lean_box(0);
v_tag_2855_ = 0;
struct lean_results_1 _res = {v___x_2854_, v_tag_2855_};
return _res;
}
}
else
{
uint8_t v_tag_2856_; 
v_tag_2856_ = 1;
struct lean_results_1 _res = {v___y_2835_, v_tag_2856_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f___boxed(lean_object* v_a_2857_, lean_object* v_a_2858_, lean_object* v_a_2859_, lean_object* v_a_2860_, lean_object* v_a_2861_, lean_object* v_a_2862_, lean_object* v_a_2863_, lean_object* v_a_2864_, lean_object* v_a_2865_, lean_object* v_a_2866_, lean_object* v_a_2867_){
_start:
{
lean_object* v_res_2868_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f(v_a_2857_, v_a_2858_, v_a_2859_, v_a_2860_, v_a_2861_, v_a_2862_, v_a_2863_, v_a_2864_, v_a_2865_, v_a_2866_);
v_res_2868_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2868_, 0, _res.v0);
}
lean_dec(v_a_2866_);
lean_dec_ref(v_a_2865_);
lean_dec(v_a_2864_);
lean_dec_ref(v_a_2863_);
lean_dec(v_a_2862_);
lean_dec_ref(v_a_2861_);
lean_dec(v_a_2860_);
lean_dec_ref(v_a_2859_);
lean_dec(v_a_2858_);
lean_dec(v_a_2857_);
return v_res_2868_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__4(void){
_start:
{
lean_object* v___x_2876_; lean_object* v___x_2877_; lean_object* v___x_2878_; 
v___x_2876_ = lean_box(0);
v___x_2877_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__3));
v___x_2878_ = l_Lean_mkConst(v___x_2877_, v___x_2876_);
return v___x_2878_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM(lean_object* v_c_2879_){
_start:
{
lean_object* v___x_2880_; lean_object* v___x_2881_; 
v___x_2880_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__4, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__4_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM___closed__4);
v___x_2881_ = l_Lean_Expr_app___override(v___x_2880_, v_c_2879_);
return v___x_2881_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__2(void){
_start:
{
lean_object* v___x_2887_; lean_object* v___x_2888_; lean_object* v___x_2889_; 
v___x_2887_ = lean_box(0);
v___x_2888_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__1));
v___x_2889_ = l_Lean_mkConst(v___x_2888_, v___x_2887_);
return v___x_2889_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__5(void){
_start:
{
lean_object* v___x_2895_; lean_object* v___x_2896_; lean_object* v___x_2897_; 
v___x_2895_ = lean_box(0);
v___x_2896_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__4));
v___x_2897_ = l_Lean_mkConst(v___x_2896_, v___x_2895_);
return v___x_2897_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__8(void){
_start:
{
lean_object* v___x_2903_; lean_object* v___x_2904_; lean_object* v___x_2905_; 
v___x_2903_ = lean_box(0);
v___x_2904_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__7));
v___x_2905_ = l_Lean_mkConst(v___x_2904_, v___x_2903_);
return v___x_2905_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor(lean_object* v_c_2906_, lean_object* v_a_2907_, lean_object* v_a_2908_, lean_object* v_a_2909_, lean_object* v_a_2910_, lean_object* v_a_2911_, lean_object* v_a_2912_, lean_object* v_a_2913_, lean_object* v_a_2914_, lean_object* v_a_2915_, lean_object* v_a_2916_){
_start:
{
lean_object* v___y_2927_; lean_object* v___y_2928_; lean_object* v___y_2929_; lean_object* v___y_2930_; lean_object* v___y_2931_; lean_object* v___y_2932_; lean_object* v___y_2933_; lean_object* v___y_2934_; lean_object* v___y_2935_; lean_object* v___y_2936_; lean_object* v___y_2948_; uint8_t v___y_2949_; 
lean_inc_ref(v_c_2906_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_c_2906_, v_a_2914_);
v___y_2948_ = _res.v0;
v___y_2949_ = _res.v1;
}
if (v___y_2949_ == 0)
{
lean_object* v___x_2950_; uint8_t v___x_2951_; 
v___x_2950_ = l_Lean_Expr_cleanupAnnotations(v___y_2948_);
lean_dec(v___y_2948_);
v___x_2951_ = l_Lean_Expr_isApp(v___x_2950_);
if (v___x_2951_ == 0)
{
lean_dec_ref(v___x_2950_);
v___y_2927_ = v_a_2907_;
v___y_2928_ = v_a_2908_;
v___y_2929_ = v_a_2909_;
v___y_2930_ = v_a_2910_;
v___y_2931_ = v_a_2911_;
v___y_2932_ = v_a_2912_;
v___y_2933_ = v_a_2913_;
v___y_2934_ = v_a_2914_;
v___y_2935_ = v_a_2915_;
v___y_2936_ = v_a_2916_;
goto v___jp_2926_;
}
else
{
lean_object* v_arg_2952_; lean_object* v___x_2953_; lean_object* v___x_2954_; uint8_t v___x_2955_; 
v_arg_2952_ = lean_ctor_get(v___x_2950_, 1);
lean_inc_ref(v_arg_2952_);
v___x_2953_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2950_);
lean_dec_ref(v___x_2950_);
v___x_2954_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__14));
v___x_2955_ = l_Lean_Expr_isConstOf(v___x_2953_, v___x_2954_);
if (v___x_2955_ == 0)
{
uint8_t v___x_2956_; 
v___x_2956_ = l_Lean_Expr_isApp(v___x_2953_);
if (v___x_2956_ == 0)
{
lean_dec_ref(v___x_2953_);
lean_dec_ref(v_arg_2952_);
v___y_2927_ = v_a_2907_;
v___y_2928_ = v_a_2908_;
v___y_2929_ = v_a_2909_;
v___y_2930_ = v_a_2910_;
v___y_2931_ = v_a_2911_;
v___y_2932_ = v_a_2912_;
v___y_2933_ = v_a_2913_;
v___y_2934_ = v_a_2914_;
v___y_2935_ = v_a_2915_;
v___y_2936_ = v_a_2916_;
goto v___jp_2926_;
}
else
{
lean_object* v_arg_2957_; lean_object* v___x_2958_; lean_object* v___x_2959_; uint8_t v___x_2960_; 
v_arg_2957_ = lean_ctor_get(v___x_2953_, 1);
lean_inc_ref(v_arg_2957_);
v___x_2958_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2953_);
lean_dec_ref(v___x_2953_);
v___x_2959_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__16));
v___x_2960_ = l_Lean_Expr_isConstOf(v___x_2958_, v___x_2959_);
if (v___x_2960_ == 0)
{
uint8_t v___x_2961_; 
v___x_2961_ = l_Lean_Expr_isApp(v___x_2958_);
if (v___x_2961_ == 0)
{
lean_dec_ref(v___x_2958_);
lean_dec_ref(v_arg_2957_);
lean_dec_ref(v_arg_2952_);
v___y_2927_ = v_a_2907_;
v___y_2928_ = v_a_2908_;
v___y_2929_ = v_a_2909_;
v___y_2930_ = v_a_2910_;
v___y_2931_ = v_a_2911_;
v___y_2932_ = v_a_2912_;
v___y_2933_ = v_a_2913_;
v___y_2934_ = v_a_2914_;
v___y_2935_ = v_a_2915_;
v___y_2936_ = v_a_2916_;
goto v___jp_2926_;
}
else
{
lean_object* v___x_2962_; lean_object* v___x_2963_; uint8_t v___x_2964_; 
v___x_2962_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2958_);
lean_dec_ref(v___x_2958_);
v___x_2963_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus___closed__20));
v___x_2964_ = l_Lean_Expr_isConstOf(v___x_2962_, v___x_2963_);
lean_dec_ref(v___x_2962_);
if (v___x_2964_ == 0)
{
lean_dec_ref(v_arg_2957_);
lean_dec_ref(v_arg_2952_);
v___y_2927_ = v_a_2907_;
v___y_2928_ = v_a_2908_;
v___y_2929_ = v_a_2909_;
v___y_2930_ = v_a_2910_;
v___y_2931_ = v_a_2911_;
v___y_2932_ = v_a_2912_;
v___y_2933_ = v_a_2913_;
v___y_2934_ = v_a_2914_;
v___y_2935_ = v_a_2915_;
v___y_2936_ = v_a_2916_;
goto v___jp_2926_;
}
else
{
uint8_t v___x_2965_; 
v___x_2965_ = l_Lean_Meta_Grind_isMorallyIff(v_c_2906_);
if (v___x_2965_ == 0)
{
lean_object* v___x_2966_; uint8_t v_tag_2967_; 
lean_dec_ref(v_arg_2957_);
lean_dec_ref(v_arg_2952_);
v___x_2966_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM(v_c_2906_);
v_tag_2967_ = 0;
struct lean_results_1 _res = {v___x_2966_, v_tag_2967_};
return _res;
}
else
{
lean_object* v___y_2968_; uint8_t v___y_2969_; 
lean_inc_ref(v_c_2906_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_c_2906_, v_a_2907_, v_a_2911_, v_a_2913_, v_a_2914_, v_a_2915_, v_a_2916_);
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
lean_object* v___y_2971_; uint8_t v___y_2972_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_c_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_, v_a_2915_, v_a_2916_);
v___y_2971_ = _res.v0;
v___y_2972_ = _res.v1;
}
if (v___y_2972_ == 0)
{
lean_object* v___x_2973_; lean_object* v___x_2974_; uint8_t v_tag_2975_; 
v___x_2973_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__2, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__2);
v___x_2974_ = l_Lean_mkApp3(v___x_2973_, v_arg_2957_, v_arg_2952_, v___y_2971_);
v_tag_2975_ = 0;
struct lean_results_1 _res = {v___x_2974_, v_tag_2975_};
return _res;
}
else
{
lean_dec_ref(v_arg_2957_);
lean_dec_ref(v_arg_2952_);
struct lean_results_1 _res = {v___y_2971_, v___y_2972_};
return _res;
}
}
else
{
lean_object* v___y_2976_; uint8_t v___y_2977_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_c_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_, v_a_2915_, v_a_2916_);
v___y_2976_ = _res.v0;
v___y_2977_ = _res.v1;
}
if (v___y_2977_ == 0)
{
lean_object* v___x_2978_; lean_object* v___x_2979_; uint8_t v_tag_2980_; 
v___x_2978_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__5, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__5);
v___x_2979_ = l_Lean_mkApp3(v___x_2978_, v_arg_2957_, v_arg_2952_, v___y_2976_);
v_tag_2980_ = 0;
struct lean_results_1 _res = {v___x_2979_, v_tag_2980_};
return _res;
}
else
{
lean_dec_ref(v_arg_2957_);
lean_dec_ref(v_arg_2952_);
struct lean_results_1 _res = {v___y_2976_, v___y_2977_};
return _res;
}
}
}
else
{
uint8_t v_tag_2981_; 
lean_dec_ref(v_arg_2957_);
lean_dec_ref(v_arg_2952_);
lean_dec_ref(v_c_2906_);
v_tag_2981_ = 1;
struct lean_results_1 _res = {v___y_2968_, v_tag_2981_};
return _res;
}
}
}
}
}
else
{
lean_object* v___y_2982_; uint8_t v___y_2983_; 
lean_dec_ref(v___x_2958_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqFalseProof(v_c_2906_, v_a_2907_, v_a_2908_, v_a_2909_, v_a_2910_, v_a_2911_, v_a_2912_, v_a_2913_, v_a_2914_, v_a_2915_, v_a_2916_);
v___y_2982_ = _res.v0;
v___y_2983_ = _res.v1;
}
if (v___y_2983_ == 0)
{
lean_object* v___x_2984_; lean_object* v___x_2985_; uint8_t v_tag_2986_; 
v___x_2984_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__8, &l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__8_once, _init_l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___closed__8);
v___x_2985_ = l_Lean_mkApp3(v___x_2984_, v_arg_2957_, v_arg_2952_, v___y_2982_);
v_tag_2986_ = 0;
struct lean_results_1 _res = {v___x_2985_, v_tag_2986_};
return _res;
}
else
{
lean_dec_ref(v_arg_2957_);
lean_dec_ref(v_arg_2952_);
struct lean_results_1 _res = {v___y_2982_, v___y_2983_};
return _res;
}
}
}
}
else
{
lean_object* v___x_2987_; uint8_t v_tag_2988_; 
lean_dec_ref(v___x_2953_);
lean_dec_ref(v_c_2906_);
v___x_2987_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM(v_arg_2952_);
v_tag_2988_ = 0;
struct lean_results_1 _res = {v___x_2987_, v_tag_2988_};
return _res;
}
}
}
else
{
lean_dec_ref(v_c_2906_);
struct lean_results_1 _res = {v___y_2948_, v___y_2949_};
return _res;
}
v___jp_2918_:
{
lean_object* v___x_2919_; lean_object* v___x_2920_; lean_object* v___x_2921_; lean_object* v___x_2922_; lean_object* v___x_2923_; lean_object* v___x_2924_; uint8_t v_tag_2925_; 
v___x_2919_ = lean_unsigned_to_nat(1u);
v___x_2920_ = l_Lean_Expr_getAppNumArgs(v_c_2906_);
v___x_2921_ = lean_nat_sub(v___x_2920_, v___x_2919_);
lean_dec(v___x_2920_);
v___x_2922_ = lean_nat_sub(v___x_2921_, v___x_2919_);
lean_dec(v___x_2921_);
v___x_2923_ = l_Lean_Expr_getRevArg_x21(v_c_2906_, v___x_2922_);
lean_dec_ref(v_c_2906_);
v___x_2924_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM(v___x_2923_);
v_tag_2925_ = 0;
struct lean_results_1 _res = {v___x_2924_, v_tag_2925_};
return _res;
}
v___jp_2926_:
{
uint8_t v___x_2937_; 
v___x_2937_ = l_Lean_Meta_Grind_isIte(v_c_2906_);
if (v___x_2937_ == 0)
{
uint8_t v___x_2938_; 
v___x_2938_ = l_Lean_Meta_Grind_isDIte(v_c_2906_);
if (v___x_2938_ == 0)
{
lean_object* v___y_2939_; uint8_t v___y_2940_; 
lean_inc_ref(v_c_2906_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_c_2906_, v___y_2927_, v___y_2931_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_);
v___y_2939_ = _res.v0;
v___y_2940_ = _res.v1;
}
if (v___y_2940_ == 0)
{
uint8_t v___x_2941_; 
v___x_2941_ = lean_unbox(v___y_2939_);
lean_dec(v___y_2939_);
if (v___x_2941_ == 0)
{
uint8_t v_tag_2942_; 
v_tag_2942_ = 0;
struct lean_results_1 _res = {v_c_2906_, v_tag_2942_};
return _res;
}
else
{
lean_object* v___y_2943_; uint8_t v___y_2944_; 
lean_inc_ref(v_c_2906_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_c_2906_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_);
v___y_2943_ = _res.v0;
v___y_2944_ = _res.v1;
}
if (v___y_2944_ == 0)
{
lean_object* v___x_2945_; uint8_t v_tag_2946_; 
v___x_2945_ = l_Lean_Meta_mkOfEqTrueCore(v_c_2906_, v___y_2943_);
v_tag_2946_ = 0;
struct lean_results_1 _res = {v___x_2945_, v_tag_2946_};
return _res;
}
else
{
lean_dec_ref(v_c_2906_);
struct lean_results_1 _res = {v___y_2943_, v___y_2944_};
return _res;
}
}
}
else
{
uint8_t v_tag_2947_; 
lean_dec_ref(v_c_2906_);
v_tag_2947_ = 1;
struct lean_results_1 _res = {v___y_2939_, v_tag_2947_};
return _res;
}
}
else
{
goto v___jp_2918_;
}
}
else
{
goto v___jp_2918_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor___boxed(lean_object* v_c_2989_, lean_object* v_a_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_, lean_object* v_a_2995_, lean_object* v_a_2996_, lean_object* v_a_2997_, lean_object* v_a_2998_, lean_object* v_a_2999_, lean_object* v_a_3000_){
_start:
{
lean_object* v_res_3001_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor(v_c_2989_, v_a_2990_, v_a_2991_, v_a_2992_, v_a_2993_, v_a_2994_, v_a_2995_, v_a_2996_, v_a_2997_, v_a_2998_, v_a_2999_);
v_res_3001_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3001_, 0, _res.v0);
}
lean_dec(v_a_2999_);
lean_dec_ref(v_a_2998_);
lean_dec(v_a_2997_);
lean_dec_ref(v_a_2996_);
lean_dec(v_a_2995_);
lean_dec_ref(v_a_2994_);
lean_dec(v_a_2993_);
lean_dec_ref(v_a_2992_);
lean_dec(v_a_2991_);
lean_dec(v_a_2990_);
return v_res_3001_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___redArg(lean_object* v_mvarId_3002_, lean_object* v_major_3003_, lean_object* v_a_3004_, lean_object* v_a_3005_, lean_object* v_a_3006_, lean_object* v_a_3007_, lean_object* v_a_3008_, lean_object* v_a_3009_){
_start:
{
lean_object* v___y_3011_; uint8_t v___y_3012_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_3004_);
v___y_3011_ = _res.v0;
v___y_3012_ = _res.v1;
}
if (v___y_3012_ == 0)
{
uint8_t v_trace_3013_; 
v_trace_3013_ = lean_ctor_get_uint8(v___y_3011_, sizeof(void*)*19);
lean_dec(v___y_3011_);
if (v_trace_3013_ == 0)
{
return l_Lean_Meta_Grind_cases(v_mvarId_3002_, v_major_3003_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_);
}
else
{
lean_object* v___x_3016_; 
lean_inc_ref(v_major_3003_);
v___x_3016_ = lean_infer_type(v_major_3003_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_);
if (lean_ptr_tag(v___x_3016_) == 0)
{
lean_object* v_a_3017_; lean_object* v___y_3018_; uint8_t v___y_3019_; 
v_a_3017_ = lean_ctor_get(v___x_3016_, 0);
lean_inc(v_a_3017_);
lean_dec_ref_known(v___x_3016_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_3017_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_);
v___y_3018_ = _res.v0;
v___y_3019_ = _res.v1;
}
if (v___y_3019_ == 0)
{
lean_object* v___x_3020_; 
v___x_3020_ = l_Lean_Expr_getAppFn(v___y_3018_);
lean_dec(v___y_3018_);
if (lean_ptr_tag(v___x_3020_) == 4)
{
lean_object* v_declName_3021_; lean_object* v___y_3022_; uint8_t v___y_3023_; 
v_declName_3021_ = lean_ctor_get(v___x_3020_, 0);
lean_inc(v_declName_3021_);
lean_dec_ref_known(v___x_3020_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_saveCases___redArg(v_declName_3021_, v_a_3005_);
v___y_3022_ = _res.v0;
v___y_3023_ = _res.v1;
}
if (v___y_3023_ == 0)
{
lean_dec(v___y_3022_);
return l_Lean_Meta_Grind_cases(v_mvarId_3002_, v_major_3003_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_);
}
else
{
uint8_t v_tag_3026_; 
lean_dec_ref(v_major_3003_);
lean_dec(v_mvarId_3002_);
v_tag_3026_ = 1;
struct lean_results_1 _res = {v___y_3022_, v_tag_3026_};
return _res;
}
}
else
{
lean_dec_ref(v___x_3020_);
return l_Lean_Meta_Grind_cases(v_mvarId_3002_, v_major_3003_, v_a_3006_, v_a_3007_, v_a_3008_, v_a_3009_);
}
}
else
{
uint8_t v_tag_3029_; 
lean_dec_ref(v_major_3003_);
lean_dec(v_mvarId_3002_);
v_tag_3029_ = 1;
struct lean_results_1 _res = {v___y_3018_, v_tag_3029_};
return _res;
}
}
else
{
lean_object* v_a_3030_; uint8_t v_tag_3031_; 
lean_dec_ref(v_major_3003_);
lean_dec(v_mvarId_3002_);
v_a_3030_ = lean_ctor_get(v___x_3016_, 0);
lean_inc(v_a_3030_);
lean_dec_ref_known(v___x_3016_, 1);
v_tag_3031_ = 1;
struct lean_results_1 _res = {v_a_3030_, v_tag_3031_};
return _res;
}
}
}
else
{
uint8_t v_tag_3032_; 
lean_dec_ref(v_major_3003_);
lean_dec(v_mvarId_3002_);
v_tag_3032_ = 1;
struct lean_results_1 _res = {v___y_3011_, v_tag_3032_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___redArg___boxed(lean_object* v_mvarId_3033_, lean_object* v_major_3034_, lean_object* v_a_3035_, lean_object* v_a_3036_, lean_object* v_a_3037_, lean_object* v_a_3038_, lean_object* v_a_3039_, lean_object* v_a_3040_, lean_object* v_a_3041_){
_start:
{
lean_object* v_res_3042_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___redArg(v_mvarId_3033_, v_major_3034_, v_a_3035_, v_a_3036_, v_a_3037_, v_a_3038_, v_a_3039_, v_a_3040_);
v_res_3042_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3042_, 0, _res.v0);
}
lean_dec(v_a_3040_);
lean_dec_ref(v_a_3039_);
lean_dec(v_a_3038_);
lean_dec_ref(v_a_3037_);
lean_dec(v_a_3036_);
lean_dec_ref(v_a_3035_);
return v_res_3042_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace(lean_object* v_mvarId_3043_, lean_object* v_major_3044_, lean_object* v_a_3045_, lean_object* v_a_3046_, lean_object* v_a_3047_, lean_object* v_a_3048_, lean_object* v_a_3049_, lean_object* v_a_3050_, lean_object* v_a_3051_, lean_object* v_a_3052_, lean_object* v_a_3053_, lean_object* v_a_3054_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___redArg(v_mvarId_3043_, v_major_3044_, v_a_3047_, v_a_3048_, v_a_3051_, v_a_3052_, v_a_3053_, v_a_3054_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___boxed(lean_object* v_mvarId_3058_, lean_object* v_major_3059_, lean_object* v_a_3060_, lean_object* v_a_3061_, lean_object* v_a_3062_, lean_object* v_a_3063_, lean_object* v_a_3064_, lean_object* v_a_3065_, lean_object* v_a_3066_, lean_object* v_a_3067_, lean_object* v_a_3068_, lean_object* v_a_3069_, lean_object* v_a_3070_){
_start:
{
lean_object* v_res_3071_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace(v_mvarId_3058_, v_major_3059_, v_a_3060_, v_a_3061_, v_a_3062_, v_a_3063_, v_a_3064_, v_a_3065_, v_a_3066_, v_a_3067_, v_a_3068_, v_a_3069_);
v_res_3071_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3071_, 0, _res.v0);
}
lean_dec(v_a_3069_);
lean_dec_ref(v_a_3068_);
lean_dec(v_a_3067_);
lean_dec_ref(v_a_3066_);
lean_dec(v_a_3065_);
lean_dec_ref(v_a_3064_);
lean_dec(v_a_3063_);
lean_dec_ref(v_a_3062_);
lean_dec(v_a_3061_);
lean_dec(v_a_3060_);
return v_res_3071_;
}
}
LEAN_EXPORT uint64_t l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___lam__0(lean_object* v_e_3072_){
_start:
{
uint64_t v_anchor_3073_; 
v_anchor_3073_ = lean_ctor_get_uint64(v_e_3072_, sizeof(void*)*3);
return v_anchor_3073_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___lam__0___boxed(lean_object* v_e_3074_){
_start:
{
uint64_t v_res_3075_; lean_object* v_r_3076_; 
v_res_3075_ = l_Lean_Meta_Grind_instHasAnchorSplitCandidateWithAnchor___lam__0(v_e_3074_);
lean_dec_ref(v_e_3074_);
v_r_3076_ = lean_box_uint64(v_res_3075_);
return v_r_3076_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___redArg(uint64_t v_a_3079_, lean_object* v_x_3080_){
_start:
{
if (!lean_is_scalar(v_x_3080_))
{
lean_object* v_key_3082_; lean_object* v_value_3083_; lean_object* v_tail_3084_; uint64_t v___x_3085_; uint8_t v___x_3086_; 
v_key_3082_ = lean_ctor_get(v_x_3080_, 0);
v_value_3083_ = lean_ctor_get(v_x_3080_, 1);
v_tail_3084_ = lean_ctor_get(v_x_3080_, 2);
v___x_3085_ = lean_unbox_uint64(v_key_3082_);
v___x_3086_ = lean_uint64_dec_eq(v___x_3085_, v_a_3079_);
if (v___x_3086_ == 0)
{
v_x_3080_ = v_tail_3084_;
goto _start;
}
else
{
lean_object* v___x_3088_; 
lean_inc(v_value_3083_);
v___x_3088_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3088_, 0, v_value_3083_);
return v___x_3088_;
}
}
else
{
lean_object* v___x_3081_; 
v___x_3081_ = lean_box(0);
return v___x_3081_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_a_3089_, lean_object* v_x_3090_){
_start:
{
uint64_t v_a_boxed_3091_; lean_object* v_res_3092_; 
v_a_boxed_3091_ = lean_unbox_uint64(v_a_3089_);
lean_dec_ref(v_a_3089_);
v_res_3092_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___redArg(v_a_boxed_3091_, v_x_3090_);
lean_dec(v_x_3090_);
return v_res_3092_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___redArg(lean_object* v_m_3093_, uint64_t v_a_3094_){
_start:
{
lean_object* v_buckets_3095_; lean_object* v___x_3096_; uint64_t v___x_3097_; uint64_t v___x_3098_; uint64_t v_fold_3099_; uint64_t v___x_3100_; uint64_t v___x_3101_; uint64_t v___x_3102_; size_t v___x_3103_; size_t v___x_3104_; size_t v___x_3105_; size_t v___x_3106_; size_t v___x_3107_; lean_object* v___x_3108_; lean_object* v___x_3109_; 
v_buckets_3095_ = lean_ctor_get(v_m_3093_, 1);
v___x_3096_ = lean_array_get_size(v_buckets_3095_);
v___x_3097_ = 32ULL;
v___x_3098_ = lean_uint64_shift_right(v_a_3094_, v___x_3097_);
v_fold_3099_ = lean_uint64_xor(v_a_3094_, v___x_3098_);
v___x_3100_ = 16ULL;
v___x_3101_ = lean_uint64_shift_right(v_fold_3099_, v___x_3100_);
v___x_3102_ = lean_uint64_xor(v_fold_3099_, v___x_3101_);
v___x_3103_ = lean_uint64_to_usize(v___x_3102_);
v___x_3104_ = lean_usize_of_nat(v___x_3096_);
v___x_3105_ = ((size_t)1ULL);
v___x_3106_ = lean_usize_sub(v___x_3104_, v___x_3105_);
v___x_3107_ = lean_usize_land(v___x_3103_, v___x_3106_);
v___x_3108_ = lean_array_uget_borrowed(v_buckets_3095_, v___x_3107_);
v___x_3109_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___redArg(v_a_3094_, v___x_3108_);
return v___x_3109_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___redArg___boxed(lean_object* v_m_3110_, lean_object* v_a_3111_){
_start:
{
uint64_t v_a_boxed_3112_; lean_object* v_res_3113_; 
v_a_boxed_3112_ = lean_unbox_uint64(v_a_3111_);
lean_dec_ref(v_a_3111_);
v_res_3113_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___redArg(v_m_3110_, v_a_boxed_3112_);
lean_dec_ref(v_m_3110_);
return v_res_3113_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8_spec__10___redArg(lean_object* v_x_3114_, lean_object* v_x_3115_){
_start:
{
if (!lean_is_scalar(v_x_3115_))
{
lean_object* v_key_3116_; lean_object* v_value_3117_; lean_object* v_tail_3118_; lean_object* v___x_3120_; uint8_t v_isShared_3121_; uint8_t v_isSharedCheck_3142_; 
v_key_3116_ = lean_ctor_get(v_x_3115_, 0);
v_value_3117_ = lean_ctor_get(v_x_3115_, 1);
v_tail_3118_ = lean_ctor_get(v_x_3115_, 2);
v_isSharedCheck_3142_ = !lean_is_exclusive(v_x_3115_);
if (v_isSharedCheck_3142_ == 0)
{
v___x_3120_ = v_x_3115_;
v_isShared_3121_ = v_isSharedCheck_3142_;
goto v_resetjp_3119_;
}
else
{
lean_inc(v_tail_3118_);
lean_inc(v_value_3117_);
lean_inc(v_key_3116_);
lean_dec(v_x_3115_);
v___x_3120_ = lean_box(0);
v_isShared_3121_ = v_isSharedCheck_3142_;
goto v_resetjp_3119_;
}
v_resetjp_3119_:
{
lean_object* v___x_3122_; uint64_t v___x_3123_; uint64_t v___x_3124_; uint64_t v___x_3125_; uint64_t v___x_3126_; uint64_t v_fold_3127_; uint64_t v___x_3128_; uint64_t v___x_3129_; uint64_t v___x_3130_; size_t v___x_3131_; size_t v___x_3132_; size_t v___x_3133_; size_t v___x_3134_; size_t v___x_3135_; lean_object* v___x_3136_; lean_object* v___x_3138_; 
v___x_3122_ = lean_array_get_size(v_x_3114_);
v___x_3123_ = 32ULL;
v___x_3124_ = lean_unbox_uint64(v_key_3116_);
v___x_3125_ = lean_uint64_shift_right(v___x_3124_, v___x_3123_);
v___x_3126_ = lean_unbox_uint64(v_key_3116_);
v_fold_3127_ = lean_uint64_xor(v___x_3126_, v___x_3125_);
v___x_3128_ = 16ULL;
v___x_3129_ = lean_uint64_shift_right(v_fold_3127_, v___x_3128_);
v___x_3130_ = lean_uint64_xor(v_fold_3127_, v___x_3129_);
v___x_3131_ = lean_uint64_to_usize(v___x_3130_);
v___x_3132_ = lean_usize_of_nat(v___x_3122_);
v___x_3133_ = ((size_t)1ULL);
v___x_3134_ = lean_usize_sub(v___x_3132_, v___x_3133_);
v___x_3135_ = lean_usize_land(v___x_3131_, v___x_3134_);
v___x_3136_ = lean_array_uget_borrowed(v_x_3114_, v___x_3135_);
lean_inc(v___x_3136_);
if (v_isShared_3121_ == 0)
{
lean_ctor_set(v___x_3120_, 2, v___x_3136_);
v___x_3138_ = v___x_3120_;
goto v_reusejp_3137_;
}
else
{
lean_object* v_reuseFailAlloc_3141_; 
v_reuseFailAlloc_3141_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3141_, 0, v_key_3116_);
lean_ctor_set(v_reuseFailAlloc_3141_, 1, v_value_3117_);
lean_ctor_set(v_reuseFailAlloc_3141_, 2, v___x_3136_);
v___x_3138_ = v_reuseFailAlloc_3141_;
goto v_reusejp_3137_;
}
v_reusejp_3137_:
{
lean_object* v___x_3139_; 
v___x_3139_ = lean_array_uset(v_x_3114_, v___x_3135_, v___x_3138_);
v_x_3114_ = v___x_3139_;
v_x_3115_ = v_tail_3118_;
goto _start;
}
}
}
else
{
return v_x_3114_;
}
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8___redArg(lean_object* v_i_3143_, lean_object* v_source_3144_, lean_object* v_target_3145_){
_start:
{
lean_object* v___x_3146_; uint8_t v___x_3147_; 
v___x_3146_ = lean_array_get_size(v_source_3144_);
v___x_3147_ = lean_nat_dec_lt(v_i_3143_, v___x_3146_);
if (v___x_3147_ == 0)
{
lean_dec_ref(v_source_3144_);
lean_dec(v_i_3143_);
return v_target_3145_;
}
else
{
lean_object* v_xs_3148_; lean_object* v_es_3149_; lean_object* v___x_3150_; lean_object* v_source_3151_; lean_object* v_target_3152_; lean_object* v___x_3153_; lean_object* v___x_3154_; 
v_xs_3148_ = lean_ensure_exclusive_array(v_source_3144_);
v_es_3149_ = lean_array_fget_borrowed(v_xs_3148_, v_i_3143_);
v___x_3150_ = lean_box(0);
v_source_3151_ = lean_array_fset_exclusive_no_dec(v_xs_3148_, v_i_3143_, v___x_3150_);
v_target_3152_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8_spec__10___redArg(v_target_3145_, v_es_3149_);
v___x_3153_ = lean_unsigned_to_nat(1u);
v___x_3154_ = lean_nat_add(v_i_3143_, v___x_3153_);
lean_dec(v_i_3143_);
v_i_3143_ = v___x_3154_;
v_source_3144_ = v_source_3151_;
v_target_3145_ = v_target_3152_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7___redArg(lean_object* v_data_3156_){
_start:
{
lean_object* v___x_3157_; lean_object* v___x_3158_; lean_object* v_nbuckets_3159_; lean_object* v___x_3160_; lean_object* v___x_3161_; lean_object* v___x_3162_; lean_object* v___x_3163_; lean_object* v___x_3164_; 
v___x_3157_ = lean_array_get_size(v_data_3156_);
v___x_3158_ = lean_unsigned_to_nat(2u);
v_nbuckets_3159_ = lean_nat_mul(v___x_3157_, v___x_3158_);
v___x_3160_ = lean_unsigned_to_nat(0u);
v___x_3161_ = lean_box(0);
v___x_3162_ = lean_mk_array(v_nbuckets_3159_, v___x_3161_);
v___x_3163_ = lean_array_propagate_mark(v_data_3156_, v___x_3162_);
v___x_3164_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8___redArg(v___x_3160_, v_data_3156_, v___x_3163_);
return v___x_3164_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___redArg(uint64_t v_a_3165_, lean_object* v_b_3166_, lean_object* v_x_3167_){
_start:
{
if (!lean_is_scalar(v_x_3167_))
{
lean_object* v_key_3168_; lean_object* v_value_3169_; lean_object* v_tail_3170_; lean_object* v___x_3172_; uint8_t v_isShared_3173_; uint8_t v_isSharedCheck_3184_; 
v_key_3168_ = lean_ctor_get(v_x_3167_, 0);
v_value_3169_ = lean_ctor_get(v_x_3167_, 1);
v_tail_3170_ = lean_ctor_get(v_x_3167_, 2);
v_isSharedCheck_3184_ = !lean_is_exclusive(v_x_3167_);
if (v_isSharedCheck_3184_ == 0)
{
v___x_3172_ = v_x_3167_;
v_isShared_3173_ = v_isSharedCheck_3184_;
goto v_resetjp_3171_;
}
else
{
lean_inc(v_tail_3170_);
lean_inc(v_value_3169_);
lean_inc(v_key_3168_);
lean_dec(v_x_3167_);
v___x_3172_ = lean_box(0);
v_isShared_3173_ = v_isSharedCheck_3184_;
goto v_resetjp_3171_;
}
v_resetjp_3171_:
{
uint64_t v___x_3174_; uint8_t v___x_3175_; 
v___x_3174_ = lean_unbox_uint64(v_key_3168_);
v___x_3175_ = lean_uint64_dec_eq(v___x_3174_, v_a_3165_);
if (v___x_3175_ == 0)
{
lean_object* v___x_3176_; lean_object* v___x_3178_; 
v___x_3176_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___redArg(v_a_3165_, v_b_3166_, v_tail_3170_);
if (v_isShared_3173_ == 0)
{
lean_ctor_set(v___x_3172_, 2, v___x_3176_);
v___x_3178_ = v___x_3172_;
goto v_reusejp_3177_;
}
else
{
lean_object* v_reuseFailAlloc_3179_; 
v_reuseFailAlloc_3179_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3179_, 0, v_key_3168_);
lean_ctor_set(v_reuseFailAlloc_3179_, 1, v_value_3169_);
lean_ctor_set(v_reuseFailAlloc_3179_, 2, v___x_3176_);
v___x_3178_ = v_reuseFailAlloc_3179_;
goto v_reusejp_3177_;
}
v_reusejp_3177_:
{
return v___x_3178_;
}
}
else
{
lean_object* v___x_3180_; lean_object* v___x_3182_; 
lean_dec(v_value_3169_);
lean_dec(v_key_3168_);
v___x_3180_ = lean_box_uint64(v_a_3165_);
if (v_isShared_3173_ == 0)
{
lean_ctor_set(v___x_3172_, 1, v_b_3166_);
lean_ctor_set(v___x_3172_, 0, v___x_3180_);
v___x_3182_ = v___x_3172_;
goto v_reusejp_3181_;
}
else
{
lean_object* v_reuseFailAlloc_3183_; 
v_reuseFailAlloc_3183_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3183_, 0, v___x_3180_);
lean_ctor_set(v_reuseFailAlloc_3183_, 1, v_b_3166_);
lean_ctor_set(v_reuseFailAlloc_3183_, 2, v_tail_3170_);
v___x_3182_ = v_reuseFailAlloc_3183_;
goto v_reusejp_3181_;
}
v_reusejp_3181_:
{
return v___x_3182_;
}
}
}
}
else
{
lean_dec(v_b_3166_);
return v_x_3167_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___redArg___boxed(lean_object* v_a_3185_, lean_object* v_b_3186_, lean_object* v_x_3187_){
_start:
{
uint64_t v_a_boxed_3188_; lean_object* v_res_3189_; 
v_a_boxed_3188_ = lean_unbox_uint64(v_a_3185_);
lean_dec_ref(v_a_3185_);
v_res_3189_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___redArg(v_a_boxed_3188_, v_b_3186_, v_x_3187_);
return v_res_3189_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___redArg(uint64_t v_a_3190_, lean_object* v_x_3191_){
_start:
{
if (!lean_is_scalar(v_x_3191_))
{
lean_object* v_key_3193_; lean_object* v_tail_3194_; uint64_t v___x_3195_; uint8_t v___x_3196_; 
v_key_3193_ = lean_ctor_get(v_x_3191_, 0);
v_tail_3194_ = lean_ctor_get(v_x_3191_, 2);
v___x_3195_ = lean_unbox_uint64(v_key_3193_);
v___x_3196_ = lean_uint64_dec_eq(v___x_3195_, v_a_3190_);
if (v___x_3196_ == 0)
{
v_x_3191_ = v_tail_3194_;
goto _start;
}
else
{
return v___x_3196_;
}
}
else
{
uint8_t v___x_3192_; 
v___x_3192_ = 0;
return v___x_3192_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_a_3198_, lean_object* v_x_3199_){
_start:
{
uint64_t v_a_boxed_3200_; uint8_t v_res_3201_; lean_object* v_r_3202_; 
v_a_boxed_3200_ = lean_unbox_uint64(v_a_3198_);
lean_dec_ref(v_a_3198_);
v_res_3201_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___redArg(v_a_boxed_3200_, v_x_3199_);
lean_dec(v_x_3199_);
v_r_3202_ = lean_box(v_res_3201_);
return v_r_3202_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___redArg(lean_object* v_m_3203_, uint64_t v_a_3204_, lean_object* v_b_3205_){
_start:
{
lean_object* v_size_3206_; lean_object* v_buckets_3207_; lean_object* v___x_3209_; uint8_t v_isShared_3210_; uint8_t v_isSharedCheck_3250_; 
v_size_3206_ = lean_ctor_get(v_m_3203_, 0);
v_buckets_3207_ = lean_ctor_get(v_m_3203_, 1);
v_isSharedCheck_3250_ = !lean_is_exclusive(v_m_3203_);
if (v_isSharedCheck_3250_ == 0)
{
v___x_3209_ = v_m_3203_;
v_isShared_3210_ = v_isSharedCheck_3250_;
goto v_resetjp_3208_;
}
else
{
lean_inc(v_buckets_3207_);
lean_inc(v_size_3206_);
lean_dec(v_m_3203_);
v___x_3209_ = lean_box(0);
v_isShared_3210_ = v_isSharedCheck_3250_;
goto v_resetjp_3208_;
}
v_resetjp_3208_:
{
lean_object* v___x_3211_; uint64_t v___x_3212_; uint64_t v___x_3213_; uint64_t v_fold_3214_; uint64_t v___x_3215_; uint64_t v___x_3216_; uint64_t v___x_3217_; size_t v___x_3218_; size_t v___x_3219_; size_t v___x_3220_; size_t v___x_3221_; size_t v___x_3222_; lean_object* v_bkt_3223_; uint8_t v___x_3224_; 
v___x_3211_ = lean_array_get_size(v_buckets_3207_);
v___x_3212_ = 32ULL;
v___x_3213_ = lean_uint64_shift_right(v_a_3204_, v___x_3212_);
v_fold_3214_ = lean_uint64_xor(v_a_3204_, v___x_3213_);
v___x_3215_ = 16ULL;
v___x_3216_ = lean_uint64_shift_right(v_fold_3214_, v___x_3215_);
v___x_3217_ = lean_uint64_xor(v_fold_3214_, v___x_3216_);
v___x_3218_ = lean_uint64_to_usize(v___x_3217_);
v___x_3219_ = lean_usize_of_nat(v___x_3211_);
v___x_3220_ = ((size_t)1ULL);
v___x_3221_ = lean_usize_sub(v___x_3219_, v___x_3220_);
v___x_3222_ = lean_usize_land(v___x_3218_, v___x_3221_);
v_bkt_3223_ = lean_array_uget_borrowed(v_buckets_3207_, v___x_3222_);
v___x_3224_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___redArg(v_a_3204_, v_bkt_3223_);
if (v___x_3224_ == 0)
{
lean_object* v___x_3225_; lean_object* v_size_x27_3226_; lean_object* v___x_3227_; lean_object* v___x_3228_; lean_object* v_buckets_x27_3229_; lean_object* v___x_3230_; lean_object* v___x_3231_; lean_object* v___x_3232_; lean_object* v___x_3233_; lean_object* v___x_3234_; uint8_t v___x_3235_; 
v___x_3225_ = lean_unsigned_to_nat(1u);
v_size_x27_3226_ = lean_nat_add(v_size_3206_, v___x_3225_);
lean_dec(v_size_3206_);
v___x_3227_ = lean_box_uint64(v_a_3204_);
lean_inc(v_bkt_3223_);
v___x_3228_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_3228_, 0, v___x_3227_);
lean_ctor_set(v___x_3228_, 1, v_b_3205_);
lean_ctor_set(v___x_3228_, 2, v_bkt_3223_);
v_buckets_x27_3229_ = lean_array_uset(v_buckets_3207_, v___x_3222_, v___x_3228_);
v___x_3230_ = lean_unsigned_to_nat(4u);
v___x_3231_ = lean_nat_mul(v_size_x27_3226_, v___x_3230_);
v___x_3232_ = lean_unsigned_to_nat(3u);
v___x_3233_ = lean_nat_div(v___x_3231_, v___x_3232_);
lean_dec(v___x_3231_);
v___x_3234_ = lean_array_get_size(v_buckets_x27_3229_);
v___x_3235_ = lean_nat_dec_le(v___x_3233_, v___x_3234_);
lean_dec(v___x_3233_);
if (v___x_3235_ == 0)
{
lean_object* v_val_3236_; lean_object* v___x_3238_; 
v_val_3236_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7___redArg(v_buckets_x27_3229_);
if (v_isShared_3210_ == 0)
{
lean_ctor_set(v___x_3209_, 1, v_val_3236_);
lean_ctor_set(v___x_3209_, 0, v_size_x27_3226_);
v___x_3238_ = v___x_3209_;
goto v_reusejp_3237_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v_size_x27_3226_);
lean_ctor_set(v_reuseFailAlloc_3239_, 1, v_val_3236_);
v___x_3238_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3237_;
}
v_reusejp_3237_:
{
return v___x_3238_;
}
}
else
{
lean_object* v___x_3241_; 
if (v_isShared_3210_ == 0)
{
lean_ctor_set(v___x_3209_, 1, v_buckets_x27_3229_);
lean_ctor_set(v___x_3209_, 0, v_size_x27_3226_);
v___x_3241_ = v___x_3209_;
goto v_reusejp_3240_;
}
else
{
lean_object* v_reuseFailAlloc_3242_; 
v_reuseFailAlloc_3242_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3242_, 0, v_size_x27_3226_);
lean_ctor_set(v_reuseFailAlloc_3242_, 1, v_buckets_x27_3229_);
v___x_3241_ = v_reuseFailAlloc_3242_;
goto v_reusejp_3240_;
}
v_reusejp_3240_:
{
return v___x_3241_;
}
}
}
else
{
lean_object* v___x_3243_; lean_object* v_buckets_x27_3244_; lean_object* v___x_3245_; lean_object* v___x_3246_; lean_object* v___x_3248_; 
lean_inc(v_bkt_3223_);
v___x_3243_ = lean_box(0);
v_buckets_x27_3244_ = lean_array_uset(v_buckets_3207_, v___x_3222_, v___x_3243_);
v___x_3245_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___redArg(v_a_3204_, v_b_3205_, v_bkt_3223_);
v___x_3246_ = lean_array_uset(v_buckets_x27_3244_, v___x_3222_, v___x_3245_);
if (v_isShared_3210_ == 0)
{
lean_ctor_set(v___x_3209_, 1, v___x_3246_);
v___x_3248_ = v___x_3209_;
goto v_reusejp_3247_;
}
else
{
lean_object* v_reuseFailAlloc_3249_; 
v_reuseFailAlloc_3249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3249_, 0, v_size_3206_);
lean_ctor_set(v_reuseFailAlloc_3249_, 1, v___x_3246_);
v___x_3248_ = v_reuseFailAlloc_3249_;
goto v_reusejp_3247_;
}
v_reusejp_3247_:
{
return v___x_3248_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_m_3251_, lean_object* v_a_3252_, lean_object* v_b_3253_){
_start:
{
uint64_t v_a_boxed_3254_; lean_object* v_res_3255_; 
v_a_boxed_3254_ = lean_unbox_uint64(v_a_3252_);
lean_dec_ref(v_a_3252_);
v_res_3255_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___redArg(v_m_3251_, v_a_boxed_3254_, v_b_3253_);
return v_res_3255_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__0(void){
_start:
{
lean_object* v___x_3256_; lean_object* v___x_3257_; lean_object* v___x_3258_; 
v___x_3256_ = lean_box(0);
v___x_3257_ = lean_unsigned_to_nat(16u);
v___x_3258_ = lean_mk_array(v___x_3257_, v___x_3256_);
return v___x_3258_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__1(void){
_start:
{
lean_object* v___x_3259_; lean_object* v___x_3260_; lean_object* v_found_3261_; 
v___x_3259_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__0, &l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__0_once, _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__0);
v___x_3260_ = lean_unsigned_to_nat(0u);
v_found_3261_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_found_3261_, 0, v___x_3260_);
lean_ctor_set(v_found_3261_, 1, v___x_3259_);
return v_found_3261_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__2(void){
_start:
{
lean_object* v_found_3262_; lean_object* v___x_3263_; lean_object* v___x_3264_; 
v_found_3262_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__1, &l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__1);
v___x_3263_ = lean_box(0);
v___x_3264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3264_, 0, v___x_3263_);
lean_ctor_set(v___x_3264_, 1, v_found_3262_);
return v___x_3264_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__5(lean_object* v_shift_3265_, lean_object* v_numDigits_3266_, lean_object* v_es_3267_, lean_object* v_as_3268_, size_t v_sz_3269_, size_t v_i_3270_, lean_object* v_b_3271_){
_start:
{
lean_object* v_a_3273_; uint8_t v___x_3277_; 
v___x_3277_ = lean_usize_dec_lt(v_i_3270_, v_sz_3269_);
if (v___x_3277_ == 0)
{
return v_b_3271_;
}
else
{
lean_object* v_snd_3278_; lean_object* v___x_3280_; uint8_t v_isShared_3281_; uint8_t v_isSharedCheck_3312_; 
v_snd_3278_ = lean_ctor_get(v_b_3271_, 1);
v_isSharedCheck_3312_ = !lean_is_exclusive(v_b_3271_);
if (v_isSharedCheck_3312_ == 0)
{
lean_object* v_unused_3313_; 
v_unused_3313_ = lean_ctor_get(v_b_3271_, 0);
lean_dec(v_unused_3313_);
v___x_3280_ = v_b_3271_;
v_isShared_3281_ = v_isSharedCheck_3312_;
goto v_resetjp_3279_;
}
else
{
lean_inc(v_snd_3278_);
lean_dec(v_b_3271_);
v___x_3280_ = lean_box(0);
v_isShared_3281_ = v_isSharedCheck_3312_;
goto v_resetjp_3279_;
}
v_resetjp_3279_:
{
lean_object* v_a_3282_; uint64_t v_anchor_3283_; lean_object* v___x_3284_; uint64_t v___x_3285_; uint64_t v___x_3286_; lean_object* v___x_3287_; 
v_a_3282_ = lean_array_uget_borrowed(v_as_3268_, v_i_3270_);
v_anchor_3283_ = lean_ctor_get_uint64(v_a_3282_, sizeof(void*)*3);
v___x_3284_ = lean_box(0);
v___x_3285_ = lean_uint64_of_nat(v_shift_3265_);
v___x_3286_ = lean_uint64_shift_right(v_anchor_3283_, v___x_3285_);
v___x_3287_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___redArg(v_snd_3278_, v___x_3286_);
if (lean_obj_tag(v___x_3287_) == 1)
{
lean_object* v_val_3288_; lean_object* v___x_3290_; uint8_t v_isShared_3291_; uint8_t v_isSharedCheck_3306_; 
v_val_3288_ = lean_ctor_get(v___x_3287_, 0);
v_isSharedCheck_3306_ = !lean_is_exclusive(v___x_3287_);
if (v_isSharedCheck_3306_ == 0)
{
v___x_3290_ = v___x_3287_;
v_isShared_3291_ = v_isSharedCheck_3306_;
goto v_resetjp_3289_;
}
else
{
lean_inc(v_val_3288_);
lean_dec(v___x_3287_);
v___x_3290_ = lean_box(0);
v_isShared_3291_ = v_isSharedCheck_3306_;
goto v_resetjp_3289_;
}
v_resetjp_3289_:
{
uint64_t v___x_3292_; uint8_t v___x_3293_; 
v___x_3292_ = lean_unbox_uint64(v_val_3288_);
lean_dec(v_val_3288_);
v___x_3293_ = lean_uint64_dec_eq(v___x_3292_, v_anchor_3283_);
if (v___x_3293_ == 0)
{
lean_object* v___x_3294_; lean_object* v___x_3295_; lean_object* v___x_3296_; lean_object* v___x_3298_; 
v___x_3294_ = lean_unsigned_to_nat(1u);
v___x_3295_ = lean_nat_add(v_numDigits_3266_, v___x_3294_);
v___x_3296_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2(v_es_3267_, v___x_3295_);
lean_dec(v___x_3295_);
if (v_isShared_3291_ == 0)
{
lean_ctor_set(v___x_3290_, 0, v___x_3296_);
v___x_3298_ = v___x_3290_;
goto v_reusejp_3297_;
}
else
{
lean_object* v_reuseFailAlloc_3302_; 
v_reuseFailAlloc_3302_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3302_, 0, v___x_3296_);
v___x_3298_ = v_reuseFailAlloc_3302_;
goto v_reusejp_3297_;
}
v_reusejp_3297_:
{
lean_object* v___x_3300_; 
if (v_isShared_3281_ == 0)
{
lean_ctor_set(v___x_3280_, 0, v___x_3298_);
v___x_3300_ = v___x_3280_;
goto v_reusejp_3299_;
}
else
{
lean_object* v_reuseFailAlloc_3301_; 
v_reuseFailAlloc_3301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3301_, 0, v___x_3298_);
lean_ctor_set(v_reuseFailAlloc_3301_, 1, v_snd_3278_);
v___x_3300_ = v_reuseFailAlloc_3301_;
goto v_reusejp_3299_;
}
v_reusejp_3299_:
{
return v___x_3300_;
}
}
}
else
{
lean_object* v___x_3304_; 
lean_del_object(v___x_3290_);
if (v_isShared_3281_ == 0)
{
lean_ctor_set(v___x_3280_, 0, v___x_3284_);
v___x_3304_ = v___x_3280_;
goto v_reusejp_3303_;
}
else
{
lean_object* v_reuseFailAlloc_3305_; 
v_reuseFailAlloc_3305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3305_, 0, v___x_3284_);
lean_ctor_set(v_reuseFailAlloc_3305_, 1, v_snd_3278_);
v___x_3304_ = v_reuseFailAlloc_3305_;
goto v_reusejp_3303_;
}
v_reusejp_3303_:
{
v_a_3273_ = v___x_3304_;
goto v___jp_3272_;
}
}
}
}
else
{
lean_object* v___x_3307_; lean_object* v___x_3308_; lean_object* v___x_3310_; 
lean_dec(v___x_3287_);
v___x_3307_ = lean_box_uint64(v_anchor_3283_);
v___x_3308_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___redArg(v_snd_3278_, v___x_3286_, v___x_3307_);
if (v_isShared_3281_ == 0)
{
lean_ctor_set(v___x_3280_, 1, v___x_3308_);
lean_ctor_set(v___x_3280_, 0, v___x_3284_);
v___x_3310_ = v___x_3280_;
goto v_reusejp_3309_;
}
else
{
lean_object* v_reuseFailAlloc_3311_; 
v_reuseFailAlloc_3311_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3311_, 0, v___x_3284_);
lean_ctor_set(v_reuseFailAlloc_3311_, 1, v___x_3308_);
v___x_3310_ = v_reuseFailAlloc_3311_;
goto v_reusejp_3309_;
}
v_reusejp_3309_:
{
v_a_3273_ = v___x_3310_;
goto v___jp_3272_;
}
}
}
}
v___jp_3272_:
{
size_t v___x_3274_; size_t v___x_3275_; 
v___x_3274_ = ((size_t)1ULL);
v___x_3275_ = lean_usize_add(v_i_3270_, v___x_3274_);
v_i_3270_ = v___x_3275_;
v_b_3271_ = v_a_3273_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2(lean_object* v_es_3314_, lean_object* v_numDigits_3315_){
_start:
{
lean_object* v___x_3316_; lean_object* v___x_3317_; lean_object* v___x_3318_; uint8_t v___x_3319_; 
v___x_3316_ = lean_unsigned_to_nat(4u);
v___x_3317_ = lean_nat_mul(v___x_3316_, v_numDigits_3315_);
v___x_3318_ = lean_unsigned_to_nat(64u);
v___x_3319_ = lean_nat_dec_lt(v___x_3317_, v___x_3318_);
if (v___x_3319_ == 0)
{
lean_dec(v___x_3317_);
lean_inc(v_numDigits_3315_);
return v_numDigits_3315_;
}
else
{
lean_object* v_shift_3320_; lean_object* v___x_3321_; size_t v_sz_3322_; size_t v___x_3323_; lean_object* v___x_3324_; lean_object* v_fst_3325_; 
v_shift_3320_ = lean_nat_sub(v___x_3318_, v___x_3317_);
lean_dec(v___x_3317_);
v___x_3321_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__2, &l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___closed__2);
v_sz_3322_ = lean_array_size(v_es_3314_);
v___x_3323_ = ((size_t)0ULL);
v___x_3324_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__5(v_shift_3320_, v_numDigits_3315_, v_es_3314_, v_es_3314_, v_sz_3322_, v___x_3323_, v___x_3321_);
lean_dec(v_shift_3320_);
v_fst_3325_ = lean_ctor_get(v___x_3324_, 0);
lean_inc(v_fst_3325_);
lean_dec_ref(v___x_3324_);
if (!lean_is_scalar(v_fst_3325_))
{
lean_object* v_val_3326_; 
v_val_3326_ = lean_ctor_get(v_fst_3325_, 0);
lean_inc(v_val_3326_);
lean_dec_ref_known(v_fst_3325_, 1);
return v_val_3326_;
}
else
{
lean_inc(v_numDigits_3315_);
return v_numDigits_3315_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2___boxed(lean_object* v_es_3327_, lean_object* v_numDigits_3328_){
_start:
{
lean_object* v_res_3329_; 
v_res_3329_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2(v_es_3327_, v_numDigits_3328_);
lean_dec(v_numDigits_3328_);
lean_dec_ref(v_es_3327_);
return v_res_3329_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__5___boxed(lean_object* v_shift_3330_, lean_object* v_numDigits_3331_, lean_object* v_es_3332_, lean_object* v_as_3333_, lean_object* v_sz_3334_, lean_object* v_i_3335_, lean_object* v_b_3336_){
_start:
{
size_t v_sz_boxed_3337_; size_t v_i_boxed_3338_; lean_object* v_res_3339_; 
v_sz_boxed_3337_ = lean_unbox_usize(v_sz_3334_);
lean_dec(v_sz_3334_);
v_i_boxed_3338_ = lean_unbox_usize(v_i_3335_);
lean_dec(v_i_3335_);
v_res_3339_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__5(v_shift_3330_, v_numDigits_3331_, v_es_3332_, v_as_3333_, v_sz_boxed_3337_, v_i_boxed_3338_, v_b_3336_);
lean_dec_ref(v_as_3333_);
lean_dec_ref(v_es_3332_);
lean_dec(v_numDigits_3331_);
lean_dec(v_shift_3330_);
return v_res_3339_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1(lean_object* v_es_3340_){
_start:
{
lean_object* v___x_3341_; lean_object* v___x_3342_; 
v___x_3341_ = lean_unsigned_to_nat(4u);
v___x_3342_ = l___private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2(v_es_3340_, v___x_3341_);
return v___x_3342_;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1___boxed(lean_object* v_es_3343_){
_start:
{
lean_object* v_res_3344_; 
v_res_3344_ = l_Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1(v_es_3343_);
lean_dec_ref(v_es_3343_);
return v_res_3344_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0_spec__0(lean_object* v_filter_3345_, lean_object* v_as_3346_, size_t v_i_3347_, size_t v_stop_3348_, lean_object* v_b_3349_, lean_object* v___y_3350_, lean_object* v___y_3351_, lean_object* v___y_3352_, lean_object* v___y_3353_, lean_object* v___y_3354_, lean_object* v___y_3355_, lean_object* v___y_3356_, lean_object* v___y_3357_, lean_object* v___y_3358_, lean_object* v___y_3359_){
_start:
{
lean_object* v_a_3362_; uint8_t v___x_3367_; 
v___x_3367_ = lean_usize_dec_eq(v_i_3347_, v_stop_3348_);
if (v___x_3367_ == 0)
{
lean_object* v___x_3368_; lean_object* v_e_3369_; lean_object* v___y_3370_; uint8_t v___y_3371_; 
v___x_3368_ = lean_array_uget_borrowed(v_as_3346_, v_i_3347_);
v_e_3369_ = l_Lean_Meta_Grind_SplitInfo_getExpr(v___x_3368_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitInfo_getAnchor(v___x_3368_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_);
v___y_3370_ = _res.v0;
v___y_3371_ = _res.v1;
}
if (v___y_3371_ == 0)
{
lean_object* v___y_3372_; uint8_t v___y_3373_; 
lean_inc(v___x_3368_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkSplitStatus(v___x_3368_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_);
v___y_3372_ = _res.v0;
v___y_3373_ = _res.v1;
}
if (v___y_3373_ == 0)
{
if (lean_obj_tag(v___y_3372_) == 2)
{
lean_object* v_numCases_3374_; uint8_t v_isRec_3375_; lean_object* v___x_3376_; 
v_numCases_3374_ = lean_ctor_get(v___y_3372_, 0);
lean_inc(v_numCases_3374_);
v_isRec_3375_ = lean_ctor_get_uint8(v___y_3372_, sizeof(void*)*1);
lean_dec_ref_known(v___y_3372_, 1);
lean_inc_ref(v_filter_3345_);
lean_inc(v___y_3359_);
lean_inc_ref(v___y_3358_);
lean_inc(v___y_3357_);
lean_inc_ref(v___y_3356_);
lean_inc(v___y_3355_);
lean_inc_ref(v___y_3354_);
lean_inc(v___y_3353_);
lean_inc_ref(v___y_3352_);
lean_inc(v___y_3351_);
lean_inc(v___y_3350_);
lean_inc_ref(v_e_3369_);
v___x_3376_ = lean_apply_12(v_filter_3345_, v_e_3369_, v___y_3350_, v___y_3351_, v___y_3352_, v___y_3353_, v___y_3354_, v___y_3355_, v___y_3356_, v___y_3357_, v___y_3358_, v___y_3359_, lean_box(0));
if (lean_ptr_tag(v___x_3376_) == 0)
{
lean_object* v_a_3377_; uint8_t v___x_3378_; 
v_a_3377_ = lean_ctor_get(v___x_3376_, 0);
lean_inc(v_a_3377_);
lean_dec_ref_known(v___x_3376_, 1);
v___x_3378_ = lean_unbox(v_a_3377_);
lean_dec(v_a_3377_);
if (v___x_3378_ == 0)
{
lean_dec(v_numCases_3374_);
lean_dec(v___y_3370_);
lean_dec_ref(v_e_3369_);
v_a_3362_ = v_b_3349_;
goto v___jp_3361_;
}
else
{
lean_object* v___x_3379_; uint64_t v___x_3380_; lean_object* v___x_3381_; 
lean_inc(v___x_3368_);
v___x_3379_ = lean_alloc_ctor(0, 3, 9);
lean_ctor_set(v___x_3379_, 0, v___x_3368_);
lean_ctor_set(v___x_3379_, 1, v_numCases_3374_);
lean_ctor_set(v___x_3379_, 2, v_e_3369_);
lean_ctor_set_uint8(v___x_3379_, sizeof(void*)*3 + 8, v_isRec_3375_);
v___x_3380_ = lean_unbox_uint64(v___y_3370_);
lean_dec(v___y_3370_);
lean_ctor_set_uint64(v___x_3379_, sizeof(void*)*3, v___x_3380_);
v___x_3381_ = lean_array_push(v_b_3349_, v___x_3379_);
v_a_3362_ = v___x_3381_;
goto v___jp_3361_;
}
}
else
{
lean_object* v_a_3382_; uint8_t v_tag_3383_; 
lean_dec(v_numCases_3374_);
lean_dec(v___y_3370_);
lean_dec_ref(v_e_3369_);
lean_dec_ref(v_b_3349_);
lean_dec_ref(v_filter_3345_);
v_a_3382_ = lean_ctor_get(v___x_3376_, 0);
lean_inc(v_a_3382_);
lean_dec_ref_known(v___x_3376_, 1);
v_tag_3383_ = 1;
struct lean_results_1 _res = {v_a_3382_, v_tag_3383_};
return _res;
}
}
else
{
lean_dec(v___y_3372_);
lean_dec(v___y_3370_);
lean_dec_ref(v_e_3369_);
v_a_3362_ = v_b_3349_;
goto v___jp_3361_;
}
}
else
{
uint8_t v_tag_3384_; 
lean_dec(v___y_3370_);
lean_dec_ref(v_e_3369_);
lean_dec_ref(v_b_3349_);
lean_dec_ref(v_filter_3345_);
v_tag_3384_ = 1;
struct lean_results_1 _res = {v___y_3372_, v_tag_3384_};
return _res;
}
}
else
{
uint8_t v_tag_3385_; 
lean_dec_ref(v_e_3369_);
lean_dec_ref(v_b_3349_);
lean_dec_ref(v_filter_3345_);
v_tag_3385_ = 1;
struct lean_results_1 _res = {v___y_3370_, v_tag_3385_};
return _res;
}
}
else
{
uint8_t v_tag_3386_; 
lean_dec_ref(v_filter_3345_);
v_tag_3386_ = 0;
struct lean_results_1 _res = {v_b_3349_, v_tag_3386_};
return _res;
}
v___jp_3361_:
{
size_t v___x_3363_; size_t v___x_3364_; 
v___x_3363_ = ((size_t)1ULL);
v___x_3364_ = lean_usize_add(v_i_3347_, v___x_3363_);
v_i_3347_ = v___x_3364_;
v_b_3349_ = v_a_3362_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0_spec__0___boxed(lean_object* v_filter_3387_, lean_object* v_as_3388_, lean_object* v_i_3389_, lean_object* v_stop_3390_, lean_object* v_b_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_, lean_object* v___y_3394_, lean_object* v___y_3395_, lean_object* v___y_3396_, lean_object* v___y_3397_, lean_object* v___y_3398_, lean_object* v___y_3399_, lean_object* v___y_3400_, lean_object* v___y_3401_, lean_object* v___y_3402_){
_start:
{
size_t v_i_boxed_3403_; size_t v_stop_boxed_3404_; lean_object* v_res_3405_; 
v_i_boxed_3403_ = lean_unbox_usize(v_i_3389_);
lean_dec(v_i_3389_);
v_stop_boxed_3404_ = lean_unbox_usize(v_stop_3390_);
lean_dec(v_stop_3390_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0_spec__0(v_filter_3387_, v_as_3388_, v_i_boxed_3403_, v_stop_boxed_3404_, v_b_3391_, v___y_3392_, v___y_3393_, v___y_3394_, v___y_3395_, v___y_3396_, v___y_3397_, v___y_3398_, v___y_3399_, v___y_3400_, v___y_3401_);
v_res_3405_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3405_, 0, _res.v0);
}
lean_dec(v___y_3401_);
lean_dec_ref(v___y_3400_);
lean_dec(v___y_3399_);
lean_dec_ref(v___y_3398_);
lean_dec(v___y_3397_);
lean_dec_ref(v___y_3396_);
lean_dec(v___y_3395_);
lean_dec_ref(v___y_3394_);
lean_dec(v___y_3393_);
lean_dec(v___y_3392_);
lean_dec_ref(v_as_3388_);
return v_res_3405_;
}
}
LEAN_EXPORT struct lean_results_1 l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0(lean_object* v_filter_3408_, lean_object* v_as_3409_, lean_object* v_start_3410_, lean_object* v_stop_3411_, lean_object* v___y_3412_, lean_object* v___y_3413_, lean_object* v___y_3414_, lean_object* v___y_3415_, lean_object* v___y_3416_, lean_object* v___y_3417_, lean_object* v___y_3418_, lean_object* v___y_3419_, lean_object* v___y_3420_, lean_object* v___y_3421_){
_start:
{
lean_object* v___x_3423_; uint8_t v___x_3424_; 
v___x_3423_ = ((lean_object*)(l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0___closed__0));
v___x_3424_ = lean_nat_dec_lt(v_start_3410_, v_stop_3411_);
if (v___x_3424_ == 0)
{
uint8_t v_tag_3425_; 
lean_dec_ref(v_filter_3408_);
v_tag_3425_ = 0;
struct lean_results_1 _res = {v___x_3423_, v_tag_3425_};
return _res;
}
else
{
lean_object* v___x_3426_; uint8_t v___x_3427_; 
v___x_3426_ = lean_array_get_size(v_as_3409_);
v___x_3427_ = lean_nat_dec_le(v_stop_3411_, v___x_3426_);
if (v___x_3427_ == 0)
{
uint8_t v___x_3428_; 
v___x_3428_ = lean_nat_dec_lt(v_start_3410_, v___x_3426_);
if (v___x_3428_ == 0)
{
uint8_t v_tag_3429_; 
lean_dec_ref(v_filter_3408_);
v_tag_3429_ = 0;
struct lean_results_1 _res = {v___x_3423_, v_tag_3429_};
return _res;
}
else
{
size_t v___x_3430_; size_t v___x_3431_; 
v___x_3430_ = lean_usize_of_nat(v_start_3410_);
v___x_3431_ = lean_usize_of_nat(v___x_3426_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0_spec__0(v_filter_3408_, v_as_3409_, v___x_3430_, v___x_3431_, v___x_3423_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_);
}
}
else
{
size_t v___x_3434_; size_t v___x_3435_; 
v___x_3434_ = lean_usize_of_nat(v_start_3410_);
v___x_3435_ = lean_usize_of_nat(v_stop_3411_);
return l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0_spec__0(v_filter_3408_, v_as_3409_, v___x_3434_, v___x_3435_, v___x_3423_, v___y_3412_, v___y_3413_, v___y_3414_, v___y_3415_, v___y_3416_, v___y_3417_, v___y_3418_, v___y_3419_, v___y_3420_, v___y_3421_);
}
}
}
}
LEAN_EXPORT lean_object* l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0___boxed(lean_object* v_filter_3438_, lean_object* v_as_3439_, lean_object* v_start_3440_, lean_object* v_stop_3441_, lean_object* v___y_3442_, lean_object* v___y_3443_, lean_object* v___y_3444_, lean_object* v___y_3445_, lean_object* v___y_3446_, lean_object* v___y_3447_, lean_object* v___y_3448_, lean_object* v___y_3449_, lean_object* v___y_3450_, lean_object* v___y_3451_, lean_object* v___y_3452_){
_start:
{
lean_object* v_res_3453_; 
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0(v_filter_3438_, v_as_3439_, v_start_3440_, v_stop_3441_, v___y_3442_, v___y_3443_, v___y_3444_, v___y_3445_, v___y_3446_, v___y_3447_, v___y_3448_, v___y_3449_, v___y_3450_, v___y_3451_);
v_res_3453_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3453_, 0, _res.v0);
}
lean_dec(v___y_3451_);
lean_dec_ref(v___y_3450_);
lean_dec(v___y_3449_);
lean_dec_ref(v___y_3448_);
lean_dec(v___y_3447_);
lean_dec_ref(v___y_3446_);
lean_dec(v___y_3445_);
lean_dec_ref(v___y_3444_);
lean_dec(v___y_3443_);
lean_dec(v___y_3442_);
lean_dec(v_stop_3441_);
lean_dec(v_start_3440_);
lean_dec_ref(v_as_3439_);
return v_res_3453_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_getSplitCandidateAnchors(lean_object* v_filter_3454_, lean_object* v_candidates_x3f_3455_, lean_object* v_a_3456_, lean_object* v_a_3457_, lean_object* v_a_3458_, lean_object* v_a_3459_, lean_object* v_a_3460_, lean_object* v_a_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_){
_start:
{
lean_object* v_candidates_3468_; lean_object* v___y_3469_; lean_object* v___y_3470_; lean_object* v___y_3471_; lean_object* v___y_3472_; lean_object* v___y_3473_; lean_object* v___y_3474_; lean_object* v___y_3475_; lean_object* v___y_3476_; lean_object* v___y_3477_; lean_object* v___y_3478_; 
if (!lean_is_scalar(v_candidates_x3f_3455_))
{
lean_object* v_val_3492_; 
v_val_3492_ = lean_ctor_get(v_candidates_x3f_3455_, 0);
lean_inc(v_val_3492_);
lean_dec_ref_known(v_candidates_x3f_3455_, 1);
v_candidates_3468_ = v_val_3492_;
v___y_3469_ = v_a_3456_;
v___y_3470_ = v_a_3457_;
v___y_3471_ = v_a_3458_;
v___y_3472_ = v_a_3459_;
v___y_3473_ = v_a_3460_;
v___y_3474_ = v_a_3461_;
v___y_3475_ = v_a_3462_;
v___y_3476_ = v_a_3463_;
v___y_3477_ = v_a_3464_;
v___y_3478_ = v_a_3465_;
goto v___jp_3467_;
}
else
{
lean_object* v___x_3488_; lean_object* v_toGoalState_3489_; lean_object* v_split_3490_; lean_object* v_candidates_3491_; 
v___x_3488_ = lean_st_ref_get(v_a_3456_);
v_toGoalState_3489_ = lean_ctor_get(v___x_3488_, 0);
lean_inc_ref(v_toGoalState_3489_);
lean_dec(v___x_3488_);
v_split_3490_ = lean_ctor_get(v_toGoalState_3489_, 16);
lean_inc_ref(v_split_3490_);
lean_dec_ref(v_toGoalState_3489_);
v_candidates_3491_ = lean_ctor_get(v_split_3490_, 0);
lean_inc(v_candidates_3491_);
lean_dec_ref(v_split_3490_);
v_candidates_3468_ = v_candidates_3491_;
v___y_3469_ = v_a_3456_;
v___y_3470_ = v_a_3457_;
v___y_3471_ = v_a_3458_;
v___y_3472_ = v_a_3459_;
v___y_3473_ = v_a_3460_;
v___y_3474_ = v_a_3461_;
v___y_3475_ = v_a_3462_;
v___y_3476_ = v_a_3463_;
v___y_3477_ = v_a_3464_;
v___y_3478_ = v_a_3465_;
goto v___jp_3467_;
}
v___jp_3467_:
{
lean_object* v___x_3479_; lean_object* v___x_3480_; lean_object* v___x_3481_; lean_object* v___y_3482_; uint8_t v___y_3483_; 
v___x_3479_ = lean_array_mk(v_candidates_3468_);
v___x_3480_ = lean_unsigned_to_nat(0u);
v___x_3481_ = lean_array_get_size(v___x_3479_);
{
struct lean_results_1 _res = l_Array_filterMapM___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__0(v_filter_3454_, v___x_3479_, v___x_3480_, v___x_3481_, v___y_3469_, v___y_3470_, v___y_3471_, v___y_3472_, v___y_3473_, v___y_3474_, v___y_3475_, v___y_3476_, v___y_3477_, v___y_3478_);
v___y_3482_ = _res.v0;
v___y_3483_ = _res.v1;
}
lean_dec_ref(v___x_3479_);
if (v___y_3483_ == 0)
{
lean_object* v___x_3484_; lean_object* v___x_3485_; uint8_t v_tag_3486_; 
v___x_3484_ = l_Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1(v___y_3482_);
v___x_3485_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3485_, 0, v___y_3482_);
lean_ctor_set(v___x_3485_, 1, v___x_3484_);
v_tag_3486_ = 0;
struct lean_results_1 _res = {v___x_3485_, v_tag_3486_};
return _res;
}
else
{
uint8_t v_tag_3487_; 
v_tag_3487_ = 1;
struct lean_results_1 _res = {v___y_3482_, v_tag_3487_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_getSplitCandidateAnchors___boxed(lean_object* v_filter_3493_, lean_object* v_candidates_x3f_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_, lean_object* v_a_3498_, lean_object* v_a_3499_, lean_object* v_a_3500_, lean_object* v_a_3501_, lean_object* v_a_3502_, lean_object* v_a_3503_, lean_object* v_a_3504_, lean_object* v_a_3505_){
_start:
{
lean_object* v_res_3506_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getSplitCandidateAnchors(v_filter_3493_, v_candidates_x3f_3494_, v_a_3495_, v_a_3496_, v_a_3497_, v_a_3498_, v_a_3499_, v_a_3500_, v_a_3501_, v_a_3502_, v_a_3503_, v_a_3504_);
v_res_3506_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3506_, 0, _res.v0);
}
lean_dec(v_a_3504_);
lean_dec_ref(v_a_3503_);
lean_dec(v_a_3502_);
lean_dec_ref(v_a_3501_);
lean_dec(v_a_3500_);
lean_dec_ref(v_a_3499_);
lean_dec(v_a_3498_);
lean_dec_ref(v_a_3497_);
lean_dec(v_a_3496_);
lean_dec(v_a_3495_);
return v_res_3506_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3(lean_object* v_00_u03b2_3507_, lean_object* v_m_3508_, uint64_t v_a_3509_){
_start:
{
lean_object* v___x_3510_; 
v___x_3510_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___redArg(v_m_3508_, v_a_3509_);
return v___x_3510_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3___boxed(lean_object* v_00_u03b2_3511_, lean_object* v_m_3512_, lean_object* v_a_3513_){
_start:
{
uint64_t v_a_boxed_3514_; lean_object* v_res_3515_; 
v_a_boxed_3514_ = lean_unbox_uint64(v_a_3513_);
lean_dec_ref(v_a_3513_);
v_res_3515_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3(v_00_u03b2_3511_, v_m_3512_, v_a_boxed_3514_);
lean_dec_ref(v_m_3512_);
return v_res_3515_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4(lean_object* v_00_u03b2_3516_, lean_object* v_m_3517_, uint64_t v_a_3518_, lean_object* v_b_3519_){
_start:
{
lean_object* v___x_3520_; 
v___x_3520_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___redArg(v_m_3517_, v_a_3518_, v_b_3519_);
return v___x_3520_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b2_3521_, lean_object* v_m_3522_, lean_object* v_a_3523_, lean_object* v_b_3524_){
_start:
{
uint64_t v_a_boxed_3525_; lean_object* v_res_3526_; 
v_a_boxed_3525_ = lean_unbox_uint64(v_a_3523_);
lean_dec_ref(v_a_3523_);
v_res_3526_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4(v_00_u03b2_3521_, v_m_3522_, v_a_boxed_3525_, v_b_3524_);
return v_res_3526_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4(lean_object* v_00_u03b2_3527_, uint64_t v_a_3528_, lean_object* v_x_3529_){
_start:
{
lean_object* v___x_3530_; 
v___x_3530_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___redArg(v_a_3528_, v_x_3529_);
return v___x_3530_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_00_u03b2_3531_, lean_object* v_a_3532_, lean_object* v_x_3533_){
_start:
{
uint64_t v_a_boxed_3534_; lean_object* v_res_3535_; 
v_a_boxed_3534_ = lean_unbox_uint64(v_a_3532_);
lean_dec_ref(v_a_3532_);
v_res_3535_ = l_Std_DHashMap_Internal_AssocList_get_x3f___at___00Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__3_spec__4(v_00_u03b2_3531_, v_a_boxed_3534_, v_x_3533_);
lean_dec(v_x_3533_);
return v_res_3535_;
}
}
LEAN_EXPORT uint8_t l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6(lean_object* v_00_u03b2_3536_, uint64_t v_a_3537_, lean_object* v_x_3538_){
_start:
{
uint8_t v___x_3539_; 
v___x_3539_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___redArg(v_a_3537_, v_x_3538_);
return v___x_3539_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b2_3540_, lean_object* v_a_3541_, lean_object* v_x_3542_){
_start:
{
uint64_t v_a_boxed_3543_; uint8_t v_res_3544_; lean_object* v_r_3545_; 
v_a_boxed_3543_ = lean_unbox_uint64(v_a_3541_);
lean_dec_ref(v_a_3541_);
v_res_3544_ = l_Std_DHashMap_Internal_AssocList_contains___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__6(v_00_u03b2_3540_, v_a_boxed_3543_, v_x_3542_);
lean_dec(v_x_3542_);
v_r_3545_ = lean_box(v_res_3544_);
return v_r_3545_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7(lean_object* v_00_u03b2_3546_, lean_object* v_data_3547_){
_start:
{
lean_object* v___x_3548_; 
v___x_3548_ = l_Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7___redArg(v_data_3547_);
return v___x_3548_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8(lean_object* v_00_u03b2_3549_, uint64_t v_a_3550_, lean_object* v_b_3551_, lean_object* v_x_3552_){
_start:
{
lean_object* v___x_3553_; 
v___x_3553_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___redArg(v_a_3550_, v_b_3551_, v_x_3552_);
return v___x_3553_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8___boxed(lean_object* v_00_u03b2_3554_, lean_object* v_a_3555_, lean_object* v_b_3556_, lean_object* v_x_3557_){
_start:
{
uint64_t v_a_boxed_3558_; lean_object* v_res_3559_; 
v_a_boxed_3558_ = lean_unbox_uint64(v_a_3555_);
lean_dec_ref(v_a_3555_);
v_res_3559_ = l_Std_DHashMap_Internal_AssocList_replace___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__8(v_00_u03b2_3554_, v_a_boxed_3558_, v_b_3556_, v_x_3557_);
return v_res_3559_;
}
}
LEAN_EXPORT lean_object* l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8(lean_object* v_00_u03b2_3560_, lean_object* v_i_3561_, lean_object* v_source_3562_, lean_object* v_target_3563_){
_start:
{
lean_object* v___x_3564_; 
v___x_3564_ = l___private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8___redArg(v_i_3561_, v_source_3562_, v_target_3563_);
return v___x_3564_;
}
}
LEAN_EXPORT lean_object* l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8_spec__10(lean_object* v_00_u03b2_3565_, lean_object* v_x_3566_, lean_object* v_x_3567_){
_start:
{
lean_object* v___x_3568_; 
v___x_3568_ = l_Std_DHashMap_Internal_AssocList_foldlM___at___00__private_Std_Data_DHashMap_Internal_Defs_0__Std_DHashMap_Internal_Raw_u2080_expand_go___at___00Std_DHashMap_Internal_Raw_u2080_expand___at___00Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Meta_Tactic_Grind_Anchor_0__Lean_Meta_Grind_getNumDigitsForAnchors_go___at___00Lean_Meta_Grind_getNumDigitsForAnchors___at___00Lean_Meta_Grind_getSplitCandidateAnchors_spec__1_spec__2_spec__4_spec__7_spec__8_spec__10___redArg(v_x_3566_, v_x_3567_);
return v___x_3568_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkSplitAnchorRefInfo___lam__0(lean_object* v_x_3569_, lean_object* v___y_3570_, lean_object* v___y_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_){
_start:
{
uint8_t v___x_3581_; uint8_t v_tag_3582_; lean_object* v___x_3583_; 
v___x_3581_ = 1;
v_tag_3582_ = 0;
v___x_3583_ = lean_box(v___x_3581_);
struct lean_results_1 _res = {v___x_3583_, v_tag_3582_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkSplitAnchorRefInfo___lam__0___boxed(lean_object* v_x_3584_, lean_object* v___y_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_, lean_object* v___y_3595_){
_start:
{
lean_object* v_res_3596_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkSplitAnchorRefInfo___lam__0(v_x_3584_, v___y_3585_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_);
v_res_3596_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3596_, 0, _res.v0);
}
lean_dec(v___y_3594_);
lean_dec_ref(v___y_3593_);
lean_dec(v___y_3592_);
lean_dec_ref(v___y_3591_);
lean_dec(v___y_3590_);
lean_dec_ref(v___y_3589_);
lean_dec(v___y_3588_);
lean_dec_ref(v___y_3587_);
lean_dec(v___y_3586_);
lean_dec(v___y_3585_);
lean_dec_ref(v_x_3584_);
return v_res_3596_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___redArg(uint64_t v___x_3597_, uint64_t v_a_3598_, lean_object* v_c_3599_, lean_object* v_numDigits_3600_, lean_object* v_as_3601_, size_t v_sz_3602_, size_t v_i_3603_, lean_object* v_b_3604_){
_start:
{
lean_object* v_a_3607_; uint8_t v___x_3612_; 
v___x_3612_ = lean_usize_dec_lt(v_i_3603_, v_sz_3602_);
if (v___x_3612_ == 0)
{
uint8_t v_tag_3613_; 
lean_dec(v_numDigits_3600_);
v_tag_3613_ = 0;
struct lean_results_1 _res = {v_b_3604_, v_tag_3613_};
return _res;
}
else
{
lean_object* v_snd_3614_; lean_object* v___x_3616_; uint8_t v_isShared_3617_; uint8_t v_isSharedCheck_3640_; 
v_snd_3614_ = lean_ctor_get(v_b_3604_, 1);
v_isSharedCheck_3640_ = !lean_is_exclusive(v_b_3604_);
if (v_isSharedCheck_3640_ == 0)
{
lean_object* v_unused_3641_; 
v_unused_3641_ = lean_ctor_get(v_b_3604_, 0);
lean_dec(v_unused_3641_);
v___x_3616_ = v_b_3604_;
v_isShared_3617_ = v_isSharedCheck_3640_;
goto v_resetjp_3615_;
}
else
{
lean_inc(v_snd_3614_);
lean_dec(v_b_3604_);
v___x_3616_ = lean_box(0);
v_isShared_3617_ = v_isSharedCheck_3640_;
goto v_resetjp_3615_;
}
v_resetjp_3615_:
{
lean_object* v_a_3618_; lean_object* v_c_3619_; uint64_t v_anchor_3620_; lean_object* v___x_3621_; uint64_t v___x_3622_; uint64_t v___x_3623_; uint8_t v___x_3624_; 
v_a_3618_ = lean_array_uget_borrowed(v_as_3601_, v_i_3603_);
v_c_3619_ = lean_ctor_get(v_a_3618_, 0);
v_anchor_3620_ = lean_ctor_get_uint64(v_a_3618_, sizeof(void*)*3);
v___x_3621_ = lean_box(0);
v___x_3622_ = lean_uint64_shift_right(v_anchor_3620_, v___x_3597_);
v___x_3623_ = lean_uint64_shift_right(v_a_3598_, v___x_3597_);
v___x_3624_ = lean_uint64_dec_eq(v___x_3622_, v___x_3623_);
if (v___x_3624_ == 0)
{
lean_object* v___x_3626_; 
if (v_isShared_3617_ == 0)
{
lean_ctor_set(v___x_3616_, 0, v___x_3621_);
v___x_3626_ = v___x_3616_;
goto v_reusejp_3625_;
}
else
{
lean_object* v_reuseFailAlloc_3627_; 
v_reuseFailAlloc_3627_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3627_, 0, v___x_3621_);
lean_ctor_set(v_reuseFailAlloc_3627_, 1, v_snd_3614_);
v___x_3626_ = v_reuseFailAlloc_3627_;
goto v_reusejp_3625_;
}
v_reusejp_3625_:
{
v_a_3607_ = v___x_3626_;
goto v___jp_3606_;
}
}
else
{
uint8_t v___x_3628_; 
v___x_3628_ = l_Lean_Meta_Grind_SplitInfo_beq(v_c_3619_, v_c_3599_);
if (v___x_3628_ == 0)
{
lean_object* v___x_3629_; lean_object* v___x_3630_; lean_object* v___x_3632_; 
v___x_3629_ = lean_unsigned_to_nat(1u);
v___x_3630_ = lean_nat_add(v_snd_3614_, v___x_3629_);
lean_dec(v_snd_3614_);
if (v_isShared_3617_ == 0)
{
lean_ctor_set(v___x_3616_, 1, v___x_3630_);
lean_ctor_set(v___x_3616_, 0, v___x_3621_);
v___x_3632_ = v___x_3616_;
goto v_reusejp_3631_;
}
else
{
lean_object* v_reuseFailAlloc_3633_; 
v_reuseFailAlloc_3633_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3633_, 0, v___x_3621_);
lean_ctor_set(v_reuseFailAlloc_3633_, 1, v___x_3630_);
v___x_3632_ = v_reuseFailAlloc_3633_;
goto v_reusejp_3631_;
}
v_reusejp_3631_:
{
v_a_3607_ = v___x_3632_;
goto v___jp_3606_;
}
}
else
{
lean_object* v___x_3634_; lean_object* v___x_3635_; lean_object* v___x_3637_; 
lean_inc(v_snd_3614_);
v___x_3634_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_3634_, 0, v_numDigits_3600_);
lean_ctor_set(v___x_3634_, 1, v_snd_3614_);
lean_ctor_set_uint64(v___x_3634_, sizeof(void*)*2, v_a_3598_);
v___x_3635_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3635_, 0, v___x_3634_);
if (v_isShared_3617_ == 0)
{
lean_ctor_set(v___x_3616_, 0, v___x_3635_);
v___x_3637_ = v___x_3616_;
goto v_reusejp_3636_;
}
else
{
lean_object* v_reuseFailAlloc_3639_; 
v_reuseFailAlloc_3639_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3639_, 0, v___x_3635_);
lean_ctor_set(v_reuseFailAlloc_3639_, 1, v_snd_3614_);
v___x_3637_ = v_reuseFailAlloc_3639_;
goto v_reusejp_3636_;
}
v_reusejp_3636_:
{
uint8_t v_tag_3638_; 
v_tag_3638_ = 0;
struct lean_results_1 _res = {v___x_3637_, v_tag_3638_};
return _res;
}
}
}
}
}
v___jp_3606_:
{
size_t v___x_3608_; size_t v___x_3609_; 
v___x_3608_ = ((size_t)1ULL);
v___x_3609_ = lean_usize_add(v_i_3603_, v___x_3608_);
v_i_3603_ = v___x_3609_;
v_b_3604_ = v_a_3607_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___redArg___boxed(lean_object* v___x_3642_, lean_object* v_a_3643_, lean_object* v_c_3644_, lean_object* v_numDigits_3645_, lean_object* v_as_3646_, lean_object* v_sz_3647_, lean_object* v_i_3648_, lean_object* v_b_3649_, lean_object* v___y_3650_){
_start:
{
uint64_t v___x_5961__boxed_3651_; uint64_t v_a_5962__boxed_3652_; size_t v_sz_boxed_3653_; size_t v_i_boxed_3654_; lean_object* v_res_3655_; 
v___x_5961__boxed_3651_ = lean_unbox_uint64(v___x_3642_);
lean_dec_ref(v___x_3642_);
v_a_5962__boxed_3652_ = lean_unbox_uint64(v_a_3643_);
lean_dec_ref(v_a_3643_);
v_sz_boxed_3653_ = lean_unbox_usize(v_sz_3647_);
lean_dec(v_sz_3647_);
v_i_boxed_3654_ = lean_unbox_usize(v_i_3648_);
lean_dec(v_i_3648_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___redArg(v___x_5961__boxed_3651_, v_a_5962__boxed_3652_, v_c_3644_, v_numDigits_3645_, v_as_3646_, v_sz_boxed_3653_, v_i_boxed_3654_, v_b_3649_);
v_res_3655_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3655_, 0, _res.v0);
}
lean_dec_ref(v_as_3646_);
lean_dec_ref(v_c_3644_);
return v_res_3655_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_mkSplitAnchorRefInfo(lean_object* v_c_3660_, lean_object* v_candidates_x3f_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_, lean_object* v_a_3665_, lean_object* v_a_3666_, lean_object* v_a_3667_, lean_object* v_a_3668_, lean_object* v_a_3669_, lean_object* v_a_3670_, lean_object* v_a_3671_){
_start:
{
lean_object* v___f_3673_; lean_object* v___y_3674_; uint8_t v___y_3675_; 
v___f_3673_ = ((lean_object*)(l_Lean_Meta_Grind_mkSplitAnchorRefInfo___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getSplitCandidateAnchors(v___f_3673_, v_candidates_x3f_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, v_a_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_, v_a_3671_);
v___y_3674_ = _res.v0;
v___y_3675_ = _res.v1;
}
if (v___y_3675_ == 0)
{
lean_object* v_candidates_3676_; lean_object* v_numDigits_3677_; lean_object* v___y_3678_; uint8_t v___y_3679_; 
v_candidates_3676_ = lean_ctor_get(v___y_3674_, 0);
lean_inc_ref(v_candidates_3676_);
v_numDigits_3677_ = lean_ctor_get(v___y_3674_, 1);
lean_inc(v_numDigits_3677_);
lean_dec(v___y_3674_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitInfo_getAnchor(v_c_3660_, v_a_3663_, v_a_3664_, v_a_3665_, v_a_3666_, v_a_3667_, v_a_3668_, v_a_3669_, v_a_3670_, v_a_3671_);
v___y_3678_ = _res.v0;
v___y_3679_ = _res.v1;
}
if (v___y_3679_ == 0)
{
lean_object* v___x_3680_; lean_object* v___x_3681_; lean_object* v___x_3682_; lean_object* v___x_3683_; uint64_t v___x_3684_; lean_object* v___x_3685_; lean_object* v___x_3686_; size_t v_sz_3687_; size_t v___x_3688_; uint64_t v___x_3689_; lean_object* v___y_3690_; uint8_t v___y_3691_; 
v___x_3680_ = lean_unsigned_to_nat(64u);
v___x_3681_ = lean_unsigned_to_nat(4u);
v___x_3682_ = lean_nat_mul(v___x_3681_, v_numDigits_3677_);
v___x_3683_ = lean_nat_sub(v___x_3680_, v___x_3682_);
lean_dec(v___x_3682_);
v___x_3684_ = lean_uint64_of_nat(v___x_3683_);
lean_dec(v___x_3683_);
v___x_3685_ = lean_unsigned_to_nat(0u);
v___x_3686_ = ((lean_object*)(l_Lean_Meta_Grind_mkSplitAnchorRefInfo___closed__1));
v_sz_3687_ = lean_array_size(v_candidates_3676_);
v___x_3688_ = ((size_t)0ULL);
v___x_3689_ = lean_unbox_uint64(v___y_3678_);
lean_inc(v_numDigits_3677_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___redArg(v___x_3684_, v___x_3689_, v_c_3660_, v_numDigits_3677_, v_candidates_3676_, v_sz_3687_, v___x_3688_, v___x_3686_);
v___y_3690_ = _res.v0;
v___y_3691_ = _res.v1;
}
lean_dec_ref(v_candidates_3676_);
if (v___y_3691_ == 0)
{
lean_object* v_fst_3692_; 
v_fst_3692_ = lean_ctor_get(v___y_3690_, 0);
lean_inc(v_fst_3692_);
lean_dec(v___y_3690_);
if (!lean_is_scalar(v_fst_3692_))
{
lean_object* v_val_3696_; uint8_t v_tag_3697_; 
lean_dec(v___y_3678_);
lean_dec(v_numDigits_3677_);
v_val_3696_ = lean_ctor_get(v_fst_3692_, 0);
lean_inc(v_val_3696_);
lean_dec_ref_known(v_fst_3692_, 1);
v_tag_3697_ = 0;
struct lean_results_1 _res = {v_val_3696_, v_tag_3697_};
return _res;
}
else
{
lean_object* v___x_3693_; uint64_t v___x_3694_; uint8_t v_tag_3695_; 
v___x_3693_ = lean_alloc_ctor(0, 2, 8);
lean_ctor_set(v___x_3693_, 0, v_numDigits_3677_);
lean_ctor_set(v___x_3693_, 1, v___x_3685_);
v___x_3694_ = lean_unbox_uint64(v___y_3678_);
lean_dec(v___y_3678_);
lean_ctor_set_uint64(v___x_3693_, sizeof(void*)*2, v___x_3694_);
v_tag_3695_ = 0;
struct lean_results_1 _res = {v___x_3693_, v_tag_3695_};
return _res;
}
}
else
{
uint8_t v_tag_3698_; 
lean_dec(v___y_3678_);
lean_dec(v_numDigits_3677_);
v_tag_3698_ = 1;
struct lean_results_1 _res = {v___y_3690_, v_tag_3698_};
return _res;
}
}
else
{
uint8_t v_tag_3699_; 
lean_dec(v_numDigits_3677_);
lean_dec_ref(v_candidates_3676_);
v_tag_3699_ = 1;
struct lean_results_1 _res = {v___y_3678_, v_tag_3699_};
return _res;
}
}
else
{
uint8_t v_tag_3700_; 
v_tag_3700_ = 1;
struct lean_results_1 _res = {v___y_3674_, v_tag_3700_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_mkSplitAnchorRefInfo___boxed(lean_object* v_c_3701_, lean_object* v_candidates_x3f_3702_, lean_object* v_a_3703_, lean_object* v_a_3704_, lean_object* v_a_3705_, lean_object* v_a_3706_, lean_object* v_a_3707_, lean_object* v_a_3708_, lean_object* v_a_3709_, lean_object* v_a_3710_, lean_object* v_a_3711_, lean_object* v_a_3712_, lean_object* v_a_3713_){
_start:
{
lean_object* v_res_3714_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkSplitAnchorRefInfo(v_c_3701_, v_candidates_x3f_3702_, v_a_3703_, v_a_3704_, v_a_3705_, v_a_3706_, v_a_3707_, v_a_3708_, v_a_3709_, v_a_3710_, v_a_3711_, v_a_3712_);
v_res_3714_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3714_, 0, _res.v0);
}
lean_dec(v_a_3712_);
lean_dec_ref(v_a_3711_);
lean_dec(v_a_3710_);
lean_dec_ref(v_a_3709_);
lean_dec(v_a_3708_);
lean_dec_ref(v_a_3707_);
lean_dec(v_a_3706_);
lean_dec_ref(v_a_3705_);
lean_dec(v_a_3704_);
lean_dec(v_a_3703_);
lean_dec_ref(v_c_3701_);
return v_res_3714_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0(uint64_t v___x_3715_, uint64_t v_a_3716_, lean_object* v_c_3717_, lean_object* v_numDigits_3718_, lean_object* v_as_3719_, size_t v_sz_3720_, size_t v_i_3721_, lean_object* v_b_3722_, lean_object* v___y_3723_, lean_object* v___y_3724_, lean_object* v___y_3725_, lean_object* v___y_3726_, lean_object* v___y_3727_, lean_object* v___y_3728_, lean_object* v___y_3729_, lean_object* v___y_3730_, lean_object* v___y_3731_, lean_object* v___y_3732_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___redArg(v___x_3715_, v_a_3716_, v_c_3717_, v_numDigits_3718_, v_as_3719_, v_sz_3720_, v_i_3721_, v_b_3722_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0___boxed(lean_object** _args){
lean_object* v___x_3736_ = _args[0];
lean_object* v_a_3737_ = _args[1];
lean_object* v_c_3738_ = _args[2];
lean_object* v_numDigits_3739_ = _args[3];
lean_object* v_as_3740_ = _args[4];
lean_object* v_sz_3741_ = _args[5];
lean_object* v_i_3742_ = _args[6];
lean_object* v_b_3743_ = _args[7];
lean_object* v___y_3744_ = _args[8];
lean_object* v___y_3745_ = _args[9];
lean_object* v___y_3746_ = _args[10];
lean_object* v___y_3747_ = _args[11];
lean_object* v___y_3748_ = _args[12];
lean_object* v___y_3749_ = _args[13];
lean_object* v___y_3750_ = _args[14];
lean_object* v___y_3751_ = _args[15];
lean_object* v___y_3752_ = _args[16];
lean_object* v___y_3753_ = _args[17];
lean_object* v___y_3754_ = _args[18];
_start:
{
uint64_t v___x_6117__boxed_3755_; uint64_t v_a_6118__boxed_3756_; size_t v_sz_boxed_3757_; size_t v_i_boxed_3758_; lean_object* v_res_3759_; 
v___x_6117__boxed_3755_ = lean_unbox_uint64(v___x_3736_);
lean_dec_ref(v___x_3736_);
v_a_6118__boxed_3756_ = lean_unbox_uint64(v_a_3737_);
lean_dec_ref(v_a_3737_);
v_sz_boxed_3757_ = lean_unbox_usize(v_sz_3741_);
lean_dec(v_sz_3741_);
v_i_boxed_3758_ = lean_unbox_usize(v_i_3742_);
lean_dec(v_i_3742_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_mkSplitAnchorRefInfo_spec__0(v___x_6117__boxed_3755_, v_a_6118__boxed_3756_, v_c_3738_, v_numDigits_3739_, v_as_3740_, v_sz_boxed_3757_, v_i_boxed_3758_, v_b_3743_, v___y_3744_, v___y_3745_, v___y_3746_, v___y_3747_, v___y_3748_, v___y_3749_, v___y_3750_, v___y_3751_, v___y_3752_, v___y_3753_);
v_res_3759_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3759_, 0, _res.v0);
}
lean_dec(v___y_3753_);
lean_dec_ref(v___y_3752_);
lean_dec(v___y_3751_);
lean_dec_ref(v___y_3750_);
lean_dec(v___y_3749_);
lean_dec_ref(v___y_3748_);
lean_dec(v___y_3747_);
lean_dec_ref(v___y_3746_);
lean_dec(v___y_3745_);
lean_dec(v___y_3744_);
lean_dec_ref(v_as_3740_);
lean_dec_ref(v_c_3738_);
return v_res_3759_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg(lean_object* v_info_3784_, lean_object* v_a_3785_){
_start:
{
lean_object* v_numDigits_3787_; uint64_t v_anchor_3788_; lean_object* v_ordinal_3789_; lean_object* v___y_3790_; uint8_t v___y_3791_; 
v_numDigits_3787_ = lean_ctor_get(v_info_3784_, 0);
v_anchor_3788_ = lean_ctor_get_uint64(v_info_3784_, sizeof(void*)*2);
v_ordinal_3789_ = lean_ctor_get(v_info_3784_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkAnchorSyntax___redArg(v_numDigits_3787_, v_anchor_3788_, v_a_3785_);
v___y_3790_ = _res.v0;
v___y_3791_ = _res.v1;
}
if (v___y_3791_ == 0)
{
lean_object* v___x_3792_; uint8_t v___x_3793_; 
v___x_3792_ = lean_unsigned_to_nat(0u);
v___x_3793_ = lean_nat_dec_eq(v_ordinal_3789_, v___x_3792_);
if (v___x_3793_ == 0)
{
lean_object* v_ref_3794_; lean_object* v___x_3795_; lean_object* v___x_3796_; lean_object* v___x_3797_; lean_object* v___x_3798_; lean_object* v___x_3799_; lean_object* v___x_3800_; lean_object* v___x_3801_; lean_object* v___x_3802_; lean_object* v___x_3803_; lean_object* v___x_3804_; lean_object* v___x_3805_; lean_object* v___x_3806_; lean_object* v___x_3807_; lean_object* v___x_3808_; uint8_t v_tag_3809_; 
v_ref_3794_ = lean_ctor_get(v_a_3785_, 2);
v___x_3795_ = l_Lean_SourceInfo_fromRef(v_ref_3794_, v___x_3793_);
v___x_3796_ = ((lean_object*)(l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__2));
v___x_3797_ = ((lean_object*)(l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3));
lean_inc_n(v___x_3795_, 3);
v___x_3798_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3798_, 0, v___x_3795_);
lean_ctor_set(v___x_3798_, 1, v___x_3796_);
v___x_3799_ = ((lean_object*)(l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__5));
v___x_3800_ = ((lean_object*)(l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__6));
v___x_3801_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3801_, 0, v___x_3795_);
lean_ctor_set(v___x_3801_, 1, v___x_3800_);
v___x_3802_ = lean_unsigned_to_nat(1u);
v___x_3803_ = lean_nat_add(v_ordinal_3789_, v___x_3802_);
v___x_3804_ = l_Nat_reprFast(v___x_3803_);
lean_dec(v___x_3803_);
v___x_3805_ = lean_box(2);
v___x_3806_ = l_Lean_Syntax_mkNumLit(v___x_3804_, v___x_3805_);
v___x_3807_ = l_Lean_Syntax_node3(v___x_3795_, v___x_3799_, v___y_3790_, v___x_3801_, v___x_3806_);
v___x_3808_ = l_Lean_Syntax_node2(v___x_3795_, v___x_3797_, v___x_3798_, v___x_3807_);
v_tag_3809_ = 0;
struct lean_results_1 _res = {v___x_3808_, v_tag_3809_};
return _res;
}
else
{
lean_object* v_ref_3810_; uint8_t v___x_3811_; lean_object* v___x_3812_; lean_object* v___x_3813_; lean_object* v___x_3814_; lean_object* v___x_3815_; lean_object* v___x_3816_; lean_object* v___x_3817_; lean_object* v___x_3818_; uint8_t v_tag_3819_; 
v_ref_3810_ = lean_ctor_get(v_a_3785_, 2);
v___x_3811_ = 0;
v___x_3812_ = l_Lean_SourceInfo_fromRef(v_ref_3810_, v___x_3811_);
v___x_3813_ = ((lean_object*)(l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__2));
v___x_3814_ = ((lean_object*)(l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__3));
lean_inc_n(v___x_3812_, 2);
v___x_3815_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_3815_, 0, v___x_3812_);
lean_ctor_set(v___x_3815_, 1, v___x_3813_);
v___x_3816_ = ((lean_object*)(l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___closed__8));
v___x_3817_ = l_Lean_Syntax_node1(v___x_3812_, v___x_3816_, v___y_3790_);
v___x_3818_ = l_Lean_Syntax_node2(v___x_3812_, v___x_3814_, v___x_3815_, v___x_3817_);
v_tag_3819_ = 0;
struct lean_results_1 _res = {v___x_3818_, v_tag_3819_};
return _res;
}
}
else
{
struct lean_results_1 _res = {v___y_3790_, v___y_3791_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg___boxed(lean_object* v_info_3820_, lean_object* v_a_3821_, lean_object* v_a_3822_){
_start:
{
lean_object* v_res_3823_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg(v_info_3820_, v_a_3821_);
v_res_3823_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3823_, 0, _res.v0);
}
lean_dec_ref(v_a_3821_);
lean_dec_ref(v_info_3820_);
return v_res_3823_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax(lean_object* v_info_3824_, lean_object* v_a_3825_, lean_object* v_a_3826_){
_start:
{
return l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg(v_info_3824_, v_a_3825_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___boxed(lean_object* v_info_3830_, lean_object* v_a_3831_, lean_object* v_a_3832_, lean_object* v_a_3833_){
_start:
{
lean_object* v_res_3834_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax(v_info_3830_, v_a_3831_, v_a_3832_);
v_res_3834_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3834_, 0, _res.v0);
}
lean_dec(v_a_3832_);
lean_dec_ref(v_a_3831_);
lean_dec_ref(v_info_3830_);
return v_res_3834_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go(lean_object* v_proof_3847_, lean_object* v_a_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_){
_start:
{
lean_object* v___y_3854_; lean_object* v___y_3855_; lean_object* v___y_3856_; lean_object* v___y_3857_; lean_object* v_p_3867_; lean_object* v___y_3870_; uint8_t v___y_3871_; 
lean_inc_ref(v_proof_3847_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_proof_3847_, v_a_3849_);
v___y_3870_ = _res.v0;
v___y_3871_ = _res.v1;
}
if (v___y_3871_ == 0)
{
lean_object* v___x_3872_; uint8_t v___x_3873_; 
v___x_3872_ = l_Lean_Expr_cleanupAnnotations(v___y_3870_);
lean_dec(v___y_3870_);
v___x_3873_ = l_Lean_Expr_isApp(v___x_3872_);
if (v___x_3873_ == 0)
{
lean_dec_ref(v___x_3872_);
v___y_3854_ = v_a_3848_;
v___y_3855_ = v_a_3849_;
v___y_3856_ = v_a_3850_;
v___y_3857_ = v_a_3851_;
goto v___jp_3853_;
}
else
{
lean_object* v___x_3874_; uint8_t v___x_3875_; 
v___x_3874_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3872_);
v___x_3875_ = l_Lean_Expr_isApp(v___x_3874_);
if (v___x_3875_ == 0)
{
lean_dec_ref(v___x_3874_);
lean_dec_ref(v___x_3872_);
v___y_3854_ = v_a_3848_;
v___y_3855_ = v_a_3849_;
v___y_3856_ = v_a_3850_;
v___y_3857_ = v_a_3851_;
goto v___jp_3853_;
}
else
{
lean_object* v_arg_3876_; lean_object* v___x_3877_; lean_object* v___x_3878_; uint8_t v___x_3879_; 
v_arg_3876_ = lean_ctor_get(v___x_3872_, 1);
lean_inc_ref(v_arg_3876_);
lean_dec_ref(v___x_3872_);
v___x_3877_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3874_);
v___x_3878_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__1));
v___x_3879_ = l_Lean_Expr_isConstOf(v___x_3877_, v___x_3878_);
if (v___x_3879_ == 0)
{
lean_object* v___x_3880_; uint8_t v___x_3881_; 
lean_dec_ref(v___x_3874_);
v___x_3880_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__4));
v___x_3881_ = l_Lean_Expr_isConstOf(v___x_3877_, v___x_3880_);
if (v___x_3881_ == 0)
{
lean_object* v___x_3882_; uint8_t v___x_3883_; 
v___x_3882_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__6));
v___x_3883_ = l_Lean_Expr_isConstOf(v___x_3877_, v___x_3882_);
lean_dec_ref(v___x_3877_);
if (v___x_3883_ == 0)
{
lean_dec_ref(v_arg_3876_);
v___y_3854_ = v_a_3848_;
v___y_3855_ = v_a_3849_;
v___y_3856_ = v_a_3850_;
v___y_3857_ = v_a_3851_;
goto v___jp_3853_;
}
else
{
lean_dec_ref(v_proof_3847_);
v_p_3867_ = v_arg_3876_;
goto v___jp_3866_;
}
}
else
{
lean_dec_ref(v___x_3877_);
lean_dec_ref(v_proof_3847_);
v_p_3867_ = v_arg_3876_;
goto v___jp_3866_;
}
}
else
{
lean_object* v_arg_3884_; uint8_t v___x_3885_; 
lean_dec_ref(v___x_3877_);
lean_dec_ref(v_proof_3847_);
v_arg_3884_ = lean_ctor_get(v___x_3874_, 1);
lean_inc_ref(v_arg_3884_);
lean_dec_ref(v___x_3874_);
v___x_3885_ = l_Lean_Expr_isFalse(v_arg_3884_);
lean_dec_ref(v_arg_3884_);
if (v___x_3885_ == 0)
{
lean_object* v___x_3886_; uint8_t v_tag_3887_; 
lean_dec_ref(v_arg_3876_);
v___x_3886_ = lean_box(0);
v_tag_3887_ = 0;
struct lean_results_1 _res = {v___x_3886_, v_tag_3887_};
return _res;
}
else
{
lean_object* v___x_3888_; uint8_t v_tag_3889_; 
v___x_3888_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3888_, 0, v_arg_3876_);
v_tag_3889_ = 0;
struct lean_results_1 _res = {v___x_3888_, v_tag_3889_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3890_; 
lean_dec_ref(v_proof_3847_);
v_tag_3890_ = 1;
struct lean_results_1 _res = {v___y_3870_, v_tag_3890_};
return _res;
}
v___jp_3853_:
{
if (lean_ptr_tag(v_proof_3847_) == 6)
{
lean_object* v_body_3858_; uint8_t v___x_3859_; 
v_body_3858_ = lean_ctor_get(v_proof_3847_, 2);
lean_inc_ref(v_body_3858_);
lean_dec_ref_known(v_proof_3847_, 3);
v___x_3859_ = l_Lean_Expr_hasLooseBVars(v_body_3858_);
if (v___x_3859_ == 0)
{
v_proof_3847_ = v_body_3858_;
v_a_3848_ = v___y_3854_;
v_a_3849_ = v___y_3855_;
v_a_3850_ = v___y_3856_;
v_a_3851_ = v___y_3857_;
goto _start;
}
else
{
lean_object* v___x_3862_; uint8_t v_tag_3863_; 
lean_dec_ref(v_body_3858_);
v___x_3862_ = lean_box(0);
v_tag_3863_ = 0;
struct lean_results_1 _res = {v___x_3862_, v_tag_3863_};
return _res;
}
}
else
{
lean_object* v___x_3864_; uint8_t v_tag_3865_; 
lean_dec_ref(v_proof_3847_);
v___x_3864_ = lean_box(0);
v_tag_3865_ = 0;
struct lean_results_1 _res = {v___x_3864_, v_tag_3865_};
return _res;
}
}
v___jp_3866_:
{
lean_object* v___x_3868_; uint8_t v_tag_3869_; 
v___x_3868_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3868_, 0, v_p_3867_);
v_tag_3869_ = 0;
struct lean_results_1 _res = {v___x_3868_, v_tag_3869_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___boxed(lean_object* v_proof_3891_, lean_object* v_a_3892_, lean_object* v_a_3893_, lean_object* v_a_3894_, lean_object* v_a_3895_, lean_object* v_a_3896_){
_start:
{
lean_object* v_res_3897_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go(v_proof_3891_, v_a_3892_, v_a_3893_, v_a_3894_, v_a_3895_);
v_res_3897_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3897_, 0, _res.v0);
}
lean_dec(v_a_3895_);
lean_dec_ref(v_a_3894_);
lean_dec(v_a_3893_);
lean_dec_ref(v_a_3892_);
return v_res_3897_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___redArg(lean_object* v_e_3898_, lean_object* v___y_3899_){
_start:
{
uint8_t v___x_3901_; 
v___x_3901_ = l_Lean_Expr_hasMVar(v_e_3898_);
if (v___x_3901_ == 0)
{
uint8_t v_tag_3902_; 
v_tag_3902_ = 0;
struct lean_results_1 _res = {v_e_3898_, v_tag_3902_};
return _res;
}
else
{
lean_object* v___x_3903_; lean_object* v_mctx_3904_; lean_object* v___x_3905_; lean_object* v_fst_3906_; lean_object* v_snd_3907_; lean_object* v___x_3908_; lean_object* v_cache_3909_; lean_object* v_zetaDeltaFVarIds_3910_; lean_object* v_postponed_3911_; lean_object* v_diag_3912_; lean_object* v___x_3914_; uint8_t v_isShared_3915_; uint8_t v_isSharedCheck_3921_; 
v___x_3903_ = lean_st_ref_get(v___y_3899_);
v_mctx_3904_ = lean_ctor_get(v___x_3903_, 0);
lean_inc_ref(v_mctx_3904_);
lean_dec(v___x_3903_);
v___x_3905_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_3898_, v_mctx_3904_);
v_fst_3906_ = lean_ctor_get(v___x_3905_, 0);
lean_inc(v_fst_3906_);
v_snd_3907_ = lean_ctor_get(v___x_3905_, 1);
lean_inc(v_snd_3907_);
lean_dec_ref(v___x_3905_);
v___x_3908_ = lean_st_ref_take(v___y_3899_);
v_cache_3909_ = lean_ctor_get(v___x_3908_, 1);
v_zetaDeltaFVarIds_3910_ = lean_ctor_get(v___x_3908_, 2);
v_postponed_3911_ = lean_ctor_get(v___x_3908_, 3);
v_diag_3912_ = lean_ctor_get(v___x_3908_, 4);
v_isSharedCheck_3921_ = !lean_is_exclusive(v___x_3908_);
if (v_isSharedCheck_3921_ == 0)
{
lean_object* v_unused_3922_; 
v_unused_3922_ = lean_ctor_get(v___x_3908_, 0);
lean_dec(v_unused_3922_);
v___x_3914_ = v___x_3908_;
v_isShared_3915_ = v_isSharedCheck_3921_;
goto v_resetjp_3913_;
}
else
{
lean_inc(v_diag_3912_);
lean_inc(v_postponed_3911_);
lean_inc(v_zetaDeltaFVarIds_3910_);
lean_inc(v_cache_3909_);
lean_dec(v___x_3908_);
v___x_3914_ = lean_box(0);
v_isShared_3915_ = v_isSharedCheck_3921_;
goto v_resetjp_3913_;
}
v_resetjp_3913_:
{
lean_object* v___x_3917_; 
if (v_isShared_3915_ == 0)
{
lean_ctor_set(v___x_3914_, 0, v_snd_3907_);
v___x_3917_ = v___x_3914_;
goto v_reusejp_3916_;
}
else
{
lean_object* v_reuseFailAlloc_3920_; 
v_reuseFailAlloc_3920_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_3920_, 0, v_snd_3907_);
lean_ctor_set(v_reuseFailAlloc_3920_, 1, v_cache_3909_);
lean_ctor_set(v_reuseFailAlloc_3920_, 2, v_zetaDeltaFVarIds_3910_);
lean_ctor_set(v_reuseFailAlloc_3920_, 3, v_postponed_3911_);
lean_ctor_set(v_reuseFailAlloc_3920_, 4, v_diag_3912_);
v___x_3917_ = v_reuseFailAlloc_3920_;
goto v_reusejp_3916_;
}
v_reusejp_3916_:
{
lean_object* v___x_3918_; uint8_t v_tag_3919_; 
v___x_3918_ = lean_st_ref_put(v___y_3899_, v___x_3917_);
v_tag_3919_ = 0;
struct lean_results_1 _res = {v_fst_3906_, v_tag_3919_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___redArg___boxed(lean_object* v_e_3923_, lean_object* v___y_3924_, lean_object* v___y_3925_){
_start:
{
lean_object* v_res_3926_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___redArg(v_e_3923_, v___y_3924_);
v_res_3926_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3926_, 0, _res.v0);
}
lean_dec(v___y_3924_);
return v_res_3926_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0(lean_object* v_e_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_){
_start:
{
return l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___redArg(v_e_3927_, v___y_3929_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___boxed(lean_object* v_e_3935_, lean_object* v___y_3936_, lean_object* v___y_3937_, lean_object* v___y_3938_, lean_object* v___y_3939_, lean_object* v___y_3940_){
_start:
{
lean_object* v_res_3941_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0(v_e_3935_, v___y_3936_, v___y_3937_, v___y_3938_, v___y_3939_);
v_res_3941_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3941_, 0, _res.v0);
}
lean_dec(v___y_3939_);
lean_dec_ref(v___y_3938_);
lean_dec(v___y_3937_);
lean_dec_ref(v___y_3936_);
return v_res_3941_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___redArg(lean_object* v_mvarId_3942_, lean_object* v_x_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_){
_start:
{
lean_object* v___y_3949_; uint8_t v___y_3950_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3942_, v_x_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_);
v___y_3949_ = _res.v0;
v___y_3950_ = _res.v1;
}
if (v___y_3950_ == 0)
{
uint8_t v_tag_3951_; 
v_tag_3951_ = 0;
struct lean_results_1 _res = {v___y_3949_, v_tag_3951_};
return _res;
}
else
{
uint8_t v_tag_3952_; 
v_tag_3952_ = 1;
struct lean_results_1 _res = {v___y_3949_, v_tag_3952_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___redArg___boxed(lean_object* v_mvarId_3953_, lean_object* v_x_3954_, lean_object* v___y_3955_, lean_object* v___y_3956_, lean_object* v___y_3957_, lean_object* v___y_3958_, lean_object* v___y_3959_){
_start:
{
lean_object* v_res_3960_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___redArg(v_mvarId_3953_, v_x_3954_, v___y_3955_, v___y_3956_, v___y_3957_, v___y_3958_);
v_res_3960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3960_, 0, _res.v0);
}
lean_dec(v___y_3958_);
lean_dec_ref(v___y_3957_);
lean_dec(v___y_3956_);
lean_dec_ref(v___y_3955_);
return v_res_3960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1(lean_object* v_00_u03b1_3961_, lean_object* v_mvarId_3962_, lean_object* v_x_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___redArg(v_mvarId_3962_, v_x_3963_, v___y_3964_, v___y_3965_, v___y_3966_, v___y_3967_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___boxed(lean_object* v_00_u03b1_3971_, lean_object* v_mvarId_3972_, lean_object* v_x_3973_, lean_object* v___y_3974_, lean_object* v___y_3975_, lean_object* v___y_3976_, lean_object* v___y_3977_, lean_object* v___y_3978_){
_start:
{
lean_object* v_res_3979_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1(v_00_u03b1_3971_, v_mvarId_3972_, v_x_3973_, v___y_3974_, v___y_3975_, v___y_3976_, v___y_3977_);
v_res_3979_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3979_, 0, _res.v0);
}
lean_dec(v___y_3977_);
lean_dec_ref(v___y_3976_);
lean_dec(v___y_3975_);
lean_dec_ref(v___y_3974_);
return v_res_3979_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f___lam__0(lean_object* v___x_3980_, lean_object* v___y_3981_, lean_object* v___y_3982_, lean_object* v___y_3983_, lean_object* v___y_3984_){
_start:
{
lean_object* v___y_3986_; uint8_t v___y_3987_; uint8_t v___x_3988_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__0___redArg(v___x_3980_, v___y_3982_);
v___y_3986_ = _res.v0;
v___y_3987_ = _res.v1;
}
v___x_3988_ = l_Lean_Expr_hasSyntheticSorry(v___y_3986_);
if (v___x_3988_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go(v___y_3986_, v___y_3981_, v___y_3982_, v___y_3983_, v___y_3984_);
}
else
{
lean_object* v___x_3991_; uint8_t v_tag_3992_; 
lean_dec(v___y_3986_);
v___x_3991_ = lean_box(0);
v_tag_3992_ = 0;
struct lean_results_1 _res = {v___x_3991_, v_tag_3992_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f___lam__0___boxed(lean_object* v___x_3993_, lean_object* v___y_3994_, lean_object* v___y_3995_, lean_object* v___y_3996_, lean_object* v___y_3997_, lean_object* v___y_3998_){
_start:
{
lean_object* v_res_3999_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f___lam__0(v___x_3993_, v___y_3994_, v___y_3995_, v___y_3996_, v___y_3997_);
v_res_3999_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3999_, 0, _res.v0);
}
lean_dec(v___y_3997_);
lean_dec_ref(v___y_3996_);
lean_dec(v___y_3995_);
lean_dec_ref(v___y_3994_);
return v_res_3999_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(lean_object* v_mvarId_4000_, lean_object* v_a_4001_, lean_object* v_a_4002_, lean_object* v_a_4003_, lean_object* v_a_4004_){
_start:
{
lean_object* v___x_4006_; lean_object* v___f_4007_; 
lean_inc(v_mvarId_4000_);
v___x_4006_ = l_Lean_mkMVar(v_mvarId_4000_);
v___f_4007_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f___lam__0___boxed), 6, 1);
lean_closure_set(v___f_4007_, 0, v___x_4006_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_spec__1___redArg(v_mvarId_4000_, v___f_4007_, v_a_4001_, v_a_4002_, v_a_4003_, v_a_4004_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f___boxed(lean_object* v_mvarId_4010_, lean_object* v_a_4011_, lean_object* v_a_4012_, lean_object* v_a_4013_, lean_object* v_a_4014_, lean_object* v_a_4015_){
_start:
{
lean_object* v_res_4016_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(v_mvarId_4010_, v_a_4011_, v_a_4012_, v_a_4013_, v_a_4014_);
v_res_4016_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4016_, 0, _res.v0);
}
lean_dec(v_a_4014_);
lean_dec_ref(v_a_4013_);
lean_dec(v_a_4012_);
lean_dec_ref(v_a_4011_);
return v_res_4016_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback___redArg(lean_object* v_mvarId_4017_, lean_object* v_a_4018_, lean_object* v_a_4019_, lean_object* v_a_4020_, lean_object* v_a_4021_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(v_mvarId_4017_, v_a_4018_, v_a_4019_, v_a_4020_, v_a_4021_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback___redArg___boxed(lean_object* v_mvarId_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_){
_start:
{
lean_object* v_res_4031_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback___redArg(v_mvarId_4025_, v_a_4026_, v_a_4027_, v_a_4028_, v_a_4029_);
v_res_4031_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4031_, 0, _res.v0);
}
lean_dec(v_a_4029_);
lean_dec_ref(v_a_4028_);
lean_dec(v_a_4027_);
lean_dec_ref(v_a_4026_);
return v_res_4031_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback(lean_object* v_mvarId_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_, lean_object* v_a_4035_, lean_object* v_a_4036_, lean_object* v_a_4037_, lean_object* v_a_4038_, lean_object* v_a_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(v_mvarId_4032_, v_a_4038_, v_a_4039_, v_a_4040_, v_a_4041_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback___boxed(lean_object* v_mvarId_4045_, lean_object* v_a_4046_, lean_object* v_a_4047_, lean_object* v_a_4048_, lean_object* v_a_4049_, lean_object* v_a_4050_, lean_object* v_a_4051_, lean_object* v_a_4052_, lean_object* v_a_4053_, lean_object* v_a_4054_, lean_object* v_a_4055_){
_start:
{
lean_object* v_res_4056_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_fallback(v_mvarId_4045_, v_a_4046_, v_a_4047_, v_a_4048_, v_a_4049_, v_a_4050_, v_a_4051_, v_a_4052_, v_a_4053_, v_a_4054_);
v_res_4056_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4056_, 0, _res.v0);
}
lean_dec(v_a_4054_);
lean_dec_ref(v_a_4053_);
lean_dec(v_a_4052_);
lean_dec_ref(v_a_4051_);
lean_dec(v_a_4050_);
lean_dec_ref(v_a_4049_);
lean_dec(v_a_4048_);
lean_dec_ref(v_a_4047_);
lean_dec(v_a_4046_);
return v_res_4056_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_lambdaBody(lean_object* v_a_4057_, lean_object* v_a_4058_){
_start:
{
lean_object* v_zero_4059_; uint8_t v_isZero_4060_; 
v_zero_4059_ = lean_unsigned_to_nat(0u);
v_isZero_4060_ = lean_nat_dec_eq(v_a_4057_, v_zero_4059_);
if (v_isZero_4060_ == 0)
{
if (lean_ptr_tag(v_a_4058_) == 6)
{
lean_object* v_body_4061_; lean_object* v_one_4062_; lean_object* v_n_4063_; 
v_body_4061_ = lean_ctor_get(v_a_4058_, 2);
v_one_4062_ = lean_unsigned_to_nat(1u);
v_n_4063_ = lean_nat_sub(v_a_4057_, v_one_4062_);
lean_dec(v_a_4057_);
v_a_4057_ = v_n_4063_;
v_a_4058_ = v_body_4061_;
goto _start;
}
else
{
lean_dec(v_a_4057_);
lean_inc_ref(v_a_4058_);
return v_a_4058_;
}
}
else
{
lean_dec(v_a_4057_);
lean_inc_ref(v_a_4058_);
return v_a_4058_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_lambdaBody___boxed(lean_object* v_a_4065_, lean_object* v_a_4066_){
_start:
{
lean_object* v_res_4067_; 
v_res_4067_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_lambdaBody(v_a_4065_, v_a_4066_);
lean_dec_ref(v_a_4066_);
return v_res_4067_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___redArg(lean_object* v_mvarId_4068_, lean_object* v___y_4069_){
_start:
{
lean_object* v___x_4071_; lean_object* v_mctx_4072_; lean_object* v___x_4073_; uint8_t v_tag_4074_; 
v___x_4071_ = lean_st_ref_get(v___y_4069_);
v_mctx_4072_ = lean_ctor_get(v___x_4071_, 0);
lean_inc_ref(v_mctx_4072_);
lean_dec(v___x_4071_);
v___x_4073_ = l_Lean_MetavarContext_getDelayedMVarAssignmentCore_x3f(v_mctx_4072_, v_mvarId_4068_);
lean_dec_ref(v_mctx_4072_);
v_tag_4074_ = 0;
struct lean_results_1 _res = {v___x_4073_, v_tag_4074_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___redArg___boxed(lean_object* v_mvarId_4075_, lean_object* v___y_4076_, lean_object* v___y_4077_){
_start:
{
lean_object* v_res_4078_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___redArg(v_mvarId_4075_, v___y_4076_);
v_res_4078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4078_, 0, _res.v0);
}
lean_dec(v___y_4076_);
lean_dec(v_mvarId_4075_);
return v_res_4078_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1(lean_object* v_mvarId_4079_, lean_object* v___y_4080_, lean_object* v___y_4081_, lean_object* v___y_4082_, lean_object* v___y_4083_, lean_object* v___y_4084_, lean_object* v___y_4085_, lean_object* v___y_4086_, lean_object* v___y_4087_, lean_object* v___y_4088_){
_start:
{
return l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___redArg(v_mvarId_4079_, v___y_4086_);
}
}
LEAN_EXPORT lean_object* l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___boxed(lean_object* v_mvarId_4092_, lean_object* v___y_4093_, lean_object* v___y_4094_, lean_object* v___y_4095_, lean_object* v___y_4096_, lean_object* v___y_4097_, lean_object* v___y_4098_, lean_object* v___y_4099_, lean_object* v___y_4100_, lean_object* v___y_4101_, lean_object* v___y_4102_){
_start:
{
lean_object* v_res_4103_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1(v_mvarId_4092_, v___y_4093_, v___y_4094_, v___y_4095_, v___y_4096_, v___y_4097_, v___y_4098_, v___y_4099_, v___y_4100_, v___y_4101_);
v_res_4103_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4103_, 0, _res.v0);
}
lean_dec(v___y_4101_);
lean_dec_ref(v___y_4100_);
lean_dec(v___y_4099_);
lean_dec_ref(v___y_4098_);
lean_dec(v___y_4097_);
lean_dec_ref(v___y_4096_);
lean_dec(v___y_4095_);
lean_dec_ref(v___y_4094_);
lean_dec(v___y_4093_);
lean_dec(v_mvarId_4092_);
return v_res_4103_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___redArg(lean_object* v_mvarId_4104_, lean_object* v___y_4105_){
_start:
{
lean_object* v___x_4107_; lean_object* v_mctx_4108_; lean_object* v___x_4109_; uint8_t v_tag_4110_; 
v___x_4107_ = lean_st_ref_get(v___y_4105_);
v_mctx_4108_ = lean_ctor_get(v___x_4107_, 0);
lean_inc_ref(v_mctx_4108_);
lean_dec(v___x_4107_);
v___x_4109_ = l_Lean_MetavarContext_getExprAssignmentCore_x3f(v_mctx_4108_, v_mvarId_4104_);
lean_dec_ref(v_mctx_4108_);
v_tag_4110_ = 0;
struct lean_results_1 _res = {v___x_4109_, v_tag_4110_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___redArg___boxed(lean_object* v_mvarId_4111_, lean_object* v___y_4112_, lean_object* v___y_4113_){
_start:
{
lean_object* v_res_4114_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___redArg(v_mvarId_4111_, v___y_4112_);
v_res_4114_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4114_, 0, _res.v0);
}
lean_dec(v___y_4112_);
lean_dec(v_mvarId_4111_);
return v_res_4114_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4(lean_object* v_mvarId_4115_, lean_object* v___y_4116_, lean_object* v___y_4117_, lean_object* v___y_4118_, lean_object* v___y_4119_, lean_object* v___y_4120_, lean_object* v___y_4121_, lean_object* v___y_4122_, lean_object* v___y_4123_, lean_object* v___y_4124_){
_start:
{
return l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___redArg(v_mvarId_4115_, v___y_4122_);
}
}
LEAN_EXPORT lean_object* l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___boxed(lean_object* v_mvarId_4128_, lean_object* v___y_4129_, lean_object* v___y_4130_, lean_object* v___y_4131_, lean_object* v___y_4132_, lean_object* v___y_4133_, lean_object* v___y_4134_, lean_object* v___y_4135_, lean_object* v___y_4136_, lean_object* v___y_4137_, lean_object* v___y_4138_){
_start:
{
lean_object* v_res_4139_; 
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4(v_mvarId_4128_, v___y_4129_, v___y_4130_, v___y_4131_, v___y_4132_, v___y_4133_, v___y_4134_, v___y_4135_, v___y_4136_, v___y_4137_);
v_res_4139_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4139_, 0, _res.v0);
}
lean_dec(v___y_4137_);
lean_dec_ref(v___y_4136_);
lean_dec(v___y_4135_);
lean_dec_ref(v___y_4134_);
lean_dec(v___y_4133_);
lean_dec_ref(v___y_4132_);
lean_dec(v___y_4131_);
lean_dec_ref(v___y_4130_);
lean_dec(v___y_4129_);
lean_dec(v_mvarId_4128_);
return v_res_4139_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__0(lean_object* v___x_4140_, lean_object* v_x_4141_){
_start:
{
if (!lean_is_scalar(v_x_4141_))
{
lean_object* v_head_4143_; lean_object* v_tail_4144_; lean_object* v_fst_4145_; lean_object* v_snd_4146_; lean_object* v___x_4147_; lean_object* v___x_4148_; lean_object* v___x_4149_; lean_object* v___x_4150_; uint8_t v___x_4151_; 
v_head_4143_ = lean_ctor_get(v_x_4141_, 0);
v_tail_4144_ = lean_ctor_get(v_x_4141_, 1);
v_fst_4145_ = lean_ctor_get(v_head_4143_, 0);
v_snd_4146_ = lean_ctor_get(v_head_4143_, 1);
v___x_4147_ = lean_unsigned_to_nat(1u);
v___x_4148_ = lean_nat_sub(v___x_4140_, v___x_4147_);
v___x_4149_ = lean_nat_sub(v___x_4148_, v_snd_4146_);
lean_dec(v___x_4148_);
v___x_4150_ = l_Lean_mkBVar(v___x_4149_);
v___x_4151_ = lean_expr_eqv(v_fst_4145_, v___x_4150_);
lean_dec_ref(v___x_4150_);
if (v___x_4151_ == 0)
{
return v___x_4151_;
}
else
{
v_x_4141_ = v_tail_4144_;
goto _start;
}
}
else
{
uint8_t v___x_4142_; 
v___x_4142_ = 1;
return v___x_4142_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__0___boxed(lean_object* v___x_4153_, lean_object* v_x_4154_){
_start:
{
uint8_t v_res_4155_; lean_object* v_r_4156_; 
v_res_4155_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__0(v___x_4153_, v_x_4154_);
lean_dec(v_x_4154_);
lean_dec(v___x_4153_);
v_r_4156_ = lean_box(v_res_4155_);
return v_r_4156_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___redArg(lean_object* v_k_4157_, lean_object* v_t_4158_){
_start:
{
if (!lean_is_scalar(v_t_4158_))
{
lean_object* v_k_4159_; lean_object* v_l_4160_; lean_object* v_r_4161_; uint8_t v___x_4162_; 
v_k_4159_ = lean_ctor_get(v_t_4158_, 1);
v_l_4160_ = lean_ctor_get(v_t_4158_, 3);
v_r_4161_ = lean_ctor_get(v_t_4158_, 4);
v___x_4162_ = l___private_Lean_Data_Name_0__Lean_Name_quickCmpImpl(v_k_4157_, v_k_4159_);
switch(v___x_4162_)
{
case 0:
{
v_t_4158_ = v_l_4160_;
goto _start;
}
case 1:
{
uint8_t v___x_4164_; 
v___x_4164_ = 1;
return v___x_4164_;
}
case 2:
{
v_t_4158_ = v_r_4161_;
goto _start;
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v___x_4166_; 
v___x_4166_ = 0;
return v___x_4166_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___redArg___boxed(lean_object* v_k_4167_, lean_object* v_t_4168_){
_start:
{
uint8_t v_res_4169_; lean_object* v_r_4170_; 
v_res_4169_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___redArg(v_k_4167_, v_t_4168_);
lean_dec(v_t_4168_);
lean_dec(v_k_4167_);
v_r_4170_ = lean_box(v_res_4169_);
return v_r_4170_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__3(lean_object* v_a_4171_, lean_object* v_as_4172_, size_t v_i_4173_, size_t v_stop_4174_){
_start:
{
uint8_t v___x_4175_; 
v___x_4175_ = lean_usize_dec_eq(v_i_4173_, v_stop_4174_);
if (v___x_4175_ == 0)
{
lean_object* v_fvars_4176_; lean_object* v___x_4177_; lean_object* v___x_4178_; uint8_t v___x_4179_; 
v_fvars_4176_ = lean_ctor_get(v_a_4171_, 0);
v___x_4177_ = lean_array_uget_borrowed(v_as_4172_, v_i_4173_);
v___x_4178_ = l_Lean_Expr_fvarId_x21(v___x_4177_);
v___x_4179_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___redArg(v___x_4178_, v_fvars_4176_);
lean_dec(v___x_4178_);
if (v___x_4179_ == 0)
{
size_t v___x_4180_; size_t v___x_4181_; 
v___x_4180_ = ((size_t)1ULL);
v___x_4181_ = lean_usize_add(v_i_4173_, v___x_4180_);
v_i_4173_ = v___x_4181_;
goto _start;
}
else
{
return v___x_4179_;
}
}
else
{
uint8_t v___x_4183_; 
v___x_4183_ = 0;
return v___x_4183_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__3___boxed(lean_object* v_a_4184_, lean_object* v_as_4185_, lean_object* v_i_4186_, lean_object* v_stop_4187_){
_start:
{
size_t v_i_boxed_4188_; size_t v_stop_boxed_4189_; uint8_t v_res_4190_; lean_object* v_r_4191_; 
v_i_boxed_4188_ = lean_unbox_usize(v_i_4186_);
lean_dec(v_i_4186_);
v_stop_boxed_4189_ = lean_unbox_usize(v_stop_4187_);
lean_dec(v_stop_4187_);
v_res_4190_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__3(v_a_4184_, v_as_4185_, v_i_boxed_4188_, v_stop_boxed_4189_);
lean_dec_ref(v_as_4185_);
lean_dec_ref(v_a_4184_);
v_r_4191_ = lean_box(v_res_4190_);
return v_r_4191_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go(lean_object* v_mvarId_4194_, lean_object* v_proof_4195_, lean_object* v_a_4196_, lean_object* v_a_4197_, lean_object* v_a_4198_, lean_object* v_a_4199_, lean_object* v_a_4200_, lean_object* v_a_4201_, lean_object* v_a_4202_, lean_object* v_a_4203_, lean_object* v_a_4204_){
_start:
{
lean_object* v_p_4207_; lean_object* v___y_4211_; lean_object* v___y_4212_; lean_object* v___y_4213_; lean_object* v___y_4214_; lean_object* v___y_4215_; lean_object* v___y_4216_; lean_object* v___y_4217_; lean_object* v___y_4218_; lean_object* v___y_4219_; lean_object* v___y_4220_; lean_object* v___y_4221_; lean_object* v___y_4222_; lean_object* v_proof_4261_; lean_object* v___y_4263_; lean_object* v___y_4264_; lean_object* v___y_4265_; lean_object* v___y_4266_; lean_object* v___y_4267_; lean_object* v___y_4268_; lean_object* v___y_4269_; lean_object* v___y_4270_; lean_object* v___y_4271_; lean_object* v___y_4288_; lean_object* v___y_4289_; lean_object* v___y_4290_; lean_object* v___y_4291_; lean_object* v___y_4292_; lean_object* v___y_4293_; lean_object* v___y_4294_; lean_object* v___y_4295_; lean_object* v___y_4296_; lean_object* v___x_4318_; 
v_proof_4261_ = l_Lean_Expr_headBeta(v_proof_4195_);
lean_dec_ref(v_proof_4195_);
v___x_4318_ = l_Lean_Expr_getAppFn(v_proof_4261_);
if (lean_ptr_tag(v___x_4318_) == 2)
{
lean_object* v_mvarId_4319_; lean_object* v___y_4320_; uint8_t v___y_4321_; 
v_mvarId_4319_ = lean_ctor_get(v___x_4318_, 0);
lean_inc(v_mvarId_4319_);
lean_dec_ref_known(v___x_4318_, 1);
{
struct lean_results_1 _res = l_Lean_getExprMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__4___redArg(v_mvarId_4319_, v_a_4202_);
v___y_4320_ = _res.v0;
v___y_4321_ = _res.v1;
}
lean_dec(v_mvarId_4319_);
if (v___y_4321_ == 0)
{
if (lean_obj_tag(v___y_4320_) == 1)
{
lean_object* v_val_4322_; lean_object* v___y_4324_; uint8_t v___x_4328_; 
v_val_4322_ = lean_ctor_get(v___y_4320_, 0);
lean_inc(v_val_4322_);
lean_dec_ref_known(v___y_4320_, 1);
v___x_4328_ = l_Lean_Expr_isApp(v_proof_4261_);
if (v___x_4328_ == 0)
{
lean_object* v___x_4329_; 
lean_dec_ref(v_proof_4261_);
v___x_4329_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go___closed__0));
v___y_4324_ = v___x_4329_;
goto v___jp_4323_;
}
else
{
lean_object* v___x_4330_; lean_object* v___x_4331_; 
v___x_4330_ = l_Lean_Expr_getAppNumArgs(v_proof_4261_);
v___x_4331_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4330_, v_proof_4261_);
lean_dec_ref(v_proof_4261_);
lean_dec(v___x_4330_);
v___y_4324_ = v___x_4331_;
goto v___jp_4323_;
}
v___jp_4323_:
{
lean_object* v___x_4325_; 
v___x_4325_ = l_Lean_Expr_beta(v_val_4322_, v___y_4324_);
v_proof_4195_ = v___x_4325_;
goto _start;
}
}
else
{
lean_dec(v___y_4320_);
v___y_4288_ = v_a_4196_;
v___y_4289_ = v_a_4197_;
v___y_4290_ = v_a_4198_;
v___y_4291_ = v_a_4199_;
v___y_4292_ = v_a_4200_;
v___y_4293_ = v_a_4201_;
v___y_4294_ = v_a_4202_;
v___y_4295_ = v_a_4203_;
v___y_4296_ = v_a_4204_;
goto v___jp_4287_;
}
}
else
{
lean_dec_ref(v_proof_4261_);
lean_dec(v_mvarId_4194_);
struct lean_results_1 _res = {v___y_4320_, v___y_4321_};
return _res;
}
}
else
{
lean_dec_ref(v___x_4318_);
v___y_4288_ = v_a_4196_;
v___y_4289_ = v_a_4197_;
v___y_4290_ = v_a_4198_;
v___y_4291_ = v_a_4199_;
v___y_4292_ = v_a_4200_;
v___y_4293_ = v_a_4201_;
v___y_4294_ = v_a_4202_;
v___y_4295_ = v_a_4203_;
v___y_4296_ = v_a_4204_;
goto v___jp_4287_;
}
v___jp_4206_:
{
lean_object* v___x_4208_; uint8_t v_tag_4209_; 
v___x_4208_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4208_, 0, v_p_4207_);
v_tag_4209_ = 0;
struct lean_results_1 _res = {v___x_4208_, v_tag_4209_};
return _res;
}
v___jp_4210_:
{
lean_object* v___x_4223_; uint8_t v___x_4224_; 
v___x_4223_ = lean_array_get_size(v___y_4222_);
v___x_4224_ = lean_nat_dec_eq(v___x_4223_, v___y_4214_);
if (v___x_4224_ == 0)
{
lean_dec_ref(v___y_4222_);
lean_dec(v___y_4219_);
lean_dec(v___y_4214_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(v_mvarId_4194_, v___y_4213_, v___y_4216_, v___y_4217_, v___y_4211_);
}
else
{
lean_object* v___x_4227_; lean_object* v___x_4228_; lean_object* v___x_4229_; uint8_t v___x_4230_; 
v___x_4227_ = lean_array_to_list(v___y_4222_);
v___x_4228_ = lean_unsigned_to_nat(0u);
v___x_4229_ = l_List_zipIdxTR___redArg(v___x_4227_, v___x_4228_);
v___x_4230_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__0(v___y_4214_, v___x_4229_);
lean_dec(v___x_4229_);
if (v___x_4230_ == 0)
{
lean_dec(v___y_4219_);
lean_dec(v___y_4214_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(v_mvarId_4194_, v___y_4213_, v___y_4216_, v___y_4217_, v___y_4211_);
}
else
{
lean_object* v___y_4233_; uint8_t v___y_4234_; 
{
struct lean_results_1 _res = l_Lean_getDelayedMVarAssignment_x3f___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__1___redArg(v___y_4219_, v___y_4216_);
v___y_4233_ = _res.v0;
v___y_4234_ = _res.v1;
}
lean_dec(v___y_4219_);
if (v___y_4234_ == 0)
{
if (lean_obj_tag(v___y_4233_) == 1)
{
lean_object* v_val_4235_; lean_object* v_fvars_4236_; lean_object* v_mvarIdPending_4237_; lean_object* v___x_4238_; uint8_t v___x_4239_; 
v_val_4235_ = lean_ctor_get(v___y_4233_, 0);
lean_inc(v_val_4235_);
lean_dec_ref_known(v___y_4233_, 1);
v_fvars_4236_ = lean_ctor_get(v_val_4235_, 0);
lean_inc_ref(v_fvars_4236_);
v_mvarIdPending_4237_ = lean_ctor_get(v_val_4235_, 1);
lean_inc(v_mvarIdPending_4237_);
lean_dec(v_val_4235_);
v___x_4238_ = lean_array_get_size(v_fvars_4236_);
v___x_4239_ = lean_nat_dec_eq(v___x_4238_, v___y_4214_);
lean_dec(v___y_4214_);
if (v___x_4239_ == 0)
{
lean_dec(v_mvarIdPending_4237_);
lean_dec_ref(v_fvars_4236_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(v_mvarId_4194_, v___y_4213_, v___y_4216_, v___y_4217_, v___y_4211_);
}
else
{
lean_object* v___x_4242_; lean_object* v___y_4243_; uint8_t v___y_4244_; 
v___x_4242_ = l_Lean_mkMVar(v_mvarIdPending_4237_);
lean_inc_ref(v___x_4242_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getProofInfo(v___x_4242_, v___y_4220_, v___y_4212_, v___y_4215_, v___y_4221_, v___y_4218_, v___y_4213_, v___y_4216_, v___y_4217_, v___y_4211_);
v___y_4243_ = _res.v0;
v___y_4244_ = _res.v1;
}
if (v___y_4244_ == 0)
{
uint8_t v___x_4245_; 
v___x_4245_ = lean_nat_dec_lt(v___x_4228_, v___x_4238_);
if (v___x_4245_ == 0)
{
lean_dec(v___y_4243_);
lean_dec_ref(v_fvars_4236_);
v_proof_4195_ = v___x_4242_;
v_a_4196_ = v___y_4220_;
v_a_4197_ = v___y_4212_;
v_a_4198_ = v___y_4215_;
v_a_4199_ = v___y_4221_;
v_a_4200_ = v___y_4218_;
v_a_4201_ = v___y_4213_;
v_a_4202_ = v___y_4216_;
v_a_4203_ = v___y_4217_;
v_a_4204_ = v___y_4211_;
goto _start;
}
else
{
if (v___x_4245_ == 0)
{
lean_dec(v___y_4243_);
lean_dec_ref(v_fvars_4236_);
v_proof_4195_ = v___x_4242_;
v_a_4196_ = v___y_4220_;
v_a_4197_ = v___y_4212_;
v_a_4198_ = v___y_4215_;
v_a_4199_ = v___y_4221_;
v_a_4200_ = v___y_4218_;
v_a_4201_ = v___y_4213_;
v_a_4202_ = v___y_4216_;
v_a_4203_ = v___y_4217_;
v_a_4204_ = v___y_4211_;
goto _start;
}
else
{
size_t v___x_4250_; size_t v___x_4251_; uint8_t v___x_4252_; 
v___x_4250_ = ((size_t)0ULL);
v___x_4251_ = lean_usize_of_nat(v___x_4238_);
v___x_4252_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__3(v___y_4243_, v_fvars_4236_, v___x_4250_, v___x_4251_);
lean_dec_ref(v_fvars_4236_);
lean_dec(v___y_4243_);
if (v___x_4252_ == 0)
{
v_proof_4195_ = v___x_4242_;
v_a_4196_ = v___y_4220_;
v_a_4197_ = v___y_4212_;
v_a_4198_ = v___y_4215_;
v_a_4199_ = v___y_4221_;
v_a_4200_ = v___y_4218_;
v_a_4201_ = v___y_4213_;
v_a_4202_ = v___y_4216_;
v_a_4203_ = v___y_4217_;
v_a_4204_ = v___y_4211_;
goto _start;
}
else
{
lean_object* v___x_4255_; uint8_t v_tag_4256_; 
lean_dec_ref(v___x_4242_);
lean_dec(v_mvarId_4194_);
v___x_4255_ = lean_box(0);
v_tag_4256_ = 0;
struct lean_results_1 _res = {v___x_4255_, v_tag_4256_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4257_; 
lean_dec_ref(v___x_4242_);
lean_dec_ref(v_fvars_4236_);
lean_dec(v_mvarId_4194_);
v_tag_4257_ = 1;
struct lean_results_1 _res = {v___y_4243_, v_tag_4257_};
return _res;
}
}
}
else
{
lean_dec(v___y_4233_);
lean_dec(v___y_4214_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(v_mvarId_4194_, v___y_4213_, v___y_4216_, v___y_4217_, v___y_4211_);
}
}
else
{
uint8_t v_tag_4260_; 
lean_dec(v___y_4214_);
lean_dec(v_mvarId_4194_);
v_tag_4260_ = 1;
struct lean_results_1 _res = {v___y_4233_, v_tag_4260_};
return _res;
}
}
}
}
v___jp_4262_:
{
if (lean_ptr_tag(v_proof_4261_) == 6)
{
lean_object* v___x_4272_; lean_object* v___x_4273_; uint8_t v___x_4274_; 
v___x_4272_ = l_Lean_Expr_getNumHeadLambdas(v_proof_4261_);
lean_inc(v___x_4272_);
v___x_4273_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_lambdaBody(v___x_4272_, v_proof_4261_);
lean_dec_ref_known(v_proof_4261_, 3);
v___x_4274_ = l_Lean_Expr_hasLooseBVars(v___x_4273_);
if (v___x_4274_ == 0)
{
lean_dec(v___x_4272_);
v_proof_4195_ = v___x_4273_;
v_a_4196_ = v___y_4263_;
v_a_4197_ = v___y_4264_;
v_a_4198_ = v___y_4265_;
v_a_4199_ = v___y_4266_;
v_a_4200_ = v___y_4267_;
v_a_4201_ = v___y_4268_;
v_a_4202_ = v___y_4269_;
v_a_4203_ = v___y_4270_;
v_a_4204_ = v___y_4271_;
goto _start;
}
else
{
lean_object* v___x_4277_; 
v___x_4277_ = l_Lean_Expr_getAppFn(v___x_4273_);
if (lean_ptr_tag(v___x_4277_) == 2)
{
lean_object* v_mvarId_4278_; uint8_t v___x_4279_; 
v_mvarId_4278_ = lean_ctor_get(v___x_4277_, 0);
lean_inc(v_mvarId_4278_);
lean_dec_ref_known(v___x_4277_, 1);
v___x_4279_ = l_Lean_Expr_isApp(v___x_4273_);
if (v___x_4279_ == 0)
{
lean_object* v___x_4280_; 
lean_dec_ref(v___x_4273_);
v___x_4280_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go___closed__0));
v___y_4211_ = v___y_4271_;
v___y_4212_ = v___y_4264_;
v___y_4213_ = v___y_4268_;
v___y_4214_ = v___x_4272_;
v___y_4215_ = v___y_4265_;
v___y_4216_ = v___y_4269_;
v___y_4217_ = v___y_4270_;
v___y_4218_ = v___y_4267_;
v___y_4219_ = v_mvarId_4278_;
v___y_4220_ = v___y_4263_;
v___y_4221_ = v___y_4266_;
v___y_4222_ = v___x_4280_;
goto v___jp_4210_;
}
else
{
lean_object* v___x_4281_; lean_object* v___x_4282_; 
v___x_4281_ = l_Lean_Expr_getAppNumArgs(v___x_4273_);
v___x_4282_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_4281_, v___x_4273_);
lean_dec_ref(v___x_4273_);
lean_dec(v___x_4281_);
v___y_4211_ = v___y_4271_;
v___y_4212_ = v___y_4264_;
v___y_4213_ = v___y_4268_;
v___y_4214_ = v___x_4272_;
v___y_4215_ = v___y_4265_;
v___y_4216_ = v___y_4269_;
v___y_4217_ = v___y_4270_;
v___y_4218_ = v___y_4267_;
v___y_4219_ = v_mvarId_4278_;
v___y_4220_ = v___y_4263_;
v___y_4221_ = v___y_4266_;
v___y_4222_ = v___x_4282_;
goto v___jp_4210_;
}
}
else
{
lean_dec_ref(v___x_4277_);
lean_dec_ref(v___x_4273_);
lean_dec(v___x_4272_);
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f(v_mvarId_4194_, v___y_4268_, v___y_4269_, v___y_4270_, v___y_4271_);
}
}
}
else
{
lean_object* v___x_4285_; uint8_t v_tag_4286_; 
lean_dec_ref(v_proof_4261_);
lean_dec(v_mvarId_4194_);
v___x_4285_ = lean_box(0);
v_tag_4286_ = 0;
struct lean_results_1 _res = {v___x_4285_, v_tag_4286_};
return _res;
}
}
v___jp_4287_:
{
lean_object* v___y_4297_; uint8_t v___y_4298_; 
lean_inc_ref(v_proof_4261_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_proof_4261_, v___y_4294_);
v___y_4297_ = _res.v0;
v___y_4298_ = _res.v1;
}
if (v___y_4298_ == 0)
{
lean_object* v___x_4299_; uint8_t v___x_4300_; 
v___x_4299_ = l_Lean_Expr_cleanupAnnotations(v___y_4297_);
lean_dec(v___y_4297_);
v___x_4300_ = l_Lean_Expr_isApp(v___x_4299_);
if (v___x_4300_ == 0)
{
lean_dec_ref(v___x_4299_);
v___y_4263_ = v___y_4288_;
v___y_4264_ = v___y_4289_;
v___y_4265_ = v___y_4290_;
v___y_4266_ = v___y_4291_;
v___y_4267_ = v___y_4292_;
v___y_4268_ = v___y_4293_;
v___y_4269_ = v___y_4294_;
v___y_4270_ = v___y_4295_;
v___y_4271_ = v___y_4296_;
goto v___jp_4262_;
}
else
{
lean_object* v___x_4301_; uint8_t v___x_4302_; 
v___x_4301_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4299_);
v___x_4302_ = l_Lean_Expr_isApp(v___x_4301_);
if (v___x_4302_ == 0)
{
lean_dec_ref(v___x_4301_);
lean_dec_ref(v___x_4299_);
v___y_4263_ = v___y_4288_;
v___y_4264_ = v___y_4289_;
v___y_4265_ = v___y_4290_;
v___y_4266_ = v___y_4291_;
v___y_4267_ = v___y_4292_;
v___y_4268_ = v___y_4293_;
v___y_4269_ = v___y_4294_;
v___y_4270_ = v___y_4295_;
v___y_4271_ = v___y_4296_;
goto v___jp_4262_;
}
else
{
lean_object* v_arg_4303_; lean_object* v___x_4304_; lean_object* v___x_4305_; uint8_t v___x_4306_; 
v_arg_4303_ = lean_ctor_get(v___x_4299_, 1);
lean_inc_ref(v_arg_4303_);
lean_dec_ref(v___x_4299_);
v___x_4304_ = l_Lean_Expr_appFnCleanup___redArg(v___x_4301_);
v___x_4305_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__1));
v___x_4306_ = l_Lean_Expr_isConstOf(v___x_4304_, v___x_4305_);
if (v___x_4306_ == 0)
{
lean_object* v___x_4307_; uint8_t v___x_4308_; 
lean_dec_ref(v___x_4301_);
v___x_4307_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__4));
v___x_4308_ = l_Lean_Expr_isConstOf(v___x_4304_, v___x_4307_);
if (v___x_4308_ == 0)
{
lean_object* v___x_4309_; uint8_t v___x_4310_; 
v___x_4309_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProofEager_x3f_go___closed__6));
v___x_4310_ = l_Lean_Expr_isConstOf(v___x_4304_, v___x_4309_);
lean_dec_ref(v___x_4304_);
if (v___x_4310_ == 0)
{
lean_dec_ref(v_arg_4303_);
v___y_4263_ = v___y_4288_;
v___y_4264_ = v___y_4289_;
v___y_4265_ = v___y_4290_;
v___y_4266_ = v___y_4291_;
v___y_4267_ = v___y_4292_;
v___y_4268_ = v___y_4293_;
v___y_4269_ = v___y_4294_;
v___y_4270_ = v___y_4295_;
v___y_4271_ = v___y_4296_;
goto v___jp_4262_;
}
else
{
lean_dec_ref(v_proof_4261_);
lean_dec(v_mvarId_4194_);
v_p_4207_ = v_arg_4303_;
goto v___jp_4206_;
}
}
else
{
lean_dec_ref(v___x_4304_);
lean_dec_ref(v_proof_4261_);
lean_dec(v_mvarId_4194_);
v_p_4207_ = v_arg_4303_;
goto v___jp_4206_;
}
}
else
{
lean_object* v_arg_4311_; uint8_t v___x_4312_; 
lean_dec_ref(v___x_4304_);
lean_dec_ref(v_proof_4261_);
lean_dec(v_mvarId_4194_);
v_arg_4311_ = lean_ctor_get(v___x_4301_, 1);
lean_inc_ref(v_arg_4311_);
lean_dec_ref(v___x_4301_);
v___x_4312_ = l_Lean_Expr_isFalse(v_arg_4311_);
lean_dec_ref(v_arg_4311_);
if (v___x_4312_ == 0)
{
lean_object* v___x_4313_; uint8_t v_tag_4314_; 
lean_dec_ref(v_arg_4303_);
v___x_4313_ = lean_box(0);
v_tag_4314_ = 0;
struct lean_results_1 _res = {v___x_4313_, v_tag_4314_};
return _res;
}
else
{
lean_object* v___x_4315_; uint8_t v_tag_4316_; 
v___x_4315_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4315_, 0, v_arg_4303_);
v_tag_4316_ = 0;
struct lean_results_1 _res = {v___x_4315_, v_tag_4316_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_4317_; 
lean_dec_ref(v_proof_4261_);
lean_dec(v_mvarId_4194_);
v_tag_4317_ = 1;
struct lean_results_1 _res = {v___y_4297_, v_tag_4317_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go___boxed(lean_object* v_mvarId_4332_, lean_object* v_proof_4333_, lean_object* v_a_4334_, lean_object* v_a_4335_, lean_object* v_a_4336_, lean_object* v_a_4337_, lean_object* v_a_4338_, lean_object* v_a_4339_, lean_object* v_a_4340_, lean_object* v_a_4341_, lean_object* v_a_4342_, lean_object* v_a_4343_){
_start:
{
lean_object* v_res_4344_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go(v_mvarId_4332_, v_proof_4333_, v_a_4334_, v_a_4335_, v_a_4336_, v_a_4337_, v_a_4338_, v_a_4339_, v_a_4340_, v_a_4341_, v_a_4342_);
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
return v_res_4344_;
}
}
LEAN_EXPORT uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2(lean_object* v_00_u03b2_4345_, lean_object* v_k_4346_, lean_object* v_t_4347_){
_start:
{
uint8_t v___x_4348_; 
v___x_4348_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___redArg(v_k_4346_, v_t_4347_);
return v___x_4348_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2___boxed(lean_object* v_00_u03b2_4349_, lean_object* v_k_4350_, lean_object* v_t_4351_){
_start:
{
uint8_t v_res_4352_; lean_object* v_r_4353_; 
v_res_4352_ = l_Std_DTreeMap_Internal_Impl_contains___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go_spec__2(v_00_u03b2_4349_, v_k_4350_, v_t_4351_);
lean_dec(v_t_4351_);
lean_dec(v_k_4350_);
v_r_4353_ = lean_box(v_res_4352_);
return v_r_4353_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg___lam__0(lean_object* v_x_4354_, lean_object* v___y_4355_, lean_object* v___y_4356_, lean_object* v___y_4357_, lean_object* v___y_4358_, lean_object* v___y_4359_, lean_object* v___y_4360_, lean_object* v___y_4361_, lean_object* v___y_4362_, lean_object* v___y_4363_){
_start:
{
lean_object* v___x_4365_; 
lean_inc(v___y_4359_);
lean_inc_ref(v___y_4358_);
lean_inc(v___y_4357_);
lean_inc_ref(v___y_4356_);
lean_inc(v___y_4355_);
v___x_4365_ = lean_apply_10(v_x_4354_, v___y_4355_, v___y_4356_, v___y_4357_, v___y_4358_, v___y_4359_, v___y_4360_, v___y_4361_, v___y_4362_, v___y_4363_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4365_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4365_);
lean_dec_ref(v___x_4365_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg___lam__0___boxed(lean_object* v_x_4366_, lean_object* v___y_4367_, lean_object* v___y_4368_, lean_object* v___y_4369_, lean_object* v___y_4370_, lean_object* v___y_4371_, lean_object* v___y_4372_, lean_object* v___y_4373_, lean_object* v___y_4374_, lean_object* v___y_4375_, lean_object* v___y_4376_){
_start:
{
lean_object* v_res_4377_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg___lam__0(v_x_4366_, v___y_4367_, v___y_4368_, v___y_4369_, v___y_4370_, v___y_4371_, v___y_4372_, v___y_4373_, v___y_4374_, v___y_4375_);
v_res_4377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4377_, 0, _res.v0);
}
lean_dec(v___y_4371_);
lean_dec_ref(v___y_4370_);
lean_dec(v___y_4369_);
lean_dec_ref(v___y_4368_);
lean_dec(v___y_4367_);
return v_res_4377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(lean_object* v_mvarId_4378_, lean_object* v_x_4379_, lean_object* v___y_4380_, lean_object* v___y_4381_, lean_object* v___y_4382_, lean_object* v___y_4383_, lean_object* v___y_4384_, lean_object* v___y_4385_, lean_object* v___y_4386_, lean_object* v___y_4387_, lean_object* v___y_4388_){
_start:
{
lean_object* v___f_4390_; lean_object* v___y_4391_; uint8_t v___y_4392_; 
lean_inc(v___y_4384_);
lean_inc_ref(v___y_4383_);
lean_inc(v___y_4382_);
lean_inc_ref(v___y_4381_);
lean_inc(v___y_4380_);
v___f_4390_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_4390_, 0, v_x_4379_);
lean_closure_set(v___f_4390_, 1, v___y_4380_);
lean_closure_set(v___f_4390_, 2, v___y_4381_);
lean_closure_set(v___f_4390_, 3, v___y_4382_);
lean_closure_set(v___f_4390_, 4, v___y_4383_);
lean_closure_set(v___f_4390_, 5, v___y_4384_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_4378_, v___f_4390_, v___y_4385_, v___y_4386_, v___y_4387_, v___y_4388_);
v___y_4391_ = _res.v0;
v___y_4392_ = _res.v1;
}
if (v___y_4392_ == 0)
{
struct lean_results_1 _res = {v___y_4391_, v___y_4392_};
return _res;
}
else
{
uint8_t v_tag_4393_; 
v_tag_4393_ = 1;
struct lean_results_1 _res = {v___y_4391_, v_tag_4393_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg___boxed(lean_object* v_mvarId_4394_, lean_object* v_x_4395_, lean_object* v___y_4396_, lean_object* v___y_4397_, lean_object* v___y_4398_, lean_object* v___y_4399_, lean_object* v___y_4400_, lean_object* v___y_4401_, lean_object* v___y_4402_, lean_object* v___y_4403_, lean_object* v___y_4404_, lean_object* v___y_4405_){
_start:
{
lean_object* v_res_4406_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(v_mvarId_4394_, v_x_4395_, v___y_4396_, v___y_4397_, v___y_4398_, v___y_4399_, v___y_4400_, v___y_4401_, v___y_4402_, v___y_4403_, v___y_4404_);
v_res_4406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4406_, 0, _res.v0);
}
lean_dec(v___y_4404_);
lean_dec_ref(v___y_4403_);
lean_dec(v___y_4402_);
lean_dec_ref(v___y_4401_);
lean_dec(v___y_4400_);
lean_dec_ref(v___y_4399_);
lean_dec(v___y_4398_);
lean_dec_ref(v___y_4397_);
lean_dec(v___y_4396_);
return v_res_4406_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0(lean_object* v_00_u03b1_4407_, lean_object* v_mvarId_4408_, lean_object* v_x_4409_, lean_object* v___y_4410_, lean_object* v___y_4411_, lean_object* v___y_4412_, lean_object* v___y_4413_, lean_object* v___y_4414_, lean_object* v___y_4415_, lean_object* v___y_4416_, lean_object* v___y_4417_, lean_object* v___y_4418_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(v_mvarId_4408_, v_x_4409_, v___y_4410_, v___y_4411_, v___y_4412_, v___y_4413_, v___y_4414_, v___y_4415_, v___y_4416_, v___y_4417_, v___y_4418_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___boxed(lean_object* v_00_u03b1_4422_, lean_object* v_mvarId_4423_, lean_object* v_x_4424_, lean_object* v___y_4425_, lean_object* v___y_4426_, lean_object* v___y_4427_, lean_object* v___y_4428_, lean_object* v___y_4429_, lean_object* v___y_4430_, lean_object* v___y_4431_, lean_object* v___y_4432_, lean_object* v___y_4433_, lean_object* v___y_4434_){
_start:
{
lean_object* v_res_4435_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0(v_00_u03b1_4422_, v_mvarId_4423_, v_x_4424_, v___y_4425_, v___y_4426_, v___y_4427_, v___y_4428_, v___y_4429_, v___y_4430_, v___y_4431_, v___y_4432_, v___y_4433_);
v_res_4435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4435_, 0, _res.v0);
}
lean_dec(v___y_4433_);
lean_dec_ref(v___y_4432_);
lean_dec(v___y_4431_);
lean_dec_ref(v___y_4430_);
lean_dec(v___y_4429_);
lean_dec_ref(v___y_4428_);
lean_dec(v___y_4427_);
lean_dec_ref(v___y_4426_);
lean_dec(v___y_4425_);
return v_res_4435_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f___lam__0(lean_object* v___x_4436_, lean_object* v_mvarId_4437_, lean_object* v___y_4438_, lean_object* v___y_4439_, lean_object* v___y_4440_, lean_object* v___y_4441_, lean_object* v___y_4442_, lean_object* v___y_4443_, lean_object* v___y_4444_, lean_object* v___y_4445_, lean_object* v___y_4446_){
_start:
{
lean_object* v___y_4448_; uint8_t v___y_4449_; 
lean_inc_ref(v___x_4436_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getProofInfo(v___x_4436_, v___y_4438_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
v___y_4448_ = _res.v0;
v___y_4449_ = _res.v1;
}
if (v___y_4449_ == 0)
{
uint8_t v_hasSorry_4453_; 
v_hasSorry_4453_ = lean_ctor_get_uint8(v___y_4448_, sizeof(void*)*1);
if (v_hasSorry_4453_ == 0)
{
uint8_t v_hasUnassigned_4454_; 
v_hasUnassigned_4454_ = lean_ctor_get_uint8(v___y_4448_, sizeof(void*)*1 + 1);
lean_dec(v___y_4448_);
if (v_hasUnassigned_4454_ == 0)
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_go(v_mvarId_4437_, v___x_4436_, v___y_4438_, v___y_4439_, v___y_4440_, v___y_4441_, v___y_4442_, v___y_4443_, v___y_4444_, v___y_4445_, v___y_4446_);
}
else
{
lean_dec(v_mvarId_4437_);
lean_dec_ref(v___x_4436_);
goto v___jp_4450_;
}
}
else
{
lean_dec(v___y_4448_);
lean_dec(v_mvarId_4437_);
lean_dec_ref(v___x_4436_);
goto v___jp_4450_;
}
v___jp_4450_:
{
lean_object* v___x_4451_; uint8_t v_tag_4452_; 
v___x_4451_ = lean_box(0);
v_tag_4452_ = 0;
struct lean_results_1 _res = {v___x_4451_, v_tag_4452_};
return _res;
}
}
else
{
uint8_t v_tag_4457_; 
lean_dec(v_mvarId_4437_);
lean_dec_ref(v___x_4436_);
v_tag_4457_ = 1;
struct lean_results_1 _res = {v___y_4448_, v_tag_4457_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f___lam__0___boxed(lean_object* v___x_4458_, lean_object* v_mvarId_4459_, lean_object* v___y_4460_, lean_object* v___y_4461_, lean_object* v___y_4462_, lean_object* v___y_4463_, lean_object* v___y_4464_, lean_object* v___y_4465_, lean_object* v___y_4466_, lean_object* v___y_4467_, lean_object* v___y_4468_, lean_object* v___y_4469_){
_start:
{
lean_object* v_res_4470_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f___lam__0(v___x_4458_, v_mvarId_4459_, v___y_4460_, v___y_4461_, v___y_4462_, v___y_4463_, v___y_4464_, v___y_4465_, v___y_4466_, v___y_4467_, v___y_4468_);
v_res_4470_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4470_, 0, _res.v0);
}
lean_dec(v___y_4468_);
lean_dec_ref(v___y_4467_);
lean_dec(v___y_4466_);
lean_dec_ref(v___y_4465_);
lean_dec(v___y_4464_);
lean_dec_ref(v___y_4463_);
lean_dec(v___y_4462_);
lean_dec_ref(v___y_4461_);
lean_dec(v___y_4460_);
return v_res_4470_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f(lean_object* v_mvarId_4471_, lean_object* v_a_4472_, lean_object* v_a_4473_, lean_object* v_a_4474_, lean_object* v_a_4475_, lean_object* v_a_4476_, lean_object* v_a_4477_, lean_object* v_a_4478_, lean_object* v_a_4479_, lean_object* v_a_4480_){
_start:
{
lean_object* v___x_4482_; lean_object* v___f_4483_; 
lean_inc_n(v_mvarId_4471_, 2);
v___x_4482_ = l_Lean_mkMVar(v_mvarId_4471_);
v___f_4483_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f___lam__0___boxed), 12, 2);
lean_closure_set(v___f_4483_, 0, v___x_4482_);
lean_closure_set(v___f_4483_, 1, v_mvarId_4471_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(v_mvarId_4471_, v___f_4483_, v_a_4472_, v_a_4473_, v_a_4474_, v_a_4475_, v_a_4476_, v_a_4477_, v_a_4478_, v_a_4479_, v_a_4480_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f___boxed(lean_object* v_mvarId_4486_, lean_object* v_a_4487_, lean_object* v_a_4488_, lean_object* v_a_4489_, lean_object* v_a_4490_, lean_object* v_a_4491_, lean_object* v_a_4492_, lean_object* v_a_4493_, lean_object* v_a_4494_, lean_object* v_a_4495_, lean_object* v_a_4496_){
_start:
{
lean_object* v_res_4497_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f(v_mvarId_4486_, v_a_4487_, v_a_4488_, v_a_4489_, v_a_4490_, v_a_4491_, v_a_4492_, v_a_4493_, v_a_4494_, v_a_4495_);
v_res_4497_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4497_, 0, _res.v0);
}
lean_dec(v_a_4495_);
lean_dec_ref(v_a_4494_);
lean_dec(v_a_4493_);
lean_dec_ref(v_a_4492_);
lean_dec(v_a_4491_);
lean_dec_ref(v_a_4490_);
lean_dec(v_a_4489_);
lean_dec_ref(v_a_4488_);
lean_dec(v_a_4487_);
return v_res_4497_;
}
}
LEAN_EXPORT uint8_t l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0(lean_object* v_x_4519_){
_start:
{
if (!lean_is_scalar(v_x_4519_))
{
lean_object* v_head_4521_; lean_object* v_tail_4522_; lean_object* v___x_4523_; uint8_t v___x_4524_; 
v_head_4521_ = lean_ctor_get(v_x_4519_, 0);
lean_inc_n(v_head_4521_, 2);
v_tail_4522_ = lean_ctor_get(v_x_4519_, 1);
lean_inc(v_tail_4522_);
lean_dec_ref_known(v_x_4519_, 2);
v___x_4523_ = ((lean_object*)(l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__1));
v___x_4524_ = l_Lean_Syntax_isOfKind(v_head_4521_, v___x_4523_);
if (v___x_4524_ == 0)
{
lean_object* v___x_4525_; uint8_t v___x_4526_; 
v___x_4525_ = ((lean_object*)(l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__3));
lean_inc(v_head_4521_);
v___x_4526_ = l_Lean_Syntax_isOfKind(v_head_4521_, v___x_4525_);
if (v___x_4526_ == 0)
{
lean_dec(v_head_4521_);
v_x_4519_ = v_tail_4522_;
goto _start;
}
else
{
lean_object* v___x_4528_; lean_object* v___x_4529_; lean_object* v___x_4530_; uint8_t v___x_4531_; 
v___x_4528_ = lean_unsigned_to_nat(1u);
v___x_4529_ = l_Lean_Syntax_getArg(v_head_4521_, v___x_4528_);
lean_dec(v_head_4521_);
v___x_4530_ = ((lean_object*)(l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5));
v___x_4531_ = l_Lean_Syntax_isOfKind(v___x_4529_, v___x_4530_);
if (v___x_4531_ == 0)
{
v_x_4519_ = v_tail_4522_;
goto _start;
}
else
{
lean_dec(v_tail_4522_);
return v___x_4524_;
}
}
}
else
{
lean_object* v___x_4533_; lean_object* v___x_4534_; lean_object* v___x_4535_; uint8_t v___x_4536_; 
v___x_4533_ = lean_unsigned_to_nat(3u);
v___x_4534_ = l_Lean_Syntax_getArg(v_head_4521_, v___x_4533_);
lean_dec(v_head_4521_);
v___x_4535_ = ((lean_object*)(l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___closed__5));
v___x_4536_ = l_Lean_Syntax_isOfKind(v___x_4534_, v___x_4535_);
if (v___x_4536_ == 0)
{
v_x_4519_ = v_tail_4522_;
goto _start;
}
else
{
uint8_t v___x_4538_; 
lean_dec(v_tail_4522_);
v___x_4538_ = 0;
return v___x_4538_;
}
}
}
else
{
uint8_t v___x_4520_; 
v___x_4520_ = 1;
return v___x_4520_;
}
}
}
LEAN_EXPORT lean_object* l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0___boxed(lean_object* v_x_4539_){
_start:
{
uint8_t v_res_4540_; lean_object* v_r_4541_; 
v_res_4540_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0(v_x_4539_);
v_r_4541_ = lean_box(v_res_4540_);
return v_r_4541_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq(lean_object* v_seq_4542_){
_start:
{
uint8_t v___x_4543_; 
v___x_4543_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0(v_seq_4542_);
return v___x_4543_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq___boxed(lean_object* v_seq_4544_){
_start:
{
uint8_t v_res_4545_; lean_object* v_r_4546_; 
v_res_4545_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq(v_seq_4544_);
v_r_4546_ = lean_box(v_res_4545_);
return v_r_4546_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg(lean_object* v_seq_4562_, lean_object* v_a_4563_){
_start:
{
if (!lean_is_scalar(v_seq_4562_))
{
lean_object* v_tail_4573_; 
v_tail_4573_ = lean_ctor_get(v_seq_4562_, 1);
if (lean_obj_tag(v_tail_4573_) == 0)
{
lean_object* v_head_4574_; uint8_t v_tag_4575_; 
v_head_4574_ = lean_ctor_get(v_seq_4562_, 0);
lean_inc(v_head_4574_);
lean_dec_ref_known(v_seq_4562_, 2);
v_tag_4575_ = 0;
struct lean_results_1 _res = {v_head_4574_, v_tag_4575_};
return _res;
}
else
{
lean_object* v_head_4576_; lean_object* v___x_4578_; uint8_t v_isShared_4579_; uint8_t v_isSharedCheck_4592_; 
lean_inc(v_tail_4573_);
v_head_4576_ = lean_ctor_get(v_seq_4562_, 0);
v_isSharedCheck_4592_ = !lean_is_exclusive(v_seq_4562_);
if (v_isSharedCheck_4592_ == 0)
{
lean_object* v_unused_4593_; 
v_unused_4593_ = lean_ctor_get(v_seq_4562_, 1);
lean_dec(v_unused_4593_);
v___x_4578_ = v_seq_4562_;
v_isShared_4579_ = v_isSharedCheck_4592_;
goto v_resetjp_4577_;
}
else
{
lean_inc(v_head_4576_);
lean_dec(v_seq_4562_);
v___x_4578_ = lean_box(0);
v_isShared_4579_ = v_isSharedCheck_4592_;
goto v_resetjp_4577_;
}
v_resetjp_4577_:
{
lean_object* v___y_4580_; uint8_t v___y_4581_; lean_object* v_ref_4582_; uint8_t v___x_4583_; lean_object* v___x_4584_; lean_object* v___x_4585_; lean_object* v___x_4586_; lean_object* v___x_4588_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg(v_tail_4573_, v_a_4563_);
v___y_4580_ = _res.v0;
v___y_4581_ = _res.v1;
}
v_ref_4582_ = lean_ctor_get(v_a_4563_, 2);
v___x_4583_ = 0;
v___x_4584_ = l_Lean_SourceInfo_fromRef(v_ref_4582_, v___x_4583_);
v___x_4585_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3));
v___x_4586_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__4));
lean_inc(v___x_4584_);
if (v_isShared_4579_ == 0)
{
lean_ctor_set_tag(v___x_4578_, 2);
lean_ctor_set(v___x_4578_, 1, v___x_4586_);
lean_ctor_set(v___x_4578_, 0, v___x_4584_);
v___x_4588_ = v___x_4578_;
goto v_reusejp_4587_;
}
else
{
lean_object* v_reuseFailAlloc_4591_; 
v_reuseFailAlloc_4591_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4591_, 0, v___x_4584_);
lean_ctor_set(v_reuseFailAlloc_4591_, 1, v___x_4586_);
v___x_4588_ = v_reuseFailAlloc_4591_;
goto v_reusejp_4587_;
}
v_reusejp_4587_:
{
lean_object* v___x_4589_; uint8_t v_tag_4590_; 
v___x_4589_ = l_Lean_Syntax_node3(v___x_4584_, v___x_4585_, v_head_4576_, v___x_4588_, v___y_4580_);
v_tag_4590_ = 0;
struct lean_results_1 _res = {v___x_4589_, v_tag_4590_};
return _res;
}
}
}
}
else
{
lean_object* v_ref_4565_; uint8_t v___x_4566_; lean_object* v___x_4567_; lean_object* v___x_4568_; lean_object* v___x_4569_; lean_object* v___x_4570_; lean_object* v___x_4571_; uint8_t v_tag_4572_; 
v_ref_4565_ = lean_ctor_get(v_a_4563_, 2);
v___x_4566_ = 0;
v___x_4567_ = l_Lean_SourceInfo_fromRef(v_ref_4565_, v___x_4566_);
v___x_4568_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__0));
v___x_4569_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__1));
lean_inc(v___x_4567_);
v___x_4570_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4570_, 0, v___x_4567_);
lean_ctor_set(v___x_4570_, 1, v___x_4568_);
v___x_4571_ = l_Lean_Syntax_node1(v___x_4567_, v___x_4569_, v___x_4570_);
v_tag_4572_ = 0;
struct lean_results_1 _res = {v___x_4571_, v_tag_4572_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___boxed(lean_object* v_seq_4594_, lean_object* v_a_4595_, lean_object* v_a_4596_){
_start:
{
lean_object* v_res_4597_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg(v_seq_4594_, v_a_4595_);
v_res_4597_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4597_, 0, _res.v0);
}
lean_dec_ref(v_a_4595_);
return v_res_4597_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq(lean_object* v_seq_4598_, lean_object* v_a_4599_, lean_object* v_a_4600_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg(v_seq_4598_, v_a_4599_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___boxed(lean_object* v_seq_4604_, lean_object* v_a_4605_, lean_object* v_a_4606_, lean_object* v_a_4607_){
_start:
{
lean_object* v_res_4608_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq(v_seq_4604_, v_a_4605_, v_a_4606_);
v_res_4608_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4608_, 0, _res.v0);
}
lean_dec(v_a_4606_);
lean_dec_ref(v_a_4605_);
return v_res_4608_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___redArg(lean_object* v_cases_4609_, lean_object* v_seq_4610_, lean_object* v_a_4611_){
_start:
{
if (lean_obj_tag(v_seq_4610_) == 0)
{
uint8_t v_tag_4613_; 
v_tag_4613_ = 0;
struct lean_results_1 _res = {v_cases_4609_, v_tag_4613_};
return _res;
}
else
{
lean_object* v___y_4614_; uint8_t v___y_4615_; lean_object* v_ref_4616_; uint8_t v___x_4617_; lean_object* v___x_4618_; lean_object* v___x_4619_; lean_object* v___x_4620_; lean_object* v___x_4621_; lean_object* v___x_4622_; uint8_t v_tag_4623_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg(v_seq_4610_, v_a_4611_);
v___y_4614_ = _res.v0;
v___y_4615_ = _res.v1;
}
v_ref_4616_ = lean_ctor_get(v_a_4611_, 2);
v___x_4617_ = 0;
v___x_4618_ = l_Lean_SourceInfo_fromRef(v_ref_4616_, v___x_4617_);
v___x_4619_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__3));
v___x_4620_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkAndThenSeq___redArg___closed__4));
lean_inc(v___x_4618_);
v___x_4621_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_4621_, 0, v___x_4618_);
lean_ctor_set(v___x_4621_, 1, v___x_4620_);
v___x_4622_ = l_Lean_Syntax_node3(v___x_4618_, v___x_4619_, v_cases_4609_, v___x_4621_, v___y_4614_);
v_tag_4623_ = 0;
struct lean_results_1 _res = {v___x_4622_, v_tag_4623_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___redArg___boxed(lean_object* v_cases_4624_, lean_object* v_seq_4625_, lean_object* v_a_4626_, lean_object* v_a_4627_){
_start:
{
lean_object* v_res_4628_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___redArg(v_cases_4624_, v_seq_4625_, v_a_4626_);
v_res_4628_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4628_, 0, _res.v0);
}
lean_dec_ref(v_a_4626_);
return v_res_4628_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen(lean_object* v_cases_4629_, lean_object* v_seq_4630_, lean_object* v_a_4631_, lean_object* v_a_4632_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___redArg(v_cases_4629_, v_seq_4630_, v_a_4631_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___boxed(lean_object* v_cases_4636_, lean_object* v_seq_4637_, lean_object* v_a_4638_, lean_object* v_a_4639_, lean_object* v_a_4640_){
_start:
{
lean_object* v_res_4641_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen(v_cases_4636_, v_seq_4637_, v_a_4638_, v_a_4639_);
v_res_4641_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4641_, 0, _res.v0);
}
lean_dec(v_a_4639_);
lean_dec_ref(v_a_4638_);
return v_res_4641_;
}
}
LEAN_EXPORT uint8_t l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__0(lean_object* v_x_4642_, lean_object* v_x_4643_){
_start:
{
if (!lean_is_scalar(v_x_4642_))
{
if (!lean_is_scalar(v_x_4643_))
{
lean_object* v_head_4647_; lean_object* v_tail_4648_; lean_object* v_head_4649_; lean_object* v_tail_4650_; uint8_t v___x_4651_; 
v_head_4647_ = lean_ctor_get(v_x_4642_, 0);
v_tail_4648_ = lean_ctor_get(v_x_4642_, 1);
v_head_4649_ = lean_ctor_get(v_x_4643_, 0);
v_tail_4650_ = lean_ctor_get(v_x_4643_, 1);
v___x_4651_ = l_Lean_Syntax_structEq(v_head_4647_, v_head_4649_);
if (v___x_4651_ == 0)
{
return v___x_4651_;
}
else
{
v_x_4642_ = v_tail_4648_;
v_x_4643_ = v_tail_4650_;
goto _start;
}
}
else
{
uint8_t v___x_4646_; 
v___x_4646_ = 0;
return v___x_4646_;
}
}
else
{
if (!lean_is_scalar(v_x_4643_))
{
uint8_t v___x_4645_; 
v___x_4645_ = 0;
return v___x_4645_;
}
else
{
uint8_t v___x_4644_; 
v___x_4644_ = 1;
return v___x_4644_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__0___boxed(lean_object* v_x_4653_, lean_object* v_x_4654_){
_start:
{
uint8_t v_res_4655_; lean_object* v_r_4656_; 
v_res_4655_ = l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__0(v_x_4653_, v_x_4654_);
lean_dec(v_x_4654_);
lean_dec(v_x_4653_);
v_r_4656_ = lean_box(v_res_4655_);
return v_r_4656_;
}
}
LEAN_EXPORT uint8_t l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__1(lean_object* v_alt_4657_, lean_object* v___x_4658_, lean_object* v_as_4659_, size_t v_i_4660_, size_t v_stop_4661_){
_start:
{
uint8_t v___x_4666_; 
v___x_4666_ = lean_usize_dec_eq(v_i_4660_, v_stop_4661_);
if (v___x_4666_ == 0)
{
lean_object* v___x_4667_; uint8_t v___x_4668_; 
v___x_4667_ = lean_array_uget_borrowed(v_as_4659_, v_i_4660_);
v___x_4668_ = l_List_beq___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__0(v___x_4667_, v_alt_4657_);
if (v___x_4668_ == 0)
{
lean_object* v___x_4669_; uint8_t v___x_4670_; 
v___x_4669_ = lean_unsigned_to_nat(0u);
v___x_4670_ = lean_nat_dec_lt(v___x_4669_, v___x_4658_);
if (v___x_4670_ == 0)
{
goto v___jp_4662_;
}
else
{
return v___x_4670_;
}
}
else
{
goto v___jp_4662_;
}
}
else
{
uint8_t v___x_4671_; 
v___x_4671_ = 0;
return v___x_4671_;
}
v___jp_4662_:
{
size_t v___x_4663_; size_t v___x_4664_; 
v___x_4663_ = ((size_t)1ULL);
v___x_4664_ = lean_usize_add(v_i_4660_, v___x_4663_);
v_i_4660_ = v___x_4664_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__1___boxed(lean_object* v_alt_4672_, lean_object* v___x_4673_, lean_object* v_as_4674_, lean_object* v_i_4675_, lean_object* v_stop_4676_){
_start:
{
size_t v_i_boxed_4677_; size_t v_stop_boxed_4678_; uint8_t v_res_4679_; lean_object* v_r_4680_; 
v_i_boxed_4677_ = lean_unbox_usize(v_i_4675_);
lean_dec(v_i_4675_);
v_stop_boxed_4678_ = lean_unbox_usize(v_stop_4676_);
lean_dec(v_stop_4676_);
v_res_4679_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__1(v_alt_4672_, v___x_4673_, v_as_4674_, v_i_boxed_4677_, v_stop_boxed_4678_);
lean_dec_ref(v_as_4674_);
lean_dec(v___x_4673_);
lean_dec(v_alt_4672_);
v_r_4680_ = lean_box(v_res_4679_);
return v_r_4680_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts(lean_object* v_alts_4681_){
_start:
{
lean_object* v___x_4682_; lean_object* v___x_4683_; uint8_t v___x_4684_; 
v___x_4682_ = lean_unsigned_to_nat(0u);
v___x_4683_ = lean_array_get_size(v_alts_4681_);
v___x_4684_ = lean_nat_dec_lt(v___x_4682_, v___x_4683_);
if (v___x_4684_ == 0)
{
uint8_t v___x_4685_; 
v___x_4685_ = 1;
return v___x_4685_;
}
else
{
lean_object* v_alt_4686_; uint8_t v___x_4687_; 
v_alt_4686_ = lean_array_fget_borrowed(v_alts_4681_, v___x_4682_);
lean_inc(v_alt_4686_);
v___x_4687_ = l_List_all___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleSeq_spec__0(v_alt_4686_);
if (v___x_4687_ == 0)
{
return v___x_4687_;
}
else
{
if (v___x_4684_ == 0)
{
return v___x_4684_;
}
else
{
size_t v___x_4688_; size_t v___x_4689_; uint8_t v___x_4690_; 
v___x_4688_ = ((size_t)0ULL);
v___x_4689_ = lean_usize_of_nat(v___x_4683_);
v___x_4690_ = l___private_Init_Data_Array_Basic_0__Array_anyMUnsafe_any___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts_spec__1(v_alt_4686_, v___x_4683_, v_alts_4681_, v___x_4688_, v___x_4689_);
if (v___x_4690_ == 0)
{
return v___x_4684_;
}
else
{
uint8_t v___x_4691_; 
v___x_4691_ = 0;
return v___x_4691_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts___boxed(lean_object* v_alts_4692_){
_start:
{
uint8_t v_res_4693_; lean_object* v_r_4694_; 
v_res_4693_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts(v_alts_4692_);
lean_dec_ref(v_alts_4692_);
v_r_4694_ = lean_box(v_res_4693_);
return v_r_4694_;
}
}
LEAN_EXPORT uint8_t l_Lean_Meta_Grind_Action_isSorryAlt(lean_object* v_alt_4702_){
_start:
{
if (lean_obj_tag(v_alt_4702_) == 1)
{
lean_object* v_tail_4703_; 
v_tail_4703_ = lean_ctor_get(v_alt_4702_, 1);
if (lean_obj_tag(v_tail_4703_) == 0)
{
lean_object* v_head_4704_; lean_object* v___x_4705_; uint8_t v___x_4706_; 
v_head_4704_ = lean_ctor_get(v_alt_4702_, 0);
lean_inc(v_head_4704_);
lean_dec_ref_known(v_alt_4702_, 2);
v___x_4705_ = ((lean_object*)(l_Lean_Meta_Grind_Action_isSorryAlt___closed__1));
v___x_4706_ = l_Lean_Syntax_isOfKind(v_head_4704_, v___x_4705_);
return v___x_4706_;
}
else
{
uint8_t v___x_4707_; 
lean_dec_ref_known(v_alt_4702_, 2);
v___x_4707_ = 0;
return v___x_4707_;
}
}
else
{
uint8_t v___x_4708_; 
lean_dec(v_alt_4702_);
v___x_4708_ = 0;
return v___x_4708_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_isSorryAlt___boxed(lean_object* v_alt_4709_){
_start:
{
uint8_t v_res_4710_; lean_object* v_r_4711_; 
v_res_4710_ = l_Lean_Meta_Grind_Action_isSorryAlt(v_alt_4709_);
v_r_4711_ = lean_box(v_res_4710_);
return v_r_4711_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___redArg(lean_object* v_x_4712_, lean_object* v_x_4713_, lean_object* v___y_4714_){
_start:
{
if (!lean_is_scalar(v_x_4712_))
{
lean_object* v_head_4718_; lean_object* v_tail_4719_; lean_object* v___x_4721_; uint8_t v_isShared_4722_; uint8_t v_isSharedCheck_4731_; 
v_head_4718_ = lean_ctor_get(v_x_4712_, 0);
v_tail_4719_ = lean_ctor_get(v_x_4712_, 1);
v_isSharedCheck_4731_ = !lean_is_exclusive(v_x_4712_);
if (v_isSharedCheck_4731_ == 0)
{
v___x_4721_ = v_x_4712_;
v_isShared_4722_ = v_isSharedCheck_4731_;
goto v_resetjp_4720_;
}
else
{
lean_inc(v_tail_4719_);
lean_inc(v_head_4718_);
lean_dec(v_x_4712_);
v___x_4721_ = lean_box(0);
v_isShared_4722_ = v_isSharedCheck_4731_;
goto v_resetjp_4720_;
}
v_resetjp_4720_:
{
lean_object* v___y_4723_; uint8_t v___y_4724_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_mkGrindNext___redArg(v_head_4718_, v___y_4714_);
v___y_4723_ = _res.v0;
v___y_4724_ = _res.v1;
}
if (v___y_4724_ == 0)
{
lean_object* v___x_4726_; 
if (v_isShared_4722_ == 0)
{
lean_ctor_set(v___x_4721_, 1, v_x_4713_);
lean_ctor_set(v___x_4721_, 0, v___y_4723_);
v___x_4726_ = v___x_4721_;
goto v_reusejp_4725_;
}
else
{
lean_object* v_reuseFailAlloc_4729_; 
v_reuseFailAlloc_4729_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4729_, 0, v___y_4723_);
lean_ctor_set(v_reuseFailAlloc_4729_, 1, v_x_4713_);
v___x_4726_ = v_reuseFailAlloc_4729_;
goto v_reusejp_4725_;
}
v_reusejp_4725_:
{
v_x_4712_ = v_tail_4719_;
v_x_4713_ = v___x_4726_;
goto _start;
}
}
else
{
uint8_t v_tag_4730_; 
lean_del_object(v___x_4721_);
lean_dec(v_tail_4719_);
lean_dec(v_x_4713_);
v_tag_4730_ = 1;
struct lean_results_1 _res = {v___y_4723_, v_tag_4730_};
return _res;
}
}
}
else
{
lean_object* v___x_4716_; uint8_t v_tag_4717_; 
v___x_4716_ = l_List_reverse___redArg(v_x_4713_);
v_tag_4717_ = 0;
struct lean_results_1 _res = {v___x_4716_, v_tag_4717_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___redArg___boxed(lean_object* v_x_4732_, lean_object* v_x_4733_, lean_object* v___y_4734_, lean_object* v___y_4735_){
_start:
{
lean_object* v_res_4736_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___redArg(v_x_4732_, v_x_4733_, v___y_4734_);
v_res_4736_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4736_, 0, _res.v0);
}
lean_dec_ref(v___y_4734_);
return v_res_4736_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq(lean_object* v_cases_4737_, lean_object* v_alts_4738_, uint8_t v_compress_4739_, lean_object* v_a_4740_, lean_object* v_a_4741_){
_start:
{
lean_object* v_seq_4744_; 
if (v_compress_4739_ == 0)
{
goto v___jp_4747_;
}
else
{
uint8_t v___x_4757_; 
v___x_4757_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_isCompressibleAlts(v_alts_4738_);
if (v___x_4757_ == 0)
{
goto v___jp_4747_;
}
else
{
lean_object* v___x_4758_; lean_object* v___x_4759_; uint8_t v___x_4760_; 
v___x_4758_ = lean_unsigned_to_nat(0u);
v___x_4759_ = lean_array_get_size(v_alts_4738_);
v___x_4760_ = lean_nat_dec_lt(v___x_4758_, v___x_4759_);
if (v___x_4760_ == 0)
{
lean_object* v___x_4761_; lean_object* v___x_4762_; uint8_t v_tag_4763_; 
lean_dec_ref(v_alts_4738_);
v___x_4761_ = lean_box(0);
v___x_4762_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4762_, 0, v_cases_4737_);
lean_ctor_set(v___x_4762_, 1, v___x_4761_);
v_tag_4763_ = 0;
struct lean_results_1 _res = {v___x_4762_, v_tag_4763_};
return _res;
}
else
{
lean_object* v___x_4764_; lean_object* v_firstAlt_4765_; uint8_t v___x_4766_; 
v___x_4764_ = lean_box(0);
v_firstAlt_4765_ = lean_array_get(v___x_4764_, v_alts_4738_, v___x_4758_);
lean_dec_ref(v_alts_4738_);
lean_inc(v_firstAlt_4765_);
v___x_4766_ = l_Lean_Meta_Grind_Action_isSorryAlt(v_firstAlt_4765_);
if (v___x_4766_ == 0)
{
lean_object* v___y_4767_; uint8_t v___y_4768_; lean_object* v___x_4769_; uint8_t v_tag_4770_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesAndThen___redArg(v_cases_4737_, v_firstAlt_4765_, v_a_4740_);
v___y_4767_ = _res.v0;
v___y_4768_ = _res.v1;
}
v___x_4769_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4769_, 0, v___y_4767_);
lean_ctor_set(v___x_4769_, 1, v___x_4764_);
v_tag_4770_ = 0;
struct lean_results_1 _res = {v___x_4769_, v_tag_4770_};
return _res;
}
else
{
uint8_t v_tag_4771_; 
lean_dec(v_cases_4737_);
v_tag_4771_ = 0;
struct lean_results_1 _res = {v_firstAlt_4765_, v_tag_4771_};
return _res;
}
}
}
}
v___jp_4743_:
{
lean_object* v___x_4745_; uint8_t v_tag_4746_; 
v___x_4745_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_4745_, 0, v_cases_4737_);
lean_ctor_set(v___x_4745_, 1, v_seq_4744_);
v_tag_4746_ = 0;
struct lean_results_1 _res = {v___x_4745_, v_tag_4746_};
return _res;
}
v___jp_4747_:
{
lean_object* v___x_4748_; lean_object* v___x_4749_; uint8_t v___x_4750_; 
v___x_4748_ = lean_array_get_size(v_alts_4738_);
v___x_4749_ = lean_unsigned_to_nat(1u);
v___x_4750_ = lean_nat_dec_eq(v___x_4748_, v___x_4749_);
if (v___x_4750_ == 0)
{
lean_object* v___x_4751_; lean_object* v___x_4752_; lean_object* v___y_4753_; uint8_t v___y_4754_; 
v___x_4751_ = lean_array_to_list(v_alts_4738_);
v___x_4752_ = lean_box(0);
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___redArg(v___x_4751_, v___x_4752_, v_a_4740_);
v___y_4753_ = _res.v0;
v___y_4754_ = _res.v1;
}
if (v___y_4754_ == 0)
{
v_seq_4744_ = v___y_4753_;
goto v___jp_4743_;
}
else
{
lean_dec(v_cases_4737_);
struct lean_results_1 _res = {v___y_4753_, v___y_4754_};
return _res;
}
}
else
{
lean_object* v___x_4755_; lean_object* v___x_4756_; 
v___x_4755_ = lean_unsigned_to_nat(0u);
v___x_4756_ = lean_array_fget(v_alts_4738_, v___x_4755_);
lean_dec_ref(v_alts_4738_);
v_seq_4744_ = v___x_4756_;
goto v___jp_4743_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq___boxed(lean_object* v_cases_4772_, lean_object* v_alts_4773_, lean_object* v_compress_4774_, lean_object* v_a_4775_, lean_object* v_a_4776_, lean_object* v_a_4777_){
_start:
{
uint8_t v_compress_boxed_4778_; lean_object* v_res_4779_; 
v_compress_boxed_4778_ = lean_unbox(v_compress_4774_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq(v_cases_4772_, v_alts_4773_, v_compress_boxed_4778_, v_a_4775_, v_a_4776_);
v_res_4779_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4779_, 0, _res.v0);
}
lean_dec(v_a_4776_);
lean_dec_ref(v_a_4775_);
return v_res_4779_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0(lean_object* v_x_4780_, lean_object* v_x_4781_, lean_object* v___y_4782_, lean_object* v___y_4783_){
_start:
{
return l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___redArg(v_x_4780_, v_x_4781_, v___y_4782_);
}
}
LEAN_EXPORT lean_object* l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0___boxed(lean_object* v_x_4787_, lean_object* v_x_4788_, lean_object* v___y_4789_, lean_object* v___y_4790_, lean_object* v___y_4791_){
_start:
{
lean_object* v_res_4792_; 
{
struct lean_results_1 _res = l_List_mapM_loop___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq_spec__0(v_x_4787_, v_x_4788_, v___y_4789_, v___y_4790_);
v_res_4792_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4792_, 0, _res.v0);
}
lean_dec(v___y_4790_);
lean_dec_ref(v___y_4789_);
return v_res_4792_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___redArg(lean_object* v_e_4793_, lean_object* v___y_4794_){
_start:
{
lean_object* v___x_4796_; lean_object* v_env_4797_; uint8_t v___x_4798_; uint8_t v_tag_4799_; lean_object* v___x_4800_; 
v___x_4796_ = lean_st_ref_get(v___y_4794_);
v_env_4797_ = lean_ctor_get(v___x_4796_, 0);
lean_inc_ref(v_env_4797_);
lean_dec(v___x_4796_);
v___x_4798_ = l_Lean_Meta_isMatcherAppCore(v_env_4797_, v_e_4793_);
lean_dec_ref(v_env_4797_);
v_tag_4799_ = 0;
v___x_4800_ = lean_box(v___x_4798_);
struct lean_results_1 _res = {v___x_4800_, v_tag_4799_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___redArg___boxed(lean_object* v_e_4801_, lean_object* v___y_4802_, lean_object* v___y_4803_){
_start:
{
lean_object* v_res_4804_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___redArg(v_e_4801_, v___y_4802_);
v_res_4804_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4804_, 0, _res.v0);
}
lean_dec(v___y_4802_);
lean_dec_ref(v_e_4801_);
return v_res_4804_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0(lean_object* v_e_4805_, lean_object* v___y_4806_, lean_object* v___y_4807_, lean_object* v___y_4808_, lean_object* v___y_4809_, lean_object* v___y_4810_, lean_object* v___y_4811_, lean_object* v___y_4812_, lean_object* v___y_4813_, lean_object* v___y_4814_, lean_object* v___y_4815_){
_start:
{
return l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___redArg(v_e_4805_, v___y_4815_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___boxed(lean_object* v_e_4819_, lean_object* v___y_4820_, lean_object* v___y_4821_, lean_object* v___y_4822_, lean_object* v___y_4823_, lean_object* v___y_4824_, lean_object* v___y_4825_, lean_object* v___y_4826_, lean_object* v___y_4827_, lean_object* v___y_4828_, lean_object* v___y_4829_, lean_object* v___y_4830_){
_start:
{
lean_object* v_res_4831_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0(v_e_4819_, v___y_4820_, v___y_4821_, v___y_4822_, v___y_4823_, v___y_4824_, v___y_4825_, v___y_4826_, v___y_4827_, v___y_4828_, v___y_4829_);
v_res_4831_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4831_, 0, _res.v0);
}
lean_dec(v___y_4829_);
lean_dec_ref(v___y_4828_);
lean_dec(v___y_4827_);
lean_dec_ref(v___y_4826_);
lean_dec(v___y_4825_);
lean_dec_ref(v___y_4824_);
lean_dec(v___y_4823_);
lean_dec_ref(v___y_4822_);
lean_dec(v___y_4821_);
lean_dec(v___y_4820_);
lean_dec_ref(v_e_4819_);
return v_res_4831_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__1(void){
_start:
{
lean_object* v___x_4833_; lean_object* v___x_4834_; 
v___x_4833_ = ((lean_object*)(l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__0));
v___x_4834_ = l_Lean_stringToMessageData(v___x_4833_);
return v___x_4834_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0(lean_object* v___x_4835_, lean_object* v_c_4836_, lean_object* v_a_4837_, lean_object* v_numCases_4838_, uint8_t v_isRec_4839_, lean_object* v_anchorInfo_x3f_4840_, lean_object* v___y_4841_, lean_object* v___y_4842_, lean_object* v___y_4843_, lean_object* v___y_4844_, lean_object* v___y_4845_, lean_object* v___y_4846_, lean_object* v___y_4847_, lean_object* v___y_4848_, lean_object* v___y_4849_, lean_object* v___y_4850_){
_start:
{
lean_object* v_mvarIds_4853_; lean_object* v___y_4875_; uint8_t v___y_4876_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getGeneration___redArg(v___x_4835_, v___y_4841_);
v___y_4875_ = _res.v0;
v___y_4876_ = _res.v1;
}
if (v___y_4876_ == 0)
{
lean_object* v___y_4878_; lean_object* v___x_4906_; uint8_t v___x_4909_; 
v___x_4906_ = lean_unsigned_to_nat(1u);
v___x_4909_ = lean_nat_dec_lt(v___x_4906_, v_numCases_4838_);
if (v___x_4909_ == 0)
{
if (v_isRec_4839_ == 0)
{
lean_inc(v___y_4875_);
v___y_4878_ = v___y_4875_;
goto v___jp_4877_;
}
else
{
goto v___jp_4907_;
}
}
else
{
goto v___jp_4907_;
}
v___jp_4877_:
{
lean_object* v___x_4879_; lean_object* v___y_4880_; uint8_t v___y_4881_; 
v___x_4879_ = l_Lean_Meta_Grind_SplitInfo_source(v_c_4836_);
lean_inc_ref(v___x_4835_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_saveSplitDiagInfo___redArg(v___x_4835_, v___y_4878_, v_numCases_4838_, v___x_4879_, v___y_4844_, v___y_4847_, v___y_4849_);
v___y_4880_ = _res.v0;
v___y_4881_ = _res.v1;
}
if (v___y_4881_ == 0)
{
lean_object* v___y_4882_; uint8_t v___y_4883_; 
lean_dec(v___y_4880_);
lean_inc_ref(v___x_4835_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_markCaseSplitAsResolved(v___x_4835_, v___y_4841_, v___y_4842_, v___y_4843_, v___y_4844_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_);
v___y_4882_ = _res.v0;
v___y_4883_ = _res.v1;
}
if (v___y_4883_ == 0)
{
lean_object* v_toCold_4884_; lean_object* v_options_4885_; uint8_t v_hasTrace_4886_; 
lean_dec(v___y_4882_);
v_toCold_4884_ = lean_ctor_get(v___y_4849_, 0);
v_options_4885_ = lean_ctor_get(v_toCold_4884_, 2);
v_hasTrace_4886_ = lean_ctor_get_uint8(v_options_4885_, sizeof(void*)*1);
if (v_hasTrace_4886_ == 0)
{
lean_dec(v___y_4875_);
goto v___jp_4856_;
}
else
{
lean_object* v_inheritedTraceOptions_4887_; lean_object* v___x_4888_; lean_object* v___x_4889_; uint8_t v___x_4890_; 
v_inheritedTraceOptions_4887_ = lean_ctor_get(v_toCold_4884_, 11);
v___x_4888_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__1));
v___x_4889_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2, &l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2_once, _init_l___private_Init_While_0__repeatM_erased___at___00Lean_Meta_Grind_checkSplitInfoArgStatus_spec__0___redArg___closed__2);
v___x_4890_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_4887_, v_options_4885_, v___x_4889_);
if (v___x_4890_ == 0)
{
lean_dec(v___y_4875_);
goto v___jp_4856_;
}
else
{
lean_object* v___y_4891_; uint8_t v___y_4892_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_4841_, v___y_4842_, v___y_4843_, v___y_4844_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_);
v___y_4891_ = _res.v0;
v___y_4892_ = _res.v1;
}
if (v___y_4892_ == 0)
{
lean_object* v___x_4893_; lean_object* v___x_4894_; lean_object* v___x_4895_; lean_object* v___x_4896_; lean_object* v___x_4897_; lean_object* v___x_4898_; lean_object* v___x_4899_; lean_object* v___y_4900_; uint8_t v___y_4901_; 
lean_dec(v___y_4891_);
lean_inc_ref(v___x_4835_);
v___x_4893_ = l_Lean_MessageData_ofExpr(v___x_4835_);
v___x_4894_ = lean_obj_once(&l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__1, &l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__1_once, _init_l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___closed__1);
v___x_4895_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4895_, 0, v___x_4893_);
lean_ctor_set(v___x_4895_, 1, v___x_4894_);
v___x_4896_ = l_Nat_reprFast(v___y_4875_);
lean_dec(v___y_4875_);
v___x_4897_ = lean_alloc_ctor(3, 1, 0);
lean_ctor_set(v___x_4897_, 0, v___x_4896_);
v___x_4898_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_4898_, 0, v___x_4897_);
v___x_4899_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_4899_, 0, v___x_4895_);
lean_ctor_set(v___x_4899_, 1, v___x_4898_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_checkDefaultSplitStatus_spec__1___redArg(v___x_4888_, v___x_4899_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_);
v___y_4900_ = _res.v0;
v___y_4901_ = _res.v1;
}
if (v___y_4901_ == 0)
{
lean_dec(v___y_4900_);
goto v___jp_4856_;
}
else
{
uint8_t v_tag_4902_; 
lean_dec(v_anchorInfo_x3f_4840_);
lean_dec(v_a_4837_);
lean_dec_ref(v_c_4836_);
lean_dec_ref(v___x_4835_);
v_tag_4902_ = 1;
struct lean_results_1 _res = {v___y_4900_, v_tag_4902_};
return _res;
}
}
else
{
uint8_t v_tag_4903_; 
lean_dec(v___y_4875_);
lean_dec(v_anchorInfo_x3f_4840_);
lean_dec(v_a_4837_);
lean_dec_ref(v_c_4836_);
lean_dec_ref(v___x_4835_);
v_tag_4903_ = 1;
struct lean_results_1 _res = {v___y_4891_, v_tag_4903_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_4904_; 
lean_dec(v___y_4875_);
lean_dec(v_anchorInfo_x3f_4840_);
lean_dec(v_a_4837_);
lean_dec_ref(v_c_4836_);
lean_dec_ref(v___x_4835_);
v_tag_4904_ = 1;
struct lean_results_1 _res = {v___y_4882_, v_tag_4904_};
return _res;
}
}
else
{
uint8_t v_tag_4905_; 
lean_dec(v___y_4875_);
lean_dec(v_anchorInfo_x3f_4840_);
lean_dec(v_a_4837_);
lean_dec_ref(v_c_4836_);
lean_dec_ref(v___x_4835_);
v_tag_4905_ = 1;
struct lean_results_1 _res = {v___y_4880_, v_tag_4905_};
return _res;
}
}
v___jp_4907_:
{
lean_object* v___x_4908_; 
v___x_4908_ = lean_nat_add(v___y_4875_, v___x_4906_);
v___y_4878_ = v___x_4908_;
goto v___jp_4877_;
}
}
else
{
uint8_t v_tag_4910_; 
lean_dec(v_anchorInfo_x3f_4840_);
lean_dec(v_numCases_4838_);
lean_dec(v_a_4837_);
lean_dec_ref(v_c_4836_);
lean_dec_ref(v___x_4835_);
v_tag_4910_ = 1;
struct lean_results_1 _res = {v___y_4875_, v_tag_4910_};
return _res;
}
v___jp_4852_:
{
lean_object* v___x_4854_; uint8_t v_tag_4855_; 
v___x_4854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4854_, 0, v_mvarIds_4853_);
lean_ctor_set(v___x_4854_, 1, v_anchorInfo_x3f_4840_);
v_tag_4855_ = 0;
struct lean_results_1 _res = {v___x_4854_, v_tag_4855_};
return _res;
}
v___jp_4856_:
{
lean_object* v___y_4857_; uint8_t v___y_4858_; 
{
struct lean_results_1 _res = l_Lean_Meta_isMatcherApp___at___00Lean_Meta_Grind_Action_splitCore_spec__0___redArg(v___x_4835_, v___y_4850_);
v___y_4857_ = _res.v0;
v___y_4858_ = _res.v1;
}
if (lean_ptr_tag(v_c_4836_) == 1)
{
lean_object* v_e_4859_; lean_object* v_binderType_4860_; lean_object* v___x_4861_; lean_object* v___y_4862_; uint8_t v___y_4863_; 
lean_dec(v___y_4857_);
lean_dec_ref(v___x_4835_);
v_e_4859_ = lean_ctor_get(v_c_4836_, 0);
lean_inc_ref(v_e_4859_);
lean_dec_ref_known(v_c_4836_, 2);
v_binderType_4860_ = lean_ctor_get(v_e_4859_, 1);
lean_inc_ref(v_binderType_4860_);
lean_dec_ref(v_e_4859_);
v___x_4861_ = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkGrindEM(v_binderType_4860_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___redArg(v_a_4837_, v___x_4861_, v___y_4843_, v___y_4844_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_);
v___y_4862_ = _res.v0;
v___y_4863_ = _res.v1;
}
if (v___y_4863_ == 0)
{
v_mvarIds_4853_ = v___y_4862_;
goto v___jp_4852_;
}
else
{
uint8_t v_tag_4864_; 
lean_dec(v_anchorInfo_x3f_4840_);
v_tag_4864_ = 1;
struct lean_results_1 _res = {v___y_4862_, v_tag_4864_};
return _res;
}
}
else
{
uint8_t v___x_4865_; 
lean_dec_ref(v_c_4836_);
v___x_4865_ = lean_unbox(v___y_4857_);
lean_dec(v___y_4857_);
if (v___x_4865_ == 0)
{
lean_object* v___y_4866_; uint8_t v___y_4867_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_mkCasesMajor(v___x_4835_, v___y_4841_, v___y_4842_, v___y_4843_, v___y_4844_, v___y_4845_, v___y_4846_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_);
v___y_4866_ = _res.v0;
v___y_4867_ = _res.v1;
}
if (v___y_4867_ == 0)
{
lean_object* v___y_4868_; uint8_t v___y_4869_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_casesWithTrace___redArg(v_a_4837_, v___y_4866_, v___y_4843_, v___y_4844_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_);
v___y_4868_ = _res.v0;
v___y_4869_ = _res.v1;
}
if (v___y_4869_ == 0)
{
v_mvarIds_4853_ = v___y_4868_;
goto v___jp_4852_;
}
else
{
uint8_t v_tag_4870_; 
lean_dec(v_anchorInfo_x3f_4840_);
v_tag_4870_ = 1;
struct lean_results_1 _res = {v___y_4868_, v_tag_4870_};
return _res;
}
}
else
{
uint8_t v_tag_4871_; 
lean_dec(v_anchorInfo_x3f_4840_);
lean_dec(v_a_4837_);
v_tag_4871_ = 1;
struct lean_results_1 _res = {v___y_4866_, v_tag_4871_};
return _res;
}
}
else
{
lean_object* v___y_4872_; uint8_t v___y_4873_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_casesMatch(v_a_4837_, v___x_4835_, v___y_4847_, v___y_4848_, v___y_4849_, v___y_4850_);
v___y_4872_ = _res.v0;
v___y_4873_ = _res.v1;
}
if (v___y_4873_ == 0)
{
v_mvarIds_4853_ = v___y_4872_;
goto v___jp_4852_;
}
else
{
uint8_t v_tag_4874_; 
lean_dec(v_anchorInfo_x3f_4840_);
v_tag_4874_ = 1;
struct lean_results_1 _res = {v___y_4872_, v_tag_4874_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___boxed(lean_object** _args){
lean_object* v___x_4911_ = _args[0];
lean_object* v_c_4912_ = _args[1];
lean_object* v_a_4913_ = _args[2];
lean_object* v_numCases_4914_ = _args[3];
lean_object* v_isRec_4915_ = _args[4];
lean_object* v_anchorInfo_x3f_4916_ = _args[5];
lean_object* v___y_4917_ = _args[6];
lean_object* v___y_4918_ = _args[7];
lean_object* v___y_4919_ = _args[8];
lean_object* v___y_4920_ = _args[9];
lean_object* v___y_4921_ = _args[10];
lean_object* v___y_4922_ = _args[11];
lean_object* v___y_4923_ = _args[12];
lean_object* v___y_4924_ = _args[13];
lean_object* v___y_4925_ = _args[14];
lean_object* v___y_4926_ = _args[15];
lean_object* v___y_4927_ = _args[16];
_start:
{
uint8_t v_isRec_boxed_4928_; lean_object* v_res_4929_; 
v_isRec_boxed_4928_ = lean_unbox(v_isRec_4915_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0(v___x_4911_, v_c_4912_, v_a_4913_, v_numCases_4914_, v_isRec_boxed_4928_, v_anchorInfo_x3f_4916_, v___y_4917_, v___y_4918_, v___y_4919_, v___y_4920_, v___y_4921_, v___y_4922_, v___y_4923_, v___y_4924_, v___y_4925_, v___y_4926_);
v_res_4929_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4929_, 0, _res.v0);
}
lean_dec(v___y_4926_);
lean_dec_ref(v___y_4925_);
lean_dec(v___y_4924_);
lean_dec_ref(v___y_4923_);
lean_dec(v___y_4922_);
lean_dec_ref(v___y_4921_);
lean_dec(v___y_4920_);
lean_dec_ref(v___y_4919_);
lean_dec(v___y_4918_);
lean_dec(v___y_4917_);
return v_res_4929_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg___lam__1(lean_object* v_goal_4930_, uint8_t v_trace_4931_, lean_object* v___f_4932_, lean_object* v_c_4933_, lean_object* v_candidates_x3f_4934_, lean_object* v___y_4935_, lean_object* v___y_4936_, lean_object* v___y_4937_, lean_object* v___y_4938_, lean_object* v___y_4939_, lean_object* v___y_4940_, lean_object* v___y_4941_, lean_object* v___y_4942_, lean_object* v___y_4943_){
_start:
{
lean_object* v___x_4945_; lean_object* v___y_4947_; 
v___x_4945_ = lean_st_mk_ref(v_goal_4930_);
if (v_trace_4931_ == 0)
{
lean_object* v___x_4954_; lean_object* v___x_4955_; 
lean_dec(v_candidates_x3f_4934_);
v___x_4954_ = lean_box(0);
lean_inc(v___x_4945_);
v___x_4955_ = lean_apply_12(v___f_4932_, v___x_4954_, v___x_4945_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_, v___y_4943_, lean_box(0));
v___y_4947_ = v___x_4955_;
goto v___jp_4946_;
}
else
{
lean_object* v___y_4956_; uint8_t v___y_4957_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkSplitAnchorRefInfo(v_c_4933_, v_candidates_x3f_4934_, v___x_4945_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_, v___y_4943_);
v___y_4956_ = _res.v0;
v___y_4957_ = _res.v1;
}
if (v___y_4957_ == 0)
{
lean_object* v___x_4958_; lean_object* v___x_4959_; 
v___x_4958_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_4958_, 0, v___y_4956_);
lean_inc(v___x_4945_);
v___x_4959_ = lean_apply_12(v___f_4932_, v___x_4958_, v___x_4945_, v___y_4935_, v___y_4936_, v___y_4937_, v___y_4938_, v___y_4939_, v___y_4940_, v___y_4941_, v___y_4942_, v___y_4943_, lean_box(0));
v___y_4947_ = v___x_4959_;
goto v___jp_4946_;
}
else
{
uint8_t v_tag_4960_; 
lean_dec(v___x_4945_);
lean_dec(v___y_4943_);
lean_dec_ref(v___y_4942_);
lean_dec(v___y_4941_);
lean_dec_ref(v___y_4940_);
lean_dec(v___y_4939_);
lean_dec_ref(v___y_4938_);
lean_dec(v___y_4937_);
lean_dec_ref(v___y_4936_);
lean_dec(v___y_4935_);
lean_dec_ref(v___f_4932_);
v_tag_4960_ = 1;
struct lean_results_1 _res = {v___y_4956_, v_tag_4960_};
return _res;
}
}
v___jp_4946_:
{
if (lean_ptr_tag(v___y_4947_) == 0)
{
lean_object* v_a_4948_; lean_object* v___x_4949_; lean_object* v___x_4950_; uint8_t v_tag_4951_; 
v_a_4948_ = lean_ctor_get(v___y_4947_, 0);
lean_inc(v_a_4948_);
lean_dec_ref_known(v___y_4947_, 1);
v___x_4949_ = lean_st_ref_get(v___x_4945_);
lean_dec(v___x_4945_);
v___x_4950_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_4950_, 0, v_a_4948_);
lean_ctor_set(v___x_4950_, 1, v___x_4949_);
v_tag_4951_ = 0;
struct lean_results_1 _res = {v___x_4950_, v_tag_4951_};
return _res;
}
else
{
lean_object* v_a_4952_; uint8_t v_tag_4953_; 
lean_dec(v___x_4945_);
v_a_4952_ = lean_ctor_get(v___y_4947_, 0);
lean_inc(v_a_4952_);
lean_dec_ref_known(v___y_4947_, 1);
v_tag_4953_ = 1;
struct lean_results_1 _res = {v_a_4952_, v_tag_4953_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__1___boxed(lean_object* v_goal_4961_, lean_object* v_trace_4962_, lean_object* v___f_4963_, lean_object* v_c_4964_, lean_object* v_candidates_x3f_4965_, lean_object* v___y_4966_, lean_object* v___y_4967_, lean_object* v___y_4968_, lean_object* v___y_4969_, lean_object* v___y_4970_, lean_object* v___y_4971_, lean_object* v___y_4972_, lean_object* v___y_4973_, lean_object* v___y_4974_, lean_object* v___y_4975_){
_start:
{
uint8_t v_trace_boxed_4976_; lean_object* v_res_4977_; 
v_trace_boxed_4976_ = lean_unbox(v_trace_4962_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitCore___redArg___lam__1(v_goal_4961_, v_trace_boxed_4976_, v___f_4963_, v_c_4964_, v_candidates_x3f_4965_, v___y_4966_, v___y_4967_, v___y_4968_, v___y_4969_, v___y_4970_, v___y_4971_, v___y_4972_, v___y_4973_, v___y_4974_);
v_res_4977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4977_, 0, _res.v0);
}
lean_dec_ref(v_c_4964_);
return v_res_4977_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg___lam__2(lean_object* v_snd_4978_, lean_object* v_a_4979_, lean_object* v___y_4980_, lean_object* v___y_4981_, lean_object* v___y_4982_, lean_object* v___y_4983_, lean_object* v___y_4984_, lean_object* v___y_4985_, lean_object* v___y_4986_, lean_object* v___y_4987_, lean_object* v___y_4988_){
_start:
{
lean_object* v___y_4990_; uint8_t v___y_4991_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getHoistedDecls___redArg(v_snd_4978_, v___y_4982_);
v___y_4990_ = _res.v0;
v___y_4991_ = _res.v1;
}
if (v___y_4991_ == 0)
{
lean_object* v___y_4992_; uint8_t v___y_4993_; 
lean_inc(v_a_4979_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_4979_, v___y_4985_, v___y_4986_, v___y_4987_, v___y_4988_);
v___y_4992_ = _res.v0;
v___y_4993_ = _res.v1;
}
if (v___y_4993_ == 0)
{
lean_object* v___x_4994_; 
v___x_4994_ = l_Lean_mkMVar(v_a_4979_);
return l_Lean_Meta_Grind_mkHoistedDecls(v___y_4990_, v___x_4994_, v___y_4992_, v___y_4980_, v___y_4981_, v___y_4982_, v___y_4983_, v___y_4984_, v___y_4985_, v___y_4986_, v___y_4987_, v___y_4988_);
}
else
{
lean_dec(v___y_4990_);
lean_dec(v_a_4979_);
struct lean_results_1 _res = {v___y_4992_, v___y_4993_};
return _res;
}
}
else
{
uint8_t v_tag_4997_; 
lean_dec(v_a_4979_);
v_tag_4997_ = 1;
struct lean_results_1 _res = {v___y_4990_, v_tag_4997_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__2___boxed(lean_object* v_snd_4998_, lean_object* v_a_4999_, lean_object* v___y_5000_, lean_object* v___y_5001_, lean_object* v___y_5002_, lean_object* v___y_5003_, lean_object* v___y_5004_, lean_object* v___y_5005_, lean_object* v___y_5006_, lean_object* v___y_5007_, lean_object* v___y_5008_, lean_object* v___y_5009_){
_start:
{
lean_object* v_res_5010_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitCore___redArg___lam__2(v_snd_4998_, v_a_4999_, v___y_5000_, v___y_5001_, v___y_5002_, v___y_5003_, v___y_5004_, v___y_5005_, v___y_5006_, v___y_5007_, v___y_5008_);
v_res_5010_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5010_, 0, _res.v0);
}
lean_dec(v___y_5008_);
lean_dec_ref(v___y_5007_);
lean_dec(v___y_5006_);
lean_dec_ref(v___y_5005_);
lean_dec(v___y_5004_);
lean_dec_ref(v___y_5003_);
lean_dec(v___y_5002_);
lean_dec_ref(v___y_5001_);
lean_dec(v___y_5000_);
lean_dec_ref(v_snd_4998_);
return v_res_5010_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1(void){
_start:
{
lean_object* v___x_5013_; lean_object* v___x_5014_; lean_object* v___x_5015_; 
v___x_5013_ = lean_box(0);
v___x_5014_ = ((lean_object*)(l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__0));
v___x_5015_ = l_Lean_mkConst(v___x_5014_, v___x_5013_);
return v___x_5015_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1(lean_object* v___x_5016_, lean_object* v_snd_5017_, lean_object* v___x_5018_, lean_object* v_i_5019_, lean_object* v_falseProof_5020_, lean_object* v_seq_5021_, lean_object* v___y_5022_, lean_object* v___y_5023_, lean_object* v___y_5024_, lean_object* v___y_5025_, lean_object* v___y_5026_, lean_object* v___y_5027_, lean_object* v___y_5028_, lean_object* v___y_5029_, lean_object* v___y_5030_){
_start:
{
lean_object* v___x_5032_; lean_object* v_congrThms_5033_; lean_object* v_simp_5034_; lean_object* v_symSimp_5035_; lean_object* v_symDSimp_5036_; lean_object* v_lastTag_5037_; lean_object* v_counters_5038_; lean_object* v_splitDiags_5039_; lean_object* v_ematchDiags_5040_; lean_object* v_lawfulEqCmpMap_5041_; lean_object* v_reflCmpMap_5042_; lean_object* v_anchors_5043_; lean_object* v_fvarAnchors_5044_; lean_object* v_instanceMap_5045_; lean_object* v_hoistedDecls_5046_; lean_object* v_proofInfos_5047_; lean_object* v_numBranches_5048_; lean_object* v___x_5050_; uint8_t v_isShared_5051_; uint8_t v_isSharedCheck_5074_; 
v___x_5032_ = lean_st_ref_take(v___y_5024_);
v_congrThms_5033_ = lean_ctor_get(v___x_5032_, 0);
v_simp_5034_ = lean_ctor_get(v___x_5032_, 1);
v_symSimp_5035_ = lean_ctor_get(v___x_5032_, 2);
v_symDSimp_5036_ = lean_ctor_get(v___x_5032_, 3);
v_lastTag_5037_ = lean_ctor_get(v___x_5032_, 4);
v_counters_5038_ = lean_ctor_get(v___x_5032_, 5);
v_splitDiags_5039_ = lean_ctor_get(v___x_5032_, 6);
v_ematchDiags_5040_ = lean_ctor_get(v___x_5032_, 7);
v_lawfulEqCmpMap_5041_ = lean_ctor_get(v___x_5032_, 8);
v_reflCmpMap_5042_ = lean_ctor_get(v___x_5032_, 9);
v_anchors_5043_ = lean_ctor_get(v___x_5032_, 10);
v_fvarAnchors_5044_ = lean_ctor_get(v___x_5032_, 11);
v_instanceMap_5045_ = lean_ctor_get(v___x_5032_, 12);
v_hoistedDecls_5046_ = lean_ctor_get(v___x_5032_, 13);
v_proofInfos_5047_ = lean_ctor_get(v___x_5032_, 14);
v_numBranches_5048_ = lean_ctor_get(v___x_5032_, 15);
v_isSharedCheck_5074_ = !lean_is_exclusive(v___x_5032_);
if (v_isSharedCheck_5074_ == 0)
{
v___x_5050_ = v___x_5032_;
v_isShared_5051_ = v_isSharedCheck_5074_;
goto v_resetjp_5049_;
}
else
{
lean_inc(v_numBranches_5048_);
lean_inc(v_proofInfos_5047_);
lean_inc(v_hoistedDecls_5046_);
lean_inc(v_instanceMap_5045_);
lean_inc(v_fvarAnchors_5044_);
lean_inc(v_anchors_5043_);
lean_inc(v_reflCmpMap_5042_);
lean_inc(v_lawfulEqCmpMap_5041_);
lean_inc(v_ematchDiags_5040_);
lean_inc(v_splitDiags_5039_);
lean_inc(v_counters_5038_);
lean_inc(v_lastTag_5037_);
lean_inc(v_symDSimp_5036_);
lean_inc(v_symSimp_5035_);
lean_inc(v_simp_5034_);
lean_inc(v_congrThms_5033_);
lean_dec(v___x_5032_);
v___x_5050_ = lean_box(0);
v_isShared_5051_ = v_isSharedCheck_5074_;
goto v_resetjp_5049_;
}
v_resetjp_5049_:
{
lean_object* v___x_5052_; lean_object* v___x_5053_; lean_object* v___x_5054_; lean_object* v___x_5055_; lean_object* v___x_5057_; 
v___x_5052_ = lean_unsigned_to_nat(1u);
v___x_5053_ = lean_nat_sub(v___x_5016_, v___x_5052_);
v___x_5054_ = lean_nat_sub(v___x_5053_, v_i_5019_);
lean_dec(v___x_5053_);
v___x_5055_ = lean_nat_sub(v_numBranches_5048_, v___x_5054_);
lean_dec(v___x_5054_);
lean_dec(v_numBranches_5048_);
if (v_isShared_5051_ == 0)
{
lean_ctor_set(v___x_5050_, 15, v___x_5055_);
v___x_5057_ = v___x_5050_;
goto v_reusejp_5056_;
}
else
{
lean_object* v_reuseFailAlloc_5073_; 
v_reuseFailAlloc_5073_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_5073_, 0, v_congrThms_5033_);
lean_ctor_set(v_reuseFailAlloc_5073_, 1, v_simp_5034_);
lean_ctor_set(v_reuseFailAlloc_5073_, 2, v_symSimp_5035_);
lean_ctor_set(v_reuseFailAlloc_5073_, 3, v_symDSimp_5036_);
lean_ctor_set(v_reuseFailAlloc_5073_, 4, v_lastTag_5037_);
lean_ctor_set(v_reuseFailAlloc_5073_, 5, v_counters_5038_);
lean_ctor_set(v_reuseFailAlloc_5073_, 6, v_splitDiags_5039_);
lean_ctor_set(v_reuseFailAlloc_5073_, 7, v_ematchDiags_5040_);
lean_ctor_set(v_reuseFailAlloc_5073_, 8, v_lawfulEqCmpMap_5041_);
lean_ctor_set(v_reuseFailAlloc_5073_, 9, v_reflCmpMap_5042_);
lean_ctor_set(v_reuseFailAlloc_5073_, 10, v_anchors_5043_);
lean_ctor_set(v_reuseFailAlloc_5073_, 11, v_fvarAnchors_5044_);
lean_ctor_set(v_reuseFailAlloc_5073_, 12, v_instanceMap_5045_);
lean_ctor_set(v_reuseFailAlloc_5073_, 13, v_hoistedDecls_5046_);
lean_ctor_set(v_reuseFailAlloc_5073_, 14, v_proofInfos_5047_);
lean_ctor_set(v_reuseFailAlloc_5073_, 15, v___x_5055_);
v___x_5057_ = v_reuseFailAlloc_5073_;
goto v_reusejp_5056_;
}
v_reusejp_5056_:
{
lean_object* v___x_5058_; lean_object* v___y_5059_; uint8_t v___y_5060_; 
v___x_5058_ = lean_st_ref_put(v___y_5024_, v___x_5057_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getHoistedDecls___redArg(v_snd_5017_, v___y_5024_);
v___y_5059_ = _res.v0;
v___y_5060_ = _res.v1;
}
if (v___y_5060_ == 0)
{
lean_object* v_mvarId_5061_; lean_object* v___x_5062_; lean_object* v___x_5063_; lean_object* v___y_5064_; uint8_t v___y_5065_; 
v_mvarId_5061_ = lean_ctor_get(v_snd_5017_, 1);
lean_inc(v_mvarId_5061_);
lean_dec_ref(v_snd_5017_);
v___x_5062_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1);
v___x_5063_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_mkHoistedDecls___boxed), 13, 3);
lean_closure_set(v___x_5063_, 0, v___y_5059_);
lean_closure_set(v___x_5063_, 1, v_falseProof_5020_);
lean_closure_set(v___x_5063_, 2, v___x_5062_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(v_mvarId_5061_, v___x_5063_, v___y_5022_, v___y_5023_, v___y_5024_, v___y_5025_, v___y_5026_, v___y_5027_, v___y_5028_, v___y_5029_, v___y_5030_);
v___y_5064_ = _res.v0;
v___y_5065_ = _res.v1;
}
if (v___y_5065_ == 0)
{
lean_object* v___y_5066_; uint8_t v___y_5067_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assignFalseProof(v___x_5018_, v___y_5064_, v___y_5027_, v___y_5028_, v___y_5029_, v___y_5030_);
v___y_5066_ = _res.v0;
v___y_5067_ = _res.v1;
}
if (v___y_5067_ == 0)
{
lean_object* v___x_5068_; uint8_t v_tag_5069_; 
lean_dec(v___y_5066_);
v___x_5068_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_5068_, 0, v_seq_5021_);
v_tag_5069_ = 0;
struct lean_results_1 _res = {v___x_5068_, v_tag_5069_};
return _res;
}
else
{
uint8_t v_tag_5070_; 
lean_dec(v_seq_5021_);
v_tag_5070_ = 1;
struct lean_results_1 _res = {v___y_5066_, v_tag_5070_};
return _res;
}
}
else
{
uint8_t v_tag_5071_; 
lean_dec(v_seq_5021_);
lean_dec(v___x_5018_);
v_tag_5071_ = 1;
struct lean_results_1 _res = {v___y_5064_, v_tag_5071_};
return _res;
}
}
else
{
uint8_t v_tag_5072_; 
lean_dec(v_seq_5021_);
lean_dec_ref(v_falseProof_5020_);
lean_dec(v___x_5018_);
lean_dec_ref(v_snd_5017_);
v_tag_5072_ = 1;
struct lean_results_1 _res = {v___y_5059_, v_tag_5072_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___boxed(lean_object* v___x_5075_, lean_object* v_snd_5076_, lean_object* v___x_5077_, lean_object* v_i_5078_, lean_object* v_falseProof_5079_, lean_object* v_seq_5080_, lean_object* v___y_5081_, lean_object* v___y_5082_, lean_object* v___y_5083_, lean_object* v___y_5084_, lean_object* v___y_5085_, lean_object* v___y_5086_, lean_object* v___y_5087_, lean_object* v___y_5088_, lean_object* v___y_5089_, lean_object* v___y_5090_){
_start:
{
lean_object* v_res_5091_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1(v___x_5075_, v_snd_5076_, v___x_5077_, v_i_5078_, v_falseProof_5079_, v_seq_5080_, v___y_5081_, v___y_5082_, v___y_5083_, v___y_5084_, v___y_5085_, v___y_5086_, v___y_5087_, v___y_5088_, v___y_5089_);
v_res_5091_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5091_, 0, _res.v0);
}
lean_dec(v___y_5089_);
lean_dec_ref(v___y_5088_);
lean_dec(v___y_5087_);
lean_dec_ref(v___y_5086_);
lean_dec(v___y_5085_);
lean_dec_ref(v___y_5084_);
lean_dec(v___y_5083_);
lean_dec_ref(v___y_5082_);
lean_dec(v___y_5081_);
lean_dec(v_i_5078_);
lean_dec(v___x_5075_);
return v_res_5091_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__1(lean_object* v___x_5092_, lean_object* v_a_5093_, lean_object* v_a_5094_){
_start:
{
if (!lean_is_scalar(v_a_5093_))
{
lean_object* v_head_5096_; lean_object* v_toGoalState_5097_; lean_object* v_tail_5098_; lean_object* v___x_5100_; uint8_t v_isShared_5101_; uint8_t v_isSharedCheck_5149_; 
v_head_5096_ = lean_ctor_get(v_a_5093_, 0);
lean_inc(v_head_5096_);
v_toGoalState_5097_ = lean_ctor_get(v_head_5096_, 0);
lean_inc_ref(v_toGoalState_5097_);
v_tail_5098_ = lean_ctor_get(v_a_5093_, 1);
v_isSharedCheck_5149_ = !lean_is_exclusive(v_a_5093_);
if (v_isSharedCheck_5149_ == 0)
{
lean_object* v_unused_5150_; 
v_unused_5150_ = lean_ctor_get(v_a_5093_, 0);
lean_dec(v_unused_5150_);
v___x_5100_ = v_a_5093_;
v_isShared_5101_ = v_isSharedCheck_5149_;
goto v_resetjp_5099_;
}
else
{
lean_inc(v_tail_5098_);
lean_dec(v_a_5093_);
v___x_5100_ = lean_box(0);
v_isShared_5101_ = v_isSharedCheck_5149_;
goto v_resetjp_5099_;
}
v_resetjp_5099_:
{
lean_object* v_mvarId_5102_; lean_object* v___x_5104_; uint8_t v_isShared_5105_; uint8_t v_isSharedCheck_5147_; 
v_mvarId_5102_ = lean_ctor_get(v_head_5096_, 1);
v_isSharedCheck_5147_ = !lean_is_exclusive(v_head_5096_);
if (v_isSharedCheck_5147_ == 0)
{
lean_object* v_unused_5148_; 
v_unused_5148_ = lean_ctor_get(v_head_5096_, 0);
lean_dec(v_unused_5148_);
v___x_5104_ = v_head_5096_;
v_isShared_5105_ = v_isSharedCheck_5147_;
goto v_resetjp_5103_;
}
else
{
lean_inc(v_mvarId_5102_);
lean_dec(v_head_5096_);
v___x_5104_ = lean_box(0);
v_isShared_5105_ = v_isSharedCheck_5147_;
goto v_resetjp_5103_;
}
v_resetjp_5103_:
{
lean_object* v_nextDeclIdx_5106_; lean_object* v_enodeMap_5107_; lean_object* v_exprs_5108_; lean_object* v_parents_5109_; lean_object* v_congrTable_5110_; lean_object* v_appMap_5111_; lean_object* v_indicesFound_5112_; lean_object* v_toProcess_5113_; lean_object* v_internalizing_5114_; uint8_t v_inconsistent_5115_; lean_object* v_nextIdx_5116_; lean_object* v_newRawFacts_5117_; lean_object* v_facts_5118_; lean_object* v_extThms_5119_; lean_object* v_numExtInstances_5120_; lean_object* v_ematch_5121_; lean_object* v_inj_5122_; lean_object* v_split_5123_; lean_object* v_clean_5124_; lean_object* v_sstates_5125_; lean_object* v_goalStack_5126_; uint64_t v_introBase_5127_; lean_object* v_numIntros_5128_; lean_object* v_relevance_5129_; lean_object* v___x_5131_; uint8_t v_isShared_5132_; uint8_t v_isSharedCheck_5146_; 
v_nextDeclIdx_5106_ = lean_ctor_get(v_toGoalState_5097_, 0);
v_enodeMap_5107_ = lean_ctor_get(v_toGoalState_5097_, 1);
v_exprs_5108_ = lean_ctor_get(v_toGoalState_5097_, 2);
v_parents_5109_ = lean_ctor_get(v_toGoalState_5097_, 3);
v_congrTable_5110_ = lean_ctor_get(v_toGoalState_5097_, 4);
v_appMap_5111_ = lean_ctor_get(v_toGoalState_5097_, 5);
v_indicesFound_5112_ = lean_ctor_get(v_toGoalState_5097_, 6);
v_toProcess_5113_ = lean_ctor_get(v_toGoalState_5097_, 7);
v_internalizing_5114_ = lean_ctor_get(v_toGoalState_5097_, 8);
v_inconsistent_5115_ = lean_ctor_get_uint8(v_toGoalState_5097_, sizeof(void*)*22 + 8);
v_nextIdx_5116_ = lean_ctor_get(v_toGoalState_5097_, 9);
v_newRawFacts_5117_ = lean_ctor_get(v_toGoalState_5097_, 10);
v_facts_5118_ = lean_ctor_get(v_toGoalState_5097_, 11);
v_extThms_5119_ = lean_ctor_get(v_toGoalState_5097_, 12);
v_numExtInstances_5120_ = lean_ctor_get(v_toGoalState_5097_, 13);
v_ematch_5121_ = lean_ctor_get(v_toGoalState_5097_, 14);
v_inj_5122_ = lean_ctor_get(v_toGoalState_5097_, 15);
v_split_5123_ = lean_ctor_get(v_toGoalState_5097_, 16);
v_clean_5124_ = lean_ctor_get(v_toGoalState_5097_, 17);
v_sstates_5125_ = lean_ctor_get(v_toGoalState_5097_, 18);
v_goalStack_5126_ = lean_ctor_get(v_toGoalState_5097_, 19);
v_introBase_5127_ = lean_ctor_get_uint64(v_toGoalState_5097_, sizeof(void*)*22);
v_numIntros_5128_ = lean_ctor_get(v_toGoalState_5097_, 20);
v_relevance_5129_ = lean_ctor_get(v_toGoalState_5097_, 21);
v_isSharedCheck_5146_ = !lean_is_exclusive(v_toGoalState_5097_);
if (v_isSharedCheck_5146_ == 0)
{
v___x_5131_ = v_toGoalState_5097_;
v_isShared_5132_ = v_isSharedCheck_5146_;
goto v_resetjp_5130_;
}
else
{
lean_inc(v_relevance_5129_);
lean_inc(v_numIntros_5128_);
lean_inc(v_goalStack_5126_);
lean_inc(v_sstates_5125_);
lean_inc(v_clean_5124_);
lean_inc(v_split_5123_);
lean_inc(v_inj_5122_);
lean_inc(v_ematch_5121_);
lean_inc(v_numExtInstances_5120_);
lean_inc(v_extThms_5119_);
lean_inc(v_facts_5118_);
lean_inc(v_newRawFacts_5117_);
lean_inc(v_nextIdx_5116_);
lean_inc(v_internalizing_5114_);
lean_inc(v_toProcess_5113_);
lean_inc(v_indicesFound_5112_);
lean_inc(v_appMap_5111_);
lean_inc(v_congrTable_5110_);
lean_inc(v_parents_5109_);
lean_inc(v_exprs_5108_);
lean_inc(v_enodeMap_5107_);
lean_inc(v_nextDeclIdx_5106_);
lean_dec(v_toGoalState_5097_);
v___x_5131_ = lean_box(0);
v_isShared_5132_ = v_isSharedCheck_5146_;
goto v_resetjp_5130_;
}
v_resetjp_5130_:
{
lean_object* v___x_5133_; lean_object* v___x_5134_; lean_object* v___x_5135_; lean_object* v___x_5137_; 
v___x_5133_ = lean_unsigned_to_nat(0u);
v___x_5134_ = lean_array_get_size(v___x_5092_);
v___x_5135_ = l_Array_extract___redArg(v_goalStack_5126_, v___x_5133_, v___x_5134_);
lean_dec_ref(v_goalStack_5126_);
if (v_isShared_5132_ == 0)
{
lean_ctor_set(v___x_5131_, 19, v___x_5135_);
v___x_5137_ = v___x_5131_;
goto v_reusejp_5136_;
}
else
{
lean_object* v_reuseFailAlloc_5145_; 
v_reuseFailAlloc_5145_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_5145_, 0, v_nextDeclIdx_5106_);
lean_ctor_set(v_reuseFailAlloc_5145_, 1, v_enodeMap_5107_);
lean_ctor_set(v_reuseFailAlloc_5145_, 2, v_exprs_5108_);
lean_ctor_set(v_reuseFailAlloc_5145_, 3, v_parents_5109_);
lean_ctor_set(v_reuseFailAlloc_5145_, 4, v_congrTable_5110_);
lean_ctor_set(v_reuseFailAlloc_5145_, 5, v_appMap_5111_);
lean_ctor_set(v_reuseFailAlloc_5145_, 6, v_indicesFound_5112_);
lean_ctor_set(v_reuseFailAlloc_5145_, 7, v_toProcess_5113_);
lean_ctor_set(v_reuseFailAlloc_5145_, 8, v_internalizing_5114_);
lean_ctor_set(v_reuseFailAlloc_5145_, 9, v_nextIdx_5116_);
lean_ctor_set(v_reuseFailAlloc_5145_, 10, v_newRawFacts_5117_);
lean_ctor_set(v_reuseFailAlloc_5145_, 11, v_facts_5118_);
lean_ctor_set(v_reuseFailAlloc_5145_, 12, v_extThms_5119_);
lean_ctor_set(v_reuseFailAlloc_5145_, 13, v_numExtInstances_5120_);
lean_ctor_set(v_reuseFailAlloc_5145_, 14, v_ematch_5121_);
lean_ctor_set(v_reuseFailAlloc_5145_, 15, v_inj_5122_);
lean_ctor_set(v_reuseFailAlloc_5145_, 16, v_split_5123_);
lean_ctor_set(v_reuseFailAlloc_5145_, 17, v_clean_5124_);
lean_ctor_set(v_reuseFailAlloc_5145_, 18, v_sstates_5125_);
lean_ctor_set(v_reuseFailAlloc_5145_, 19, v___x_5135_);
lean_ctor_set(v_reuseFailAlloc_5145_, 20, v_numIntros_5128_);
lean_ctor_set(v_reuseFailAlloc_5145_, 21, v_relevance_5129_);
lean_ctor_set_uint8(v_reuseFailAlloc_5145_, sizeof(void*)*22 + 8, v_inconsistent_5115_);
lean_ctor_set_uint64(v_reuseFailAlloc_5145_, sizeof(void*)*22, v_introBase_5127_);
v___x_5137_ = v_reuseFailAlloc_5145_;
goto v_reusejp_5136_;
}
v_reusejp_5136_:
{
lean_object* v___x_5139_; 
if (v_isShared_5105_ == 0)
{
lean_ctor_set(v___x_5104_, 0, v___x_5137_);
v___x_5139_ = v___x_5104_;
goto v_reusejp_5138_;
}
else
{
lean_object* v_reuseFailAlloc_5144_; 
v_reuseFailAlloc_5144_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5144_, 0, v___x_5137_);
lean_ctor_set(v_reuseFailAlloc_5144_, 1, v_mvarId_5102_);
v___x_5139_ = v_reuseFailAlloc_5144_;
goto v_reusejp_5138_;
}
v_reusejp_5138_:
{
lean_object* v___x_5141_; 
if (v_isShared_5101_ == 0)
{
lean_ctor_set(v___x_5100_, 1, v_a_5094_);
lean_ctor_set(v___x_5100_, 0, v___x_5139_);
v___x_5141_ = v___x_5100_;
goto v_reusejp_5140_;
}
else
{
lean_object* v_reuseFailAlloc_5143_; 
v_reuseFailAlloc_5143_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5143_, 0, v___x_5139_);
lean_ctor_set(v_reuseFailAlloc_5143_, 1, v_a_5094_);
v___x_5141_ = v_reuseFailAlloc_5143_;
goto v_reusejp_5140_;
}
v_reusejp_5140_:
{
v_a_5093_ = v_tail_5098_;
v_a_5094_ = v___x_5141_;
goto _start;
}
}
}
}
}
}
}
else
{
lean_object* v___x_5095_; 
v___x_5095_ = l_List_reverse___redArg(v_a_5094_);
return v___x_5095_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__1___boxed(lean_object* v___x_5151_, lean_object* v_a_5152_, lean_object* v_a_5153_){
_start:
{
lean_object* v_res_5154_; 
v_res_5154_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__1(v___x_5151_, v_a_5152_, v_a_5153_);
lean_dec_ref(v___x_5151_);
return v_res_5154_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__0(lean_object* v___x_5155_, lean_object* v_gs_5156_){
_start:
{
lean_object* v___x_5157_; lean_object* v___x_5158_; 
v___x_5157_ = lean_box(0);
v___x_5158_ = l_List_mapTR_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__1(v___x_5155_, v_gs_5156_, v___x_5157_);
return v___x_5158_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__0___boxed(lean_object* v___x_5159_, lean_object* v_gs_5160_){
_start:
{
lean_object* v_res_5161_; 
v_res_5161_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__0(v___x_5159_, v_gs_5160_);
lean_dec_ref(v___x_5159_);
return v_res_5161_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg(lean_object* v_kp_5162_, lean_object* v_a_5163_, lean_object* v_goal_5164_, lean_object* v___x_5165_, lean_object* v_snd_5166_, lean_object* v___x_5167_, uint8_t v_stopAtFirstFailure_5168_, lean_object* v___x_5169_, lean_object* v_as_x27_5170_, lean_object* v_b_5171_, lean_object* v___y_5172_, lean_object* v___y_5173_, lean_object* v___y_5174_, lean_object* v___y_5175_, lean_object* v___y_5176_, lean_object* v___y_5177_, lean_object* v___y_5178_, lean_object* v___y_5179_, lean_object* v___y_5180_){
_start:
{
if (!lean_is_scalar(v_as_x27_5170_))
{
lean_object* v_snd_5183_; lean_object* v___x_5185_; uint8_t v_isShared_5186_; uint8_t v_isSharedCheck_5412_; 
v_snd_5183_ = lean_ctor_get(v_b_5171_, 1);
v_isSharedCheck_5412_ = !lean_is_exclusive(v_b_5171_);
if (v_isSharedCheck_5412_ == 0)
{
lean_object* v_unused_5413_; 
v_unused_5413_ = lean_ctor_get(v_b_5171_, 0);
lean_dec(v_unused_5413_);
v___x_5185_ = v_b_5171_;
v_isShared_5186_ = v_isSharedCheck_5412_;
goto v_resetjp_5184_;
}
else
{
lean_inc(v_snd_5183_);
lean_dec(v_b_5171_);
v___x_5185_ = lean_box(0);
v_isShared_5186_ = v_isSharedCheck_5412_;
goto v_resetjp_5184_;
}
v_resetjp_5184_:
{
lean_object* v_snd_5187_; lean_object* v_snd_5188_; lean_object* v_snd_5189_; lean_object* v_head_5190_; lean_object* v_tail_5191_; lean_object* v_fst_5192_; lean_object* v___x_5194_; uint8_t v_isShared_5195_; uint8_t v_isSharedCheck_5410_; 
v_snd_5187_ = lean_ctor_get(v_snd_5183_, 1);
lean_inc(v_snd_5187_);
v_snd_5188_ = lean_ctor_get(v_snd_5187_, 1);
lean_inc(v_snd_5188_);
v_snd_5189_ = lean_ctor_get(v_snd_5188_, 1);
lean_inc(v_snd_5189_);
v_head_5190_ = lean_ctor_get(v_as_x27_5170_, 0);
v_tail_5191_ = lean_ctor_get(v_as_x27_5170_, 1);
v_fst_5192_ = lean_ctor_get(v_snd_5183_, 0);
v_isSharedCheck_5410_ = !lean_is_exclusive(v_snd_5183_);
if (v_isSharedCheck_5410_ == 0)
{
lean_object* v_unused_5411_; 
v_unused_5411_ = lean_ctor_get(v_snd_5183_, 1);
lean_dec(v_unused_5411_);
v___x_5194_ = v_snd_5183_;
v_isShared_5195_ = v_isSharedCheck_5410_;
goto v_resetjp_5193_;
}
else
{
lean_inc(v_fst_5192_);
lean_dec(v_snd_5183_);
v___x_5194_ = lean_box(0);
v_isShared_5195_ = v_isSharedCheck_5410_;
goto v_resetjp_5193_;
}
v_resetjp_5193_:
{
lean_object* v_fst_5196_; lean_object* v___x_5198_; uint8_t v_isShared_5199_; uint8_t v_isSharedCheck_5408_; 
v_fst_5196_ = lean_ctor_get(v_snd_5187_, 0);
v_isSharedCheck_5408_ = !lean_is_exclusive(v_snd_5187_);
if (v_isSharedCheck_5408_ == 0)
{
lean_object* v_unused_5409_; 
v_unused_5409_ = lean_ctor_get(v_snd_5187_, 1);
lean_dec(v_unused_5409_);
v___x_5198_ = v_snd_5187_;
v_isShared_5199_ = v_isSharedCheck_5408_;
goto v_resetjp_5197_;
}
else
{
lean_inc(v_fst_5196_);
lean_dec(v_snd_5187_);
v___x_5198_ = lean_box(0);
v_isShared_5199_ = v_isSharedCheck_5408_;
goto v_resetjp_5197_;
}
v_resetjp_5197_:
{
lean_object* v_fst_5200_; lean_object* v___x_5202_; uint8_t v_isShared_5203_; uint8_t v_isSharedCheck_5406_; 
v_fst_5200_ = lean_ctor_get(v_snd_5188_, 0);
v_isSharedCheck_5406_ = !lean_is_exclusive(v_snd_5188_);
if (v_isSharedCheck_5406_ == 0)
{
lean_object* v_unused_5407_; 
v_unused_5407_ = lean_ctor_get(v_snd_5188_, 1);
lean_dec(v_unused_5407_);
v___x_5202_ = v_snd_5188_;
v_isShared_5203_ = v_isSharedCheck_5406_;
goto v_resetjp_5201_;
}
else
{
lean_inc(v_fst_5200_);
lean_dec(v_snd_5188_);
v___x_5202_ = lean_box(0);
v_isShared_5203_ = v_isSharedCheck_5406_;
goto v_resetjp_5201_;
}
v_resetjp_5201_:
{
lean_object* v_start_5204_; lean_object* v_stop_5205_; lean_object* v_step_5206_; lean_object* v___x_5207_; uint8_t v___x_5208_; 
v_start_5204_ = lean_ctor_get(v_snd_5189_, 0);
v_stop_5205_ = lean_ctor_get(v_snd_5189_, 1);
v_step_5206_ = lean_ctor_get(v_snd_5189_, 2);
v___x_5207_ = lean_box(0);
v___x_5208_ = lean_nat_dec_lt(v_start_5204_, v_stop_5205_);
if (v___x_5208_ == 0)
{
lean_object* v___x_5210_; 
lean_dec(v___x_5167_);
lean_dec_ref(v_snd_5166_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
if (v_isShared_5203_ == 0)
{
v___x_5210_ = v___x_5202_;
goto v_reusejp_5209_;
}
else
{
lean_object* v_reuseFailAlloc_5221_; 
v_reuseFailAlloc_5221_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5221_, 0, v_fst_5200_);
lean_ctor_set(v_reuseFailAlloc_5221_, 1, v_snd_5189_);
v___x_5210_ = v_reuseFailAlloc_5221_;
goto v_reusejp_5209_;
}
v_reusejp_5209_:
{
lean_object* v___x_5212_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5210_);
v___x_5212_ = v___x_5198_;
goto v_reusejp_5211_;
}
else
{
lean_object* v_reuseFailAlloc_5220_; 
v_reuseFailAlloc_5220_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5220_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5220_, 1, v___x_5210_);
v___x_5212_ = v_reuseFailAlloc_5220_;
goto v_reusejp_5211_;
}
v_reusejp_5211_:
{
lean_object* v___x_5214_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5212_);
v___x_5214_ = v___x_5194_;
goto v_reusejp_5213_;
}
else
{
lean_object* v_reuseFailAlloc_5219_; 
v_reuseFailAlloc_5219_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5219_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5219_, 1, v___x_5212_);
v___x_5214_ = v_reuseFailAlloc_5219_;
goto v_reusejp_5213_;
}
v_reusejp_5213_:
{
lean_object* v___x_5216_; 
if (v_isShared_5186_ == 0)
{
lean_ctor_set(v___x_5185_, 1, v___x_5214_);
lean_ctor_set(v___x_5185_, 0, v___x_5207_);
v___x_5216_ = v___x_5185_;
goto v_reusejp_5215_;
}
else
{
lean_object* v_reuseFailAlloc_5218_; 
v_reuseFailAlloc_5218_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5218_, 0, v___x_5207_);
lean_ctor_set(v_reuseFailAlloc_5218_, 1, v___x_5214_);
v___x_5216_ = v_reuseFailAlloc_5218_;
goto v_reusejp_5215_;
}
v_reusejp_5215_:
{
uint8_t v_tag_5217_; 
v_tag_5217_ = 0;
struct lean_results_1 _res = {v___x_5216_, v_tag_5217_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_5223_; uint8_t v_isShared_5224_; uint8_t v_isSharedCheck_5402_; 
lean_inc(v_step_5206_);
lean_inc(v_stop_5205_);
lean_inc(v_start_5204_);
v_isSharedCheck_5402_ = !lean_is_exclusive(v_snd_5189_);
if (v_isSharedCheck_5402_ == 0)
{
lean_object* v_unused_5403_; lean_object* v_unused_5404_; lean_object* v_unused_5405_; 
v_unused_5403_ = lean_ctor_get(v_snd_5189_, 2);
lean_dec(v_unused_5403_);
v_unused_5404_ = lean_ctor_get(v_snd_5189_, 1);
lean_dec(v_unused_5404_);
v_unused_5405_ = lean_ctor_get(v_snd_5189_, 0);
lean_dec(v_unused_5405_);
v___x_5223_ = v_snd_5189_;
v_isShared_5224_ = v_isSharedCheck_5402_;
goto v_resetjp_5222_;
}
else
{
lean_dec(v_snd_5189_);
v___x_5223_ = lean_box(0);
v_isShared_5224_ = v_isSharedCheck_5402_;
goto v_resetjp_5222_;
}
v_resetjp_5222_:
{
lean_object* v___x_5225_; lean_object* v___x_5227_; 
v___x_5225_ = lean_nat_add(v_start_5204_, v_step_5206_);
if (v_isShared_5224_ == 0)
{
lean_ctor_set(v___x_5223_, 0, v___x_5225_);
v___x_5227_ = v___x_5223_;
goto v_reusejp_5226_;
}
else
{
lean_object* v_reuseFailAlloc_5401_; 
v_reuseFailAlloc_5401_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_5401_, 0, v___x_5225_);
lean_ctor_set(v_reuseFailAlloc_5401_, 1, v_stop_5205_);
lean_ctor_set(v_reuseFailAlloc_5401_, 2, v_step_5206_);
v___x_5227_ = v_reuseFailAlloc_5401_;
goto v_reusejp_5226_;
}
v_reusejp_5226_:
{
lean_object* v___x_5228_; 
lean_inc_ref(v_kp_5162_);
lean_inc(v___y_5180_);
lean_inc_ref(v___y_5179_);
lean_inc(v___y_5178_);
lean_inc_ref(v___y_5177_);
lean_inc(v___y_5176_);
lean_inc_ref(v___y_5175_);
lean_inc(v___y_5174_);
lean_inc_ref(v___y_5173_);
lean_inc(v___y_5172_);
lean_inc(v_head_5190_);
v___x_5228_ = lean_apply_11(v_kp_5162_, v_head_5190_, v___y_5172_, v___y_5173_, v___y_5174_, v___y_5175_, v___y_5176_, v___y_5177_, v___y_5178_, v___y_5179_, v___y_5180_, lean_box(0));
if (lean_ptr_tag(v___x_5228_) == 0)
{
lean_object* v_a_5229_; lean_object* v___x_5231_; uint8_t v_isShared_5232_; uint8_t v_isSharedCheck_5398_; 
v_a_5229_ = lean_ctor_get(v___x_5228_, 0);
v_isSharedCheck_5398_ = !lean_is_exclusive(v___x_5228_);
if (v_isSharedCheck_5398_ == 0)
{
v___x_5231_ = v___x_5228_;
v_isShared_5232_ = v_isSharedCheck_5398_;
goto v_resetjp_5230_;
}
else
{
lean_inc(v_a_5229_);
lean_dec(v___x_5228_);
v___x_5231_ = lean_box(0);
v_isShared_5232_ = v_isSharedCheck_5398_;
goto v_resetjp_5230_;
}
v_resetjp_5230_:
{
if (lean_obj_tag(v_a_5229_) == 0)
{
lean_object* v_seq_5233_; lean_object* v_ncb_x3f_5235_; lean_object* v_mvarId_5266_; lean_object* v___y_5267_; uint8_t v___y_5268_; 
lean_del_object(v___x_5231_);
v_seq_5233_ = lean_ctor_get(v_a_5229_, 0);
lean_inc(v_seq_5233_);
lean_dec_ref_known(v_a_5229_, 1);
v_mvarId_5266_ = lean_ctor_get(v_head_5190_, 1);
lean_inc(v_mvarId_5266_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f(v_mvarId_5266_, v___y_5172_, v___y_5173_, v___y_5174_, v___y_5175_, v___y_5176_, v___y_5177_, v___y_5178_, v___y_5179_, v___y_5180_);
v___y_5267_ = _res.v0;
v___y_5268_ = _res.v1;
}
if (v___y_5268_ == 0)
{
if (lean_obj_tag(v___y_5267_) == 1)
{
lean_object* v_val_5269_; lean_object* v___x_5271_; uint8_t v_isShared_5272_; uint8_t v_isSharedCheck_5297_; 
v_val_5269_ = lean_ctor_get(v___y_5267_, 0);
v_isSharedCheck_5297_ = !lean_is_exclusive(v___y_5267_);
if (v_isSharedCheck_5297_ == 0)
{
v___x_5271_ = v___y_5267_;
v_isShared_5272_ = v_isSharedCheck_5297_;
goto v_resetjp_5270_;
}
else
{
lean_inc(v_val_5269_);
lean_dec(v___y_5267_);
v___x_5271_ = lean_box(0);
v_isShared_5272_ = v_isSharedCheck_5297_;
goto v_resetjp_5270_;
}
v_resetjp_5270_:
{
lean_object* v___y_5273_; uint8_t v___y_5274_; 
lean_inc(v_seq_5233_);
lean_inc_ref(v_goal_5164_);
lean_inc(v_a_5163_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_checkSeqAt(v_a_5163_, v_goal_5164_, v_seq_5233_, v___y_5172_, v___y_5173_, v___y_5174_, v___y_5175_, v___y_5176_, v___y_5177_, v___y_5178_, v___y_5179_, v___y_5180_);
v___y_5273_ = _res.v0;
v___y_5274_ = _res.v1;
}
if (v___y_5274_ == 0)
{
uint8_t v___x_5275_; 
v___x_5275_ = lean_unbox(v___y_5273_);
lean_dec(v___y_5273_);
if (v___x_5275_ == 0)
{
if (!lean_is_scalar(v_fst_5200_))
{
lean_del_object(v___x_5271_);
lean_dec(v_val_5269_);
lean_dec(v_start_5204_);
v_ncb_x3f_5235_ = v_fst_5200_;
goto v___jp_5234_;
}
else
{
lean_object* v___y_5276_; uint8_t v___y_5277_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_saveState___redArg(v___y_5174_, v___y_5178_, v___y_5180_);
v___y_5276_ = _res.v0;
v___y_5277_ = _res.v1;
}
if (v___y_5277_ == 0)
{
lean_object* v___x_5278_; lean_object* v___x_5279_; lean_object* v___x_5280_; lean_object* v___x_5282_; 
lean_inc(v_seq_5233_);
v___x_5278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5278_, 0, v_val_5269_);
lean_ctor_set(v___x_5278_, 1, v_seq_5233_);
v___x_5279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5279_, 0, v_start_5204_);
lean_ctor_set(v___x_5279_, 1, v___x_5278_);
v___x_5280_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5280_, 0, v___y_5276_);
lean_ctor_set(v___x_5280_, 1, v___x_5279_);
if (v_isShared_5272_ == 0)
{
lean_ctor_set(v___x_5271_, 0, v___x_5280_);
v___x_5282_ = v___x_5271_;
goto v_reusejp_5281_;
}
else
{
lean_object* v_reuseFailAlloc_5283_; 
v_reuseFailAlloc_5283_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5283_, 0, v___x_5280_);
v___x_5282_ = v_reuseFailAlloc_5283_;
goto v_reusejp_5281_;
}
v_reusejp_5281_:
{
v_ncb_x3f_5235_ = v___x_5282_;
goto v___jp_5234_;
}
}
else
{
uint8_t v_tag_5284_; 
lean_del_object(v___x_5271_);
lean_dec(v_val_5269_);
lean_dec(v_seq_5233_);
lean_dec_ref(v___x_5227_);
lean_dec(v_start_5204_);
lean_del_object(v___x_5202_);
lean_del_object(v___x_5198_);
lean_dec(v_fst_5196_);
lean_del_object(v___x_5194_);
lean_dec(v_fst_5192_);
lean_del_object(v___x_5185_);
lean_dec(v___x_5167_);
lean_dec_ref(v_snd_5166_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
v_tag_5284_ = 1;
struct lean_results_1 _res = {v___y_5276_, v_tag_5284_};
return _res;
}
}
}
else
{
lean_object* v___y_5285_; uint8_t v___y_5286_; 
lean_del_object(v___x_5202_);
lean_del_object(v___x_5198_);
lean_del_object(v___x_5194_);
lean_del_object(v___x_5185_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1(v___x_5165_, v_snd_5166_, v___x_5167_, v_start_5204_, v_val_5269_, v_seq_5233_, v___y_5172_, v___y_5173_, v___y_5174_, v___y_5175_, v___y_5176_, v___y_5177_, v___y_5178_, v___y_5179_, v___y_5180_);
v___y_5285_ = _res.v0;
v___y_5286_ = _res.v1;
}
lean_dec(v_start_5204_);
if (v___y_5286_ == 0)
{
lean_object* v___x_5288_; 
if (v_isShared_5272_ == 0)
{
lean_ctor_set(v___x_5271_, 0, v___y_5285_);
v___x_5288_ = v___x_5271_;
goto v_reusejp_5287_;
}
else
{
lean_object* v_reuseFailAlloc_5294_; 
v_reuseFailAlloc_5294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5294_, 0, v___y_5285_);
v___x_5288_ = v_reuseFailAlloc_5294_;
goto v_reusejp_5287_;
}
v_reusejp_5287_:
{
lean_object* v___x_5289_; lean_object* v___x_5290_; lean_object* v___x_5291_; lean_object* v___x_5292_; uint8_t v_tag_5293_; 
v___x_5289_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5289_, 0, v_fst_5200_);
lean_ctor_set(v___x_5289_, 1, v___x_5227_);
v___x_5290_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5290_, 0, v_fst_5196_);
lean_ctor_set(v___x_5290_, 1, v___x_5289_);
v___x_5291_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5291_, 0, v_fst_5192_);
lean_ctor_set(v___x_5291_, 1, v___x_5290_);
v___x_5292_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5292_, 0, v___x_5288_);
lean_ctor_set(v___x_5292_, 1, v___x_5291_);
v_tag_5293_ = 0;
struct lean_results_1 _res = {v___x_5292_, v_tag_5293_};
return _res;
}
}
else
{
uint8_t v_tag_5295_; 
lean_del_object(v___x_5271_);
lean_dec_ref(v___x_5227_);
lean_dec(v_fst_5200_);
lean_dec(v_fst_5196_);
lean_dec(v_fst_5192_);
v_tag_5295_ = 1;
struct lean_results_1 _res = {v___y_5285_, v_tag_5295_};
return _res;
}
}
}
else
{
uint8_t v_tag_5296_; 
lean_del_object(v___x_5271_);
lean_dec(v_val_5269_);
lean_dec(v_seq_5233_);
lean_dec_ref(v___x_5227_);
lean_dec(v_start_5204_);
lean_del_object(v___x_5202_);
lean_dec(v_fst_5200_);
lean_del_object(v___x_5198_);
lean_dec(v_fst_5196_);
lean_del_object(v___x_5194_);
lean_dec(v_fst_5192_);
lean_del_object(v___x_5185_);
lean_dec(v___x_5167_);
lean_dec_ref(v_snd_5166_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
v_tag_5296_ = 1;
struct lean_results_1 _res = {v___y_5273_, v_tag_5296_};
return _res;
}
}
}
else
{
uint8_t v___x_5298_; 
lean_dec(v___y_5267_);
lean_dec(v_start_5204_);
lean_del_object(v___x_5202_);
lean_del_object(v___x_5198_);
lean_del_object(v___x_5194_);
lean_del_object(v___x_5185_);
v___x_5298_ = l_List_isEmpty___redArg(v_seq_5233_);
if (v___x_5298_ == 0)
{
lean_object* v___x_5299_; lean_object* v___x_5300_; lean_object* v___x_5301_; lean_object* v___x_5302_; lean_object* v___x_5303_; 
v___x_5299_ = lean_array_push(v_fst_5192_, v_seq_5233_);
v___x_5300_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5300_, 0, v_fst_5200_);
lean_ctor_set(v___x_5300_, 1, v___x_5227_);
v___x_5301_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5301_, 0, v_fst_5196_);
lean_ctor_set(v___x_5301_, 1, v___x_5300_);
v___x_5302_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5302_, 0, v___x_5299_);
lean_ctor_set(v___x_5302_, 1, v___x_5301_);
v___x_5303_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5303_, 0, v___x_5207_);
lean_ctor_set(v___x_5303_, 1, v___x_5302_);
v_as_x27_5170_ = v_tail_5191_;
v_b_5171_ = v___x_5303_;
goto _start;
}
else
{
lean_object* v___x_5306_; lean_object* v___x_5307_; lean_object* v___x_5308_; lean_object* v___x_5309_; 
lean_dec(v_seq_5233_);
v___x_5306_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5306_, 0, v_fst_5200_);
lean_ctor_set(v___x_5306_, 1, v___x_5227_);
v___x_5307_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5307_, 0, v_fst_5196_);
lean_ctor_set(v___x_5307_, 1, v___x_5306_);
v___x_5308_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5308_, 0, v_fst_5192_);
lean_ctor_set(v___x_5308_, 1, v___x_5307_);
v___x_5309_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5309_, 0, v___x_5207_);
lean_ctor_set(v___x_5309_, 1, v___x_5308_);
v_as_x27_5170_ = v_tail_5191_;
v_b_5171_ = v___x_5309_;
goto _start;
}
}
}
else
{
uint8_t v_tag_5312_; 
lean_dec(v_seq_5233_);
lean_dec_ref(v___x_5227_);
lean_dec(v_start_5204_);
lean_del_object(v___x_5202_);
lean_dec(v_fst_5200_);
lean_del_object(v___x_5198_);
lean_dec(v_fst_5196_);
lean_del_object(v___x_5194_);
lean_dec(v_fst_5192_);
lean_del_object(v___x_5185_);
lean_dec(v___x_5167_);
lean_dec_ref(v_snd_5166_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
v_tag_5312_ = 1;
struct lean_results_1 _res = {v___y_5267_, v_tag_5312_};
return _res;
}
v___jp_5234_:
{
uint8_t v___x_5236_; 
v___x_5236_ = l_List_isEmpty___redArg(v_seq_5233_);
if (v___x_5236_ == 0)
{
lean_object* v___x_5237_; lean_object* v___x_5239_; 
v___x_5237_ = lean_array_push(v_fst_5192_, v_seq_5233_);
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5227_);
lean_ctor_set(v___x_5202_, 0, v_ncb_x3f_5235_);
v___x_5239_ = v___x_5202_;
goto v_reusejp_5238_;
}
else
{
lean_object* v_reuseFailAlloc_5251_; 
v_reuseFailAlloc_5251_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5251_, 0, v_ncb_x3f_5235_);
lean_ctor_set(v_reuseFailAlloc_5251_, 1, v___x_5227_);
v___x_5239_ = v_reuseFailAlloc_5251_;
goto v_reusejp_5238_;
}
v_reusejp_5238_:
{
lean_object* v___x_5241_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5239_);
v___x_5241_ = v___x_5198_;
goto v_reusejp_5240_;
}
else
{
lean_object* v_reuseFailAlloc_5250_; 
v_reuseFailAlloc_5250_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5250_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5250_, 1, v___x_5239_);
v___x_5241_ = v_reuseFailAlloc_5250_;
goto v_reusejp_5240_;
}
v_reusejp_5240_:
{
lean_object* v___x_5243_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5241_);
lean_ctor_set(v___x_5194_, 0, v___x_5237_);
v___x_5243_ = v___x_5194_;
goto v_reusejp_5242_;
}
else
{
lean_object* v_reuseFailAlloc_5249_; 
v_reuseFailAlloc_5249_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5249_, 0, v___x_5237_);
lean_ctor_set(v_reuseFailAlloc_5249_, 1, v___x_5241_);
v___x_5243_ = v_reuseFailAlloc_5249_;
goto v_reusejp_5242_;
}
v_reusejp_5242_:
{
lean_object* v___x_5245_; 
if (v_isShared_5186_ == 0)
{
lean_ctor_set(v___x_5185_, 1, v___x_5243_);
lean_ctor_set(v___x_5185_, 0, v___x_5207_);
v___x_5245_ = v___x_5185_;
goto v_reusejp_5244_;
}
else
{
lean_object* v_reuseFailAlloc_5248_; 
v_reuseFailAlloc_5248_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5248_, 0, v___x_5207_);
lean_ctor_set(v_reuseFailAlloc_5248_, 1, v___x_5243_);
v___x_5245_ = v_reuseFailAlloc_5248_;
goto v_reusejp_5244_;
}
v_reusejp_5244_:
{
v_as_x27_5170_ = v_tail_5191_;
v_b_5171_ = v___x_5245_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_5253_; 
lean_dec(v_seq_5233_);
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5227_);
lean_ctor_set(v___x_5202_, 0, v_ncb_x3f_5235_);
v___x_5253_ = v___x_5202_;
goto v_reusejp_5252_;
}
else
{
lean_object* v_reuseFailAlloc_5265_; 
v_reuseFailAlloc_5265_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5265_, 0, v_ncb_x3f_5235_);
lean_ctor_set(v_reuseFailAlloc_5265_, 1, v___x_5227_);
v___x_5253_ = v_reuseFailAlloc_5265_;
goto v_reusejp_5252_;
}
v_reusejp_5252_:
{
lean_object* v___x_5255_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5253_);
v___x_5255_ = v___x_5198_;
goto v_reusejp_5254_;
}
else
{
lean_object* v_reuseFailAlloc_5264_; 
v_reuseFailAlloc_5264_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5264_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5264_, 1, v___x_5253_);
v___x_5255_ = v_reuseFailAlloc_5264_;
goto v_reusejp_5254_;
}
v_reusejp_5254_:
{
lean_object* v___x_5257_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5255_);
v___x_5257_ = v___x_5194_;
goto v_reusejp_5256_;
}
else
{
lean_object* v_reuseFailAlloc_5263_; 
v_reuseFailAlloc_5263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5263_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5263_, 1, v___x_5255_);
v___x_5257_ = v_reuseFailAlloc_5263_;
goto v_reusejp_5256_;
}
v_reusejp_5256_:
{
lean_object* v___x_5259_; 
if (v_isShared_5186_ == 0)
{
lean_ctor_set(v___x_5185_, 1, v___x_5257_);
lean_ctor_set(v___x_5185_, 0, v___x_5207_);
v___x_5259_ = v___x_5185_;
goto v_reusejp_5258_;
}
else
{
lean_object* v_reuseFailAlloc_5262_; 
v_reuseFailAlloc_5262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5262_, 0, v___x_5207_);
lean_ctor_set(v_reuseFailAlloc_5262_, 1, v___x_5257_);
v___x_5259_ = v_reuseFailAlloc_5262_;
goto v_reusejp_5258_;
}
v_reusejp_5258_:
{
v_as_x27_5170_ = v_tail_5191_;
v_b_5171_ = v___x_5259_;
goto _start;
}
}
}
}
}
}
}
else
{
lean_dec(v_start_5204_);
if (lean_obj_tag(v_fst_5200_) == 1)
{
lean_object* v_val_5313_; lean_object* v_snd_5314_; lean_object* v_snd_5315_; lean_object* v_fst_5316_; lean_object* v___x_5318_; uint8_t v_isShared_5319_; uint8_t v_isSharedCheck_5354_; 
lean_dec_ref_known(v_a_5229_, 1);
lean_del_object(v___x_5198_);
lean_del_object(v___x_5194_);
lean_del_object(v___x_5185_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
v_val_5313_ = lean_ctor_get(v_fst_5200_, 0);
lean_inc(v_val_5313_);
v_snd_5314_ = lean_ctor_get(v_val_5313_, 1);
lean_inc(v_snd_5314_);
v_snd_5315_ = lean_ctor_get(v_snd_5314_, 1);
lean_inc(v_snd_5315_);
v_fst_5316_ = lean_ctor_get(v_val_5313_, 0);
v_isSharedCheck_5354_ = !lean_is_exclusive(v_val_5313_);
if (v_isSharedCheck_5354_ == 0)
{
lean_object* v_unused_5355_; 
v_unused_5355_ = lean_ctor_get(v_val_5313_, 1);
lean_dec(v_unused_5355_);
v___x_5318_ = v_val_5313_;
v_isShared_5319_ = v_isSharedCheck_5354_;
goto v_resetjp_5317_;
}
else
{
lean_inc(v_fst_5316_);
lean_dec(v_val_5313_);
v___x_5318_ = lean_box(0);
v_isShared_5319_ = v_isSharedCheck_5354_;
goto v_resetjp_5317_;
}
v_resetjp_5317_:
{
lean_object* v_fst_5320_; lean_object* v___x_5322_; uint8_t v_isShared_5323_; uint8_t v_isSharedCheck_5352_; 
v_fst_5320_ = lean_ctor_get(v_snd_5314_, 0);
v_isSharedCheck_5352_ = !lean_is_exclusive(v_snd_5314_);
if (v_isSharedCheck_5352_ == 0)
{
lean_object* v_unused_5353_; 
v_unused_5353_ = lean_ctor_get(v_snd_5314_, 1);
lean_dec(v_unused_5353_);
v___x_5322_ = v_snd_5314_;
v_isShared_5323_ = v_isSharedCheck_5352_;
goto v_resetjp_5321_;
}
else
{
lean_inc(v_fst_5320_);
lean_dec(v_snd_5314_);
v___x_5322_ = lean_box(0);
v_isShared_5323_ = v_isSharedCheck_5352_;
goto v_resetjp_5321_;
}
v_resetjp_5321_:
{
lean_object* v_fst_5324_; lean_object* v_snd_5325_; lean_object* v___x_5327_; uint8_t v_isShared_5328_; uint8_t v_isSharedCheck_5351_; 
v_fst_5324_ = lean_ctor_get(v_snd_5315_, 0);
v_snd_5325_ = lean_ctor_get(v_snd_5315_, 1);
v_isSharedCheck_5351_ = !lean_is_exclusive(v_snd_5315_);
if (v_isSharedCheck_5351_ == 0)
{
v___x_5327_ = v_snd_5315_;
v_isShared_5328_ = v_isSharedCheck_5351_;
goto v_resetjp_5326_;
}
else
{
lean_inc(v_snd_5325_);
lean_inc(v_fst_5324_);
lean_dec(v_snd_5315_);
v___x_5327_ = lean_box(0);
v_isShared_5328_ = v_isSharedCheck_5351_;
goto v_resetjp_5326_;
}
v_resetjp_5326_:
{
lean_object* v___y_5329_; uint8_t v___y_5330_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SavedState_restore___redArg(v_fst_5316_, v___y_5174_, v___y_5178_, v___y_5180_);
v___y_5329_ = _res.v0;
v___y_5330_ = _res.v1;
}
if (v___y_5330_ == 0)
{
lean_object* v___y_5331_; uint8_t v___y_5332_; 
lean_dec(v___y_5329_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1(v___x_5165_, v_snd_5166_, v___x_5167_, v_fst_5320_, v_fst_5324_, v_snd_5325_, v___y_5172_, v___y_5173_, v___y_5174_, v___y_5175_, v___y_5176_, v___y_5177_, v___y_5178_, v___y_5179_, v___y_5180_);
v___y_5331_ = _res.v0;
v___y_5332_ = _res.v1;
}
lean_dec(v_fst_5320_);
if (v___y_5332_ == 0)
{
lean_object* v___x_5334_; 
if (v_isShared_5232_ == 0)
{
lean_ctor_set_tag(v___x_5231_, 1);
lean_ctor_set(v___x_5231_, 0, v___y_5331_);
v___x_5334_ = v___x_5231_;
goto v_reusejp_5333_;
}
else
{
lean_object* v_reuseFailAlloc_5348_; 
v_reuseFailAlloc_5348_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5348_, 0, v___y_5331_);
v___x_5334_ = v_reuseFailAlloc_5348_;
goto v_reusejp_5333_;
}
v_reusejp_5333_:
{
lean_object* v___x_5336_; 
if (v_isShared_5328_ == 0)
{
lean_ctor_set(v___x_5327_, 1, v___x_5227_);
lean_ctor_set(v___x_5327_, 0, v_fst_5200_);
v___x_5336_ = v___x_5327_;
goto v_reusejp_5335_;
}
else
{
lean_object* v_reuseFailAlloc_5347_; 
v_reuseFailAlloc_5347_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5347_, 0, v_fst_5200_);
lean_ctor_set(v_reuseFailAlloc_5347_, 1, v___x_5227_);
v___x_5336_ = v_reuseFailAlloc_5347_;
goto v_reusejp_5335_;
}
v_reusejp_5335_:
{
lean_object* v___x_5338_; 
if (v_isShared_5323_ == 0)
{
lean_ctor_set(v___x_5322_, 1, v___x_5336_);
lean_ctor_set(v___x_5322_, 0, v_fst_5196_);
v___x_5338_ = v___x_5322_;
goto v_reusejp_5337_;
}
else
{
lean_object* v_reuseFailAlloc_5346_; 
v_reuseFailAlloc_5346_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5346_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5346_, 1, v___x_5336_);
v___x_5338_ = v_reuseFailAlloc_5346_;
goto v_reusejp_5337_;
}
v_reusejp_5337_:
{
lean_object* v___x_5340_; 
if (v_isShared_5319_ == 0)
{
lean_ctor_set(v___x_5318_, 1, v___x_5338_);
lean_ctor_set(v___x_5318_, 0, v_fst_5192_);
v___x_5340_ = v___x_5318_;
goto v_reusejp_5339_;
}
else
{
lean_object* v_reuseFailAlloc_5345_; 
v_reuseFailAlloc_5345_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5345_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5345_, 1, v___x_5338_);
v___x_5340_ = v_reuseFailAlloc_5345_;
goto v_reusejp_5339_;
}
v_reusejp_5339_:
{
lean_object* v___x_5342_; 
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5340_);
lean_ctor_set(v___x_5202_, 0, v___x_5334_);
v___x_5342_ = v___x_5202_;
goto v_reusejp_5341_;
}
else
{
lean_object* v_reuseFailAlloc_5344_; 
v_reuseFailAlloc_5344_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5344_, 0, v___x_5334_);
lean_ctor_set(v_reuseFailAlloc_5344_, 1, v___x_5340_);
v___x_5342_ = v_reuseFailAlloc_5344_;
goto v_reusejp_5341_;
}
v_reusejp_5341_:
{
uint8_t v_tag_5343_; 
v_tag_5343_ = 0;
struct lean_results_1 _res = {v___x_5342_, v_tag_5343_};
return _res;
}
}
}
}
}
}
else
{
uint8_t v_tag_5349_; 
lean_del_object(v___x_5327_);
lean_del_object(v___x_5322_);
lean_del_object(v___x_5318_);
lean_dec_ref_known(v_fst_5200_, 1);
lean_del_object(v___x_5231_);
lean_dec_ref(v___x_5227_);
lean_del_object(v___x_5202_);
lean_dec(v_fst_5196_);
lean_dec(v_fst_5192_);
v_tag_5349_ = 1;
struct lean_results_1 _res = {v___y_5331_, v_tag_5349_};
return _res;
}
}
else
{
uint8_t v_tag_5350_; 
lean_del_object(v___x_5327_);
lean_dec(v_snd_5325_);
lean_dec(v_fst_5324_);
lean_del_object(v___x_5322_);
lean_dec(v_fst_5320_);
lean_del_object(v___x_5318_);
lean_dec_ref_known(v_fst_5200_, 1);
lean_del_object(v___x_5231_);
lean_dec_ref(v___x_5227_);
lean_del_object(v___x_5202_);
lean_dec(v_fst_5196_);
lean_dec(v_fst_5192_);
lean_dec(v___x_5167_);
lean_dec_ref(v_snd_5166_);
v_tag_5350_ = 1;
struct lean_results_1 _res = {v___y_5329_, v_tag_5350_};
return _res;
}
}
}
}
}
else
{
if (v_stopAtFirstFailure_5168_ == 0)
{
lean_object* v_gs_5356_; lean_object* v___x_5357_; lean_object* v___x_5358_; lean_object* v___x_5360_; 
lean_del_object(v___x_5231_);
v_gs_5356_ = lean_ctor_get(v_a_5229_, 0);
lean_inc(v_gs_5356_);
lean_dec_ref_known(v_a_5229_, 1);
v___x_5357_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__0(v___x_5169_, v_gs_5356_);
v___x_5358_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_fst_5196_, v___x_5357_);
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5227_);
v___x_5360_ = v___x_5202_;
goto v_reusejp_5359_;
}
else
{
lean_object* v_reuseFailAlloc_5372_; 
v_reuseFailAlloc_5372_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5372_, 0, v_fst_5200_);
lean_ctor_set(v_reuseFailAlloc_5372_, 1, v___x_5227_);
v___x_5360_ = v_reuseFailAlloc_5372_;
goto v_reusejp_5359_;
}
v_reusejp_5359_:
{
lean_object* v___x_5362_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5360_);
lean_ctor_set(v___x_5198_, 0, v___x_5358_);
v___x_5362_ = v___x_5198_;
goto v_reusejp_5361_;
}
else
{
lean_object* v_reuseFailAlloc_5371_; 
v_reuseFailAlloc_5371_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5371_, 0, v___x_5358_);
lean_ctor_set(v_reuseFailAlloc_5371_, 1, v___x_5360_);
v___x_5362_ = v_reuseFailAlloc_5371_;
goto v_reusejp_5361_;
}
v_reusejp_5361_:
{
lean_object* v___x_5364_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5362_);
v___x_5364_ = v___x_5194_;
goto v_reusejp_5363_;
}
else
{
lean_object* v_reuseFailAlloc_5370_; 
v_reuseFailAlloc_5370_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5370_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5370_, 1, v___x_5362_);
v___x_5364_ = v_reuseFailAlloc_5370_;
goto v_reusejp_5363_;
}
v_reusejp_5363_:
{
lean_object* v___x_5366_; 
if (v_isShared_5186_ == 0)
{
lean_ctor_set(v___x_5185_, 1, v___x_5364_);
lean_ctor_set(v___x_5185_, 0, v___x_5207_);
v___x_5366_ = v___x_5185_;
goto v_reusejp_5365_;
}
else
{
lean_object* v_reuseFailAlloc_5369_; 
v_reuseFailAlloc_5369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5369_, 0, v___x_5207_);
lean_ctor_set(v_reuseFailAlloc_5369_, 1, v___x_5364_);
v___x_5366_ = v_reuseFailAlloc_5369_;
goto v_reusejp_5365_;
}
v_reusejp_5365_:
{
v_as_x27_5170_ = v_tail_5191_;
v_b_5171_ = v___x_5366_;
goto _start;
}
}
}
}
}
else
{
lean_object* v_gs_5373_; lean_object* v___x_5375_; uint8_t v_isShared_5376_; uint8_t v_isSharedCheck_5397_; 
lean_dec(v___x_5167_);
lean_dec_ref(v_snd_5166_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
v_gs_5373_ = lean_ctor_get(v_a_5229_, 0);
v_isSharedCheck_5397_ = !lean_is_exclusive(v_a_5229_);
if (v_isSharedCheck_5397_ == 0)
{
v___x_5375_ = v_a_5229_;
v_isShared_5376_ = v_isSharedCheck_5397_;
goto v_resetjp_5374_;
}
else
{
lean_inc(v_gs_5373_);
lean_dec(v_a_5229_);
v___x_5375_ = lean_box(0);
v_isShared_5376_ = v_isSharedCheck_5397_;
goto v_resetjp_5374_;
}
v_resetjp_5374_:
{
lean_object* v___x_5377_; lean_object* v___x_5379_; 
v___x_5377_ = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__0(v___x_5169_, v_gs_5373_);
if (v_isShared_5376_ == 0)
{
lean_ctor_set(v___x_5375_, 0, v___x_5377_);
v___x_5379_ = v___x_5375_;
goto v_reusejp_5378_;
}
else
{
lean_object* v_reuseFailAlloc_5396_; 
v_reuseFailAlloc_5396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5396_, 0, v___x_5377_);
v___x_5379_ = v_reuseFailAlloc_5396_;
goto v_reusejp_5378_;
}
v_reusejp_5378_:
{
lean_object* v___x_5381_; 
if (v_isShared_5232_ == 0)
{
lean_ctor_set_tag(v___x_5231_, 1);
lean_ctor_set(v___x_5231_, 0, v___x_5379_);
v___x_5381_ = v___x_5231_;
goto v_reusejp_5380_;
}
else
{
lean_object* v_reuseFailAlloc_5395_; 
v_reuseFailAlloc_5395_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5395_, 0, v___x_5379_);
v___x_5381_ = v_reuseFailAlloc_5395_;
goto v_reusejp_5380_;
}
v_reusejp_5380_:
{
lean_object* v___x_5383_; 
if (v_isShared_5203_ == 0)
{
lean_ctor_set(v___x_5202_, 1, v___x_5227_);
v___x_5383_ = v___x_5202_;
goto v_reusejp_5382_;
}
else
{
lean_object* v_reuseFailAlloc_5394_; 
v_reuseFailAlloc_5394_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5394_, 0, v_fst_5200_);
lean_ctor_set(v_reuseFailAlloc_5394_, 1, v___x_5227_);
v___x_5383_ = v_reuseFailAlloc_5394_;
goto v_reusejp_5382_;
}
v_reusejp_5382_:
{
lean_object* v___x_5385_; 
if (v_isShared_5199_ == 0)
{
lean_ctor_set(v___x_5198_, 1, v___x_5383_);
v___x_5385_ = v___x_5198_;
goto v_reusejp_5384_;
}
else
{
lean_object* v_reuseFailAlloc_5393_; 
v_reuseFailAlloc_5393_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5393_, 0, v_fst_5196_);
lean_ctor_set(v_reuseFailAlloc_5393_, 1, v___x_5383_);
v___x_5385_ = v_reuseFailAlloc_5393_;
goto v_reusejp_5384_;
}
v_reusejp_5384_:
{
lean_object* v___x_5387_; 
if (v_isShared_5195_ == 0)
{
lean_ctor_set(v___x_5194_, 1, v___x_5385_);
v___x_5387_ = v___x_5194_;
goto v_reusejp_5386_;
}
else
{
lean_object* v_reuseFailAlloc_5392_; 
v_reuseFailAlloc_5392_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5392_, 0, v_fst_5192_);
lean_ctor_set(v_reuseFailAlloc_5392_, 1, v___x_5385_);
v___x_5387_ = v_reuseFailAlloc_5392_;
goto v_reusejp_5386_;
}
v_reusejp_5386_:
{
lean_object* v___x_5389_; 
if (v_isShared_5186_ == 0)
{
lean_ctor_set(v___x_5185_, 1, v___x_5387_);
lean_ctor_set(v___x_5185_, 0, v___x_5381_);
v___x_5389_ = v___x_5185_;
goto v_reusejp_5388_;
}
else
{
lean_object* v_reuseFailAlloc_5391_; 
v_reuseFailAlloc_5391_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5391_, 0, v___x_5381_);
lean_ctor_set(v_reuseFailAlloc_5391_, 1, v___x_5387_);
v___x_5389_ = v_reuseFailAlloc_5391_;
goto v_reusejp_5388_;
}
v_reusejp_5388_:
{
uint8_t v_tag_5390_; 
v_tag_5390_ = 0;
struct lean_results_1 _res = {v___x_5389_, v_tag_5390_};
return _res;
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
}
}
else
{
lean_object* v_a_5399_; uint8_t v_tag_5400_; 
lean_dec_ref(v___x_5227_);
lean_dec(v_start_5204_);
lean_del_object(v___x_5202_);
lean_dec(v_fst_5200_);
lean_del_object(v___x_5198_);
lean_dec(v_fst_5196_);
lean_del_object(v___x_5194_);
lean_dec(v_fst_5192_);
lean_del_object(v___x_5185_);
lean_dec(v___x_5167_);
lean_dec_ref(v_snd_5166_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
v_a_5399_ = lean_ctor_get(v___x_5228_, 0);
lean_inc(v_a_5399_);
lean_dec_ref_known(v___x_5228_, 1);
v_tag_5400_ = 1;
struct lean_results_1 _res = {v_a_5399_, v_tag_5400_};
return _res;
}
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
uint8_t v_tag_5182_; 
lean_dec(v___x_5167_);
lean_dec_ref(v_snd_5166_);
lean_dec_ref(v_goal_5164_);
lean_dec(v_a_5163_);
lean_dec_ref(v_kp_5162_);
v_tag_5182_ = 0;
struct lean_results_1 _res = {v_b_5171_, v_tag_5182_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___boxed(lean_object** _args){
lean_object* v_kp_5414_ = _args[0];
lean_object* v_a_5415_ = _args[1];
lean_object* v_goal_5416_ = _args[2];
lean_object* v___x_5417_ = _args[3];
lean_object* v_snd_5418_ = _args[4];
lean_object* v___x_5419_ = _args[5];
lean_object* v_stopAtFirstFailure_5420_ = _args[6];
lean_object* v___x_5421_ = _args[7];
lean_object* v_as_x27_5422_ = _args[8];
lean_object* v_b_5423_ = _args[9];
lean_object* v___y_5424_ = _args[10];
lean_object* v___y_5425_ = _args[11];
lean_object* v___y_5426_ = _args[12];
lean_object* v___y_5427_ = _args[13];
lean_object* v___y_5428_ = _args[14];
lean_object* v___y_5429_ = _args[15];
lean_object* v___y_5430_ = _args[16];
lean_object* v___y_5431_ = _args[17];
lean_object* v___y_5432_ = _args[18];
lean_object* v___y_5433_ = _args[19];
_start:
{
uint8_t v_stopAtFirstFailure_boxed_5434_; lean_object* v_res_5435_; 
v_stopAtFirstFailure_boxed_5434_ = lean_unbox(v_stopAtFirstFailure_5420_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg(v_kp_5414_, v_a_5415_, v_goal_5416_, v___x_5417_, v_snd_5418_, v___x_5419_, v_stopAtFirstFailure_boxed_5434_, v___x_5421_, v_as_x27_5422_, v_b_5423_, v___y_5424_, v___y_5425_, v___y_5426_, v___y_5427_, v___y_5428_, v___y_5429_, v___y_5430_, v___y_5431_, v___y_5432_);
v_res_5435_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5435_, 0, _res.v0);
}
lean_dec(v___y_5432_);
lean_dec_ref(v___y_5431_);
lean_dec(v___y_5430_);
lean_dec_ref(v___y_5429_);
lean_dec(v___y_5428_);
lean_dec_ref(v___y_5427_);
lean_dec(v___y_5426_);
lean_dec_ref(v___y_5425_);
lean_dec(v___y_5424_);
lean_dec(v_as_x27_5422_);
lean_dec_ref(v___x_5421_);
lean_dec(v___x_5417_);
return v_res_5435_;
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00Lean_Meta_Grind_Action_splitCore_spec__2(lean_object* v___x_5436_, lean_object* v_c_5437_, lean_object* v___x_5438_, lean_object* v___x_5439_, lean_object* v___x_5440_, uint64_t v_a_5441_, lean_object* v_a_5442_, lean_object* v_a_5443_){
_start:
{
if (!lean_is_scalar(v_a_5442_))
{
lean_object* v_split_5445_; lean_object* v_head_5446_; lean_object* v_tail_5447_; lean_object* v___x_5449_; uint8_t v_isShared_5450_; uint8_t v_isSharedCheck_5500_; 
v_split_5445_ = lean_ctor_get(v___x_5436_, 16);
lean_inc_ref(v_split_5445_);
v_head_5446_ = lean_ctor_get(v_a_5442_, 0);
v_tail_5447_ = lean_ctor_get(v_a_5442_, 1);
v_isSharedCheck_5500_ = !lean_is_exclusive(v_a_5442_);
if (v_isSharedCheck_5500_ == 0)
{
v___x_5449_ = v_a_5442_;
v_isShared_5450_ = v_isSharedCheck_5500_;
goto v_resetjp_5448_;
}
else
{
lean_inc(v_tail_5447_);
lean_inc(v_head_5446_);
lean_dec(v_a_5442_);
v___x_5449_ = lean_box(0);
v_isShared_5450_ = v_isSharedCheck_5500_;
goto v_resetjp_5448_;
}
v_resetjp_5448_:
{
lean_object* v_nextDeclIdx_5451_; lean_object* v_enodeMap_5452_; lean_object* v_exprs_5453_; lean_object* v_parents_5454_; lean_object* v_congrTable_5455_; lean_object* v_appMap_5456_; lean_object* v_indicesFound_5457_; lean_object* v_toProcess_5458_; lean_object* v_internalizing_5459_; uint8_t v_inconsistent_5460_; lean_object* v_nextIdx_5461_; lean_object* v_newRawFacts_5462_; lean_object* v_facts_5463_; lean_object* v_extThms_5464_; lean_object* v_numExtInstances_5465_; lean_object* v_ematch_5466_; lean_object* v_inj_5467_; lean_object* v_clean_5468_; lean_object* v_sstates_5469_; uint64_t v_introBase_5470_; lean_object* v_numIntros_5471_; lean_object* v_relevance_5472_; lean_object* v_candidates_5473_; lean_object* v_added_5474_; lean_object* v_resolved_5475_; lean_object* v_trace_5476_; lean_object* v_lookaheads_5477_; lean_object* v_argPosMap_5478_; lean_object* v_argsAt_5479_; lean_object* v___x_5481_; uint8_t v_isShared_5482_; uint8_t v_isSharedCheck_5499_; 
v_nextDeclIdx_5451_ = lean_ctor_get(v___x_5436_, 0);
v_enodeMap_5452_ = lean_ctor_get(v___x_5436_, 1);
v_exprs_5453_ = lean_ctor_get(v___x_5436_, 2);
v_parents_5454_ = lean_ctor_get(v___x_5436_, 3);
v_congrTable_5455_ = lean_ctor_get(v___x_5436_, 4);
v_appMap_5456_ = lean_ctor_get(v___x_5436_, 5);
v_indicesFound_5457_ = lean_ctor_get(v___x_5436_, 6);
v_toProcess_5458_ = lean_ctor_get(v___x_5436_, 7);
v_internalizing_5459_ = lean_ctor_get(v___x_5436_, 8);
v_inconsistent_5460_ = lean_ctor_get_uint8(v___x_5436_, sizeof(void*)*22 + 8);
v_nextIdx_5461_ = lean_ctor_get(v___x_5436_, 9);
v_newRawFacts_5462_ = lean_ctor_get(v___x_5436_, 10);
v_facts_5463_ = lean_ctor_get(v___x_5436_, 11);
v_extThms_5464_ = lean_ctor_get(v___x_5436_, 12);
v_numExtInstances_5465_ = lean_ctor_get(v___x_5436_, 13);
v_ematch_5466_ = lean_ctor_get(v___x_5436_, 14);
v_inj_5467_ = lean_ctor_get(v___x_5436_, 15);
v_clean_5468_ = lean_ctor_get(v___x_5436_, 17);
v_sstates_5469_ = lean_ctor_get(v___x_5436_, 18);
v_introBase_5470_ = lean_ctor_get_uint64(v___x_5436_, sizeof(void*)*22);
v_numIntros_5471_ = lean_ctor_get(v___x_5436_, 20);
v_relevance_5472_ = lean_ctor_get(v___x_5436_, 21);
v_candidates_5473_ = lean_ctor_get(v_split_5445_, 0);
v_added_5474_ = lean_ctor_get(v_split_5445_, 1);
v_resolved_5475_ = lean_ctor_get(v_split_5445_, 2);
v_trace_5476_ = lean_ctor_get(v_split_5445_, 3);
v_lookaheads_5477_ = lean_ctor_get(v_split_5445_, 4);
v_argPosMap_5478_ = lean_ctor_get(v_split_5445_, 5);
v_argsAt_5479_ = lean_ctor_get(v_split_5445_, 6);
v_isSharedCheck_5499_ = !lean_is_exclusive(v_split_5445_);
if (v_isSharedCheck_5499_ == 0)
{
v___x_5481_ = v_split_5445_;
v_isShared_5482_ = v_isSharedCheck_5499_;
goto v_resetjp_5480_;
}
else
{
lean_inc(v_argsAt_5479_);
lean_inc(v_argPosMap_5478_);
lean_inc(v_lookaheads_5477_);
lean_inc(v_trace_5476_);
lean_inc(v_resolved_5475_);
lean_inc(v_added_5474_);
lean_inc(v_candidates_5473_);
lean_dec(v_split_5445_);
v___x_5481_ = lean_box(0);
v_isShared_5482_ = v_isSharedCheck_5499_;
goto v_resetjp_5480_;
}
v_resetjp_5480_:
{
lean_object* v___x_5483_; lean_object* v___x_5484_; lean_object* v___x_5485_; lean_object* v___x_5487_; 
v___x_5483_ = lean_array_get_size(v_a_5443_);
v___x_5484_ = l_Lean_Meta_Grind_SplitInfo_source(v_c_5437_);
lean_inc(v___x_5439_);
lean_inc_ref(v___x_5438_);
v___x_5485_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_5485_, 0, v___x_5438_);
lean_ctor_set(v___x_5485_, 1, v___x_5483_);
lean_ctor_set(v___x_5485_, 2, v___x_5439_);
lean_ctor_set(v___x_5485_, 3, v___x_5484_);
if (v_isShared_5450_ == 0)
{
lean_ctor_set(v___x_5449_, 1, v_trace_5476_);
lean_ctor_set(v___x_5449_, 0, v___x_5485_);
v___x_5487_ = v___x_5449_;
goto v_reusejp_5486_;
}
else
{
lean_object* v_reuseFailAlloc_5498_; 
v_reuseFailAlloc_5498_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5498_, 0, v___x_5485_);
lean_ctor_set(v_reuseFailAlloc_5498_, 1, v_trace_5476_);
v___x_5487_ = v_reuseFailAlloc_5498_;
goto v_reusejp_5486_;
}
v_reusejp_5486_:
{
lean_object* v___x_5489_; 
if (v_isShared_5482_ == 0)
{
lean_ctor_set(v___x_5481_, 3, v___x_5487_);
v___x_5489_ = v___x_5481_;
goto v_reusejp_5488_;
}
else
{
lean_object* v_reuseFailAlloc_5497_; 
v_reuseFailAlloc_5497_ = lean_alloc_ctor(0, 7, 0);
lean_ctor_set(v_reuseFailAlloc_5497_, 0, v_candidates_5473_);
lean_ctor_set(v_reuseFailAlloc_5497_, 1, v_added_5474_);
lean_ctor_set(v_reuseFailAlloc_5497_, 2, v_resolved_5475_);
lean_ctor_set(v_reuseFailAlloc_5497_, 3, v___x_5487_);
lean_ctor_set(v_reuseFailAlloc_5497_, 4, v_lookaheads_5477_);
lean_ctor_set(v_reuseFailAlloc_5497_, 5, v_argPosMap_5478_);
lean_ctor_set(v_reuseFailAlloc_5497_, 6, v_argsAt_5479_);
v___x_5489_ = v_reuseFailAlloc_5497_;
goto v_reusejp_5488_;
}
v_reusejp_5488_:
{
lean_object* v___x_5490_; lean_object* v___x_5491_; uint64_t v___x_5492_; uint64_t v___x_5493_; lean_object* v___x_5494_; lean_object* v___x_5495_; 
lean_inc_ref(v_relevance_5472_);
lean_inc(v_numIntros_5471_);
lean_inc_ref(v___x_5440_);
lean_inc_ref(v_sstates_5469_);
lean_inc_ref(v_clean_5468_);
lean_inc_ref(v_inj_5467_);
lean_inc_ref(v_ematch_5466_);
lean_inc(v_numExtInstances_5465_);
lean_inc_ref(v_extThms_5464_);
lean_inc_ref(v_facts_5463_);
lean_inc_ref(v_newRawFacts_5462_);
lean_inc(v_nextIdx_5461_);
lean_inc_ref(v_internalizing_5459_);
lean_inc_ref(v_toProcess_5458_);
lean_inc_ref(v_indicesFound_5457_);
lean_inc_ref(v_appMap_5456_);
lean_inc_ref(v_congrTable_5455_);
lean_inc_ref(v_parents_5454_);
lean_inc_ref(v_exprs_5453_);
lean_inc_ref(v_enodeMap_5452_);
lean_inc(v_nextDeclIdx_5451_);
v___x_5490_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v___x_5490_, 0, v_nextDeclIdx_5451_);
lean_ctor_set(v___x_5490_, 1, v_enodeMap_5452_);
lean_ctor_set(v___x_5490_, 2, v_exprs_5453_);
lean_ctor_set(v___x_5490_, 3, v_parents_5454_);
lean_ctor_set(v___x_5490_, 4, v_congrTable_5455_);
lean_ctor_set(v___x_5490_, 5, v_appMap_5456_);
lean_ctor_set(v___x_5490_, 6, v_indicesFound_5457_);
lean_ctor_set(v___x_5490_, 7, v_toProcess_5458_);
lean_ctor_set(v___x_5490_, 8, v_internalizing_5459_);
lean_ctor_set(v___x_5490_, 9, v_nextIdx_5461_);
lean_ctor_set(v___x_5490_, 10, v_newRawFacts_5462_);
lean_ctor_set(v___x_5490_, 11, v_facts_5463_);
lean_ctor_set(v___x_5490_, 12, v_extThms_5464_);
lean_ctor_set(v___x_5490_, 13, v_numExtInstances_5465_);
lean_ctor_set(v___x_5490_, 14, v_ematch_5466_);
lean_ctor_set(v___x_5490_, 15, v_inj_5467_);
lean_ctor_set(v___x_5490_, 16, v___x_5489_);
lean_ctor_set(v___x_5490_, 17, v_clean_5468_);
lean_ctor_set(v___x_5490_, 18, v_sstates_5469_);
lean_ctor_set(v___x_5490_, 19, v___x_5440_);
lean_ctor_set(v___x_5490_, 20, v_numIntros_5471_);
lean_ctor_set(v___x_5490_, 21, v_relevance_5472_);
lean_ctor_set_uint8(v___x_5490_, sizeof(void*)*22 + 8, v_inconsistent_5460_);
lean_ctor_set_uint64(v___x_5490_, sizeof(void*)*22, v_introBase_5470_);
v___x_5491_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5491_, 0, v___x_5490_);
lean_ctor_set(v___x_5491_, 1, v_head_5446_);
v___x_5492_ = lean_uint64_of_nat(v___x_5483_);
v___x_5493_ = lean_uint64_mix_hash(v_a_5441_, v___x_5492_);
v___x_5494_ = l_Lean_Meta_Grind_Goal_setIntroBase(v___x_5491_, v___x_5493_);
v___x_5495_ = lean_array_push(v_a_5443_, v___x_5494_);
v_a_5442_ = v_tail_5447_;
v_a_5443_ = v___x_5495_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_5444_; 
lean_dec_ref(v___x_5440_);
lean_dec(v___x_5439_);
lean_dec_ref(v___x_5438_);
lean_dec_ref(v___x_5436_);
v___x_5444_ = lean_array_to_list(v_a_5443_);
return v___x_5444_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00Lean_Meta_Grind_Action_splitCore_spec__2___boxed(lean_object* v___x_5501_, lean_object* v_c_5502_, lean_object* v___x_5503_, lean_object* v___x_5504_, lean_object* v___x_5505_, lean_object* v_a_5506_, lean_object* v_a_5507_, lean_object* v_a_5508_){
_start:
{
uint64_t v_a_112139__boxed_5509_; lean_object* v_res_5510_; 
v_a_112139__boxed_5509_ = lean_unbox_uint64(v_a_5506_);
lean_dec_ref(v_a_5506_);
v_res_5510_ = l_List_mapIdx_go___at___00Lean_Meta_Grind_Action_splitCore_spec__2(v___x_5501_, v_c_5502_, v___x_5503_, v___x_5504_, v___x_5505_, v_a_112139__boxed_5509_, v_a_5507_, v_a_5508_);
lean_dec_ref(v_c_5502_);
return v_res_5510_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6_spec__7___redArg(lean_object* v_x_5511_, lean_object* v_x_5512_, lean_object* v_x_5513_, lean_object* v_x_5514_){
_start:
{
lean_object* v_ks_5515_; lean_object* v_vs_5516_; lean_object* v___x_5518_; uint8_t v_isShared_5519_; uint8_t v_isSharedCheck_5540_; 
v_ks_5515_ = lean_ctor_get(v_x_5511_, 0);
v_vs_5516_ = lean_ctor_get(v_x_5511_, 1);
v_isSharedCheck_5540_ = !lean_is_exclusive(v_x_5511_);
if (v_isSharedCheck_5540_ == 0)
{
v___x_5518_ = v_x_5511_;
v_isShared_5519_ = v_isSharedCheck_5540_;
goto v_resetjp_5517_;
}
else
{
lean_inc(v_vs_5516_);
lean_inc(v_ks_5515_);
lean_dec(v_x_5511_);
v___x_5518_ = lean_box(0);
v_isShared_5519_ = v_isSharedCheck_5540_;
goto v_resetjp_5517_;
}
v_resetjp_5517_:
{
lean_object* v___x_5520_; uint8_t v___x_5521_; 
v___x_5520_ = lean_array_get_size(v_ks_5515_);
v___x_5521_ = lean_nat_dec_lt(v_x_5512_, v___x_5520_);
if (v___x_5521_ == 0)
{
lean_object* v___x_5522_; lean_object* v___x_5523_; lean_object* v___x_5525_; 
lean_dec(v_x_5512_);
v___x_5522_ = lean_array_push(v_ks_5515_, v_x_5513_);
v___x_5523_ = lean_array_push(v_vs_5516_, v_x_5514_);
if (v_isShared_5519_ == 0)
{
lean_ctor_set(v___x_5518_, 1, v___x_5523_);
lean_ctor_set(v___x_5518_, 0, v___x_5522_);
v___x_5525_ = v___x_5518_;
goto v_reusejp_5524_;
}
else
{
lean_object* v_reuseFailAlloc_5526_; 
v_reuseFailAlloc_5526_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5526_, 0, v___x_5522_);
lean_ctor_set(v_reuseFailAlloc_5526_, 1, v___x_5523_);
v___x_5525_ = v_reuseFailAlloc_5526_;
goto v_reusejp_5524_;
}
v_reusejp_5524_:
{
return v___x_5525_;
}
}
else
{
lean_object* v_k_x27_5527_; uint8_t v___x_5528_; 
v_k_x27_5527_ = lean_array_fget_borrowed(v_ks_5515_, v_x_5512_);
v___x_5528_ = l_Lean_instBEqMVarId_beq(v_x_5513_, v_k_x27_5527_);
if (v___x_5528_ == 0)
{
lean_object* v___x_5530_; 
if (v_isShared_5519_ == 0)
{
v___x_5530_ = v___x_5518_;
goto v_reusejp_5529_;
}
else
{
lean_object* v_reuseFailAlloc_5534_; 
v_reuseFailAlloc_5534_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5534_, 0, v_ks_5515_);
lean_ctor_set(v_reuseFailAlloc_5534_, 1, v_vs_5516_);
v___x_5530_ = v_reuseFailAlloc_5534_;
goto v_reusejp_5529_;
}
v_reusejp_5529_:
{
lean_object* v___x_5531_; lean_object* v___x_5532_; 
v___x_5531_ = lean_unsigned_to_nat(1u);
v___x_5532_ = lean_nat_add(v_x_5512_, v___x_5531_);
lean_dec(v_x_5512_);
v_x_5511_ = v___x_5530_;
v_x_5512_ = v___x_5532_;
goto _start;
}
}
else
{
lean_object* v___x_5535_; lean_object* v___x_5536_; lean_object* v___x_5538_; 
v___x_5535_ = lean_array_fset(v_ks_5515_, v_x_5512_, v_x_5513_);
v___x_5536_ = lean_array_fset(v_vs_5516_, v_x_5512_, v_x_5514_);
lean_dec(v_x_5512_);
if (v_isShared_5519_ == 0)
{
lean_ctor_set(v___x_5518_, 1, v___x_5536_);
lean_ctor_set(v___x_5518_, 0, v___x_5535_);
v___x_5538_ = v___x_5518_;
goto v_reusejp_5537_;
}
else
{
lean_object* v_reuseFailAlloc_5539_; 
v_reuseFailAlloc_5539_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5539_, 0, v___x_5535_);
lean_ctor_set(v_reuseFailAlloc_5539_, 1, v___x_5536_);
v___x_5538_ = v_reuseFailAlloc_5539_;
goto v_reusejp_5537_;
}
v_reusejp_5537_:
{
return v___x_5538_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6___redArg(lean_object* v_n_5541_, lean_object* v_k_5542_, lean_object* v_v_5543_){
_start:
{
lean_object* v___x_5544_; lean_object* v___x_5545_; 
v___x_5544_ = lean_unsigned_to_nat(0u);
v___x_5545_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6_spec__7___redArg(v_n_5541_, v___x_5544_, v_k_5542_, v_v_5543_);
return v___x_5545_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg___closed__0(void){
_start:
{
lean_object* v___x_5546_; 
v___x_5546_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_5546_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg(lean_object* v_x_5547_, size_t v_x_5548_, size_t v_x_5549_, lean_object* v_x_5550_, lean_object* v_x_5551_){
_start:
{
if (lean_ptr_tag(v_x_5547_) == 0)
{
lean_object* v_es_5552_; size_t v___x_5553_; size_t v___x_5554_; lean_object* v_j_5555_; lean_object* v___x_5556_; uint8_t v___x_5557_; 
v_es_5552_ = lean_ctor_get(v_x_5547_, 0);
v___x_5553_ = ((size_t)31ULL);
v___x_5554_ = lean_usize_land(v_x_5548_, v___x_5553_);
v_j_5555_ = lean_usize_to_nat(v___x_5554_);
v___x_5556_ = lean_array_get_size(v_es_5552_);
v___x_5557_ = lean_nat_dec_lt(v_j_5555_, v___x_5556_);
if (v___x_5557_ == 0)
{
lean_dec(v_j_5555_);
lean_dec(v_x_5551_);
lean_dec(v_x_5550_);
return v_x_5547_;
}
else
{
lean_object* v___x_5559_; uint8_t v_isShared_5560_; uint8_t v_isSharedCheck_5597_; 
lean_inc_ref(v_es_5552_);
v_isSharedCheck_5597_ = !lean_is_exclusive(v_x_5547_);
if (v_isSharedCheck_5597_ == 0)
{
lean_object* v_unused_5598_; 
v_unused_5598_ = lean_ctor_get(v_x_5547_, 0);
lean_dec(v_unused_5598_);
v___x_5559_ = v_x_5547_;
v_isShared_5560_ = v_isSharedCheck_5597_;
goto v_resetjp_5558_;
}
else
{
lean_dec(v_x_5547_);
v___x_5559_ = lean_box(0);
v_isShared_5560_ = v_isSharedCheck_5597_;
goto v_resetjp_5558_;
}
v_resetjp_5558_:
{
lean_object* v_xs_5561_; lean_object* v_v_5562_; lean_object* v___x_5563_; lean_object* v_xs_x27_5564_; lean_object* v___y_5566_; 
v_xs_5561_ = lean_ensure_exclusive_array(v_es_5552_);
v_v_5562_ = lean_array_fget_borrowed(v_xs_5561_, v_j_5555_);
v___x_5563_ = lean_box(0);
v_xs_x27_5564_ = lean_array_fset_exclusive_no_dec(v_xs_5561_, v_j_5555_, v___x_5563_);
switch(lean_obj_tag(v_v_5562_))
{
case 0:
{
lean_object* v_key_5571_; lean_object* v_val_5572_; lean_object* v___x_5574_; uint8_t v_isShared_5575_; uint8_t v_isSharedCheck_5582_; 
v_key_5571_ = lean_ctor_get(v_v_5562_, 0);
v_val_5572_ = lean_ctor_get(v_v_5562_, 1);
v_isSharedCheck_5582_ = !lean_is_exclusive(v_v_5562_);
if (v_isSharedCheck_5582_ == 0)
{
v___x_5574_ = v_v_5562_;
v_isShared_5575_ = v_isSharedCheck_5582_;
goto v_resetjp_5573_;
}
else
{
lean_inc(v_val_5572_);
lean_inc(v_key_5571_);
lean_dec(v_v_5562_);
v___x_5574_ = lean_box(0);
v_isShared_5575_ = v_isSharedCheck_5582_;
goto v_resetjp_5573_;
}
v_resetjp_5573_:
{
uint8_t v___x_5576_; 
v___x_5576_ = l_Lean_instBEqMVarId_beq(v_x_5550_, v_key_5571_);
if (v___x_5576_ == 0)
{
lean_object* v___x_5577_; lean_object* v___x_5578_; 
lean_del_object(v___x_5574_);
v___x_5577_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_5571_, v_val_5572_, v_x_5550_, v_x_5551_);
v___x_5578_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5578_, 0, v___x_5577_);
v___y_5566_ = v___x_5578_;
goto v___jp_5565_;
}
else
{
lean_object* v___x_5580_; 
lean_dec(v_val_5572_);
lean_dec(v_key_5571_);
if (v_isShared_5575_ == 0)
{
lean_ctor_set(v___x_5574_, 1, v_x_5551_);
lean_ctor_set(v___x_5574_, 0, v_x_5550_);
v___x_5580_ = v___x_5574_;
goto v_reusejp_5579_;
}
else
{
lean_object* v_reuseFailAlloc_5581_; 
v_reuseFailAlloc_5581_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5581_, 0, v_x_5550_);
lean_ctor_set(v_reuseFailAlloc_5581_, 1, v_x_5551_);
v___x_5580_ = v_reuseFailAlloc_5581_;
goto v_reusejp_5579_;
}
v_reusejp_5579_:
{
v___y_5566_ = v___x_5580_;
goto v___jp_5565_;
}
}
}
}
case 1:
{
lean_object* v_node_5583_; lean_object* v___x_5585_; uint8_t v_isShared_5586_; uint8_t v_isSharedCheck_5595_; 
v_node_5583_ = lean_ctor_get(v_v_5562_, 0);
v_isSharedCheck_5595_ = !lean_is_exclusive(v_v_5562_);
if (v_isSharedCheck_5595_ == 0)
{
v___x_5585_ = v_v_5562_;
v_isShared_5586_ = v_isSharedCheck_5595_;
goto v_resetjp_5584_;
}
else
{
lean_inc(v_node_5583_);
lean_dec(v_v_5562_);
v___x_5585_ = lean_box(0);
v_isShared_5586_ = v_isSharedCheck_5595_;
goto v_resetjp_5584_;
}
v_resetjp_5584_:
{
size_t v___x_5587_; size_t v___x_5588_; size_t v___x_5589_; size_t v___x_5590_; lean_object* v___x_5591_; lean_object* v___x_5593_; 
v___x_5587_ = ((size_t)5ULL);
v___x_5588_ = lean_usize_shift_right(v_x_5548_, v___x_5587_);
v___x_5589_ = ((size_t)1ULL);
v___x_5590_ = lean_usize_add(v_x_5549_, v___x_5589_);
v___x_5591_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg(v_node_5583_, v___x_5588_, v___x_5590_, v_x_5550_, v_x_5551_);
if (v_isShared_5586_ == 0)
{
lean_ctor_set(v___x_5585_, 0, v___x_5591_);
v___x_5593_ = v___x_5585_;
goto v_reusejp_5592_;
}
else
{
lean_object* v_reuseFailAlloc_5594_; 
v_reuseFailAlloc_5594_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5594_, 0, v___x_5591_);
v___x_5593_ = v_reuseFailAlloc_5594_;
goto v_reusejp_5592_;
}
v_reusejp_5592_:
{
v___y_5566_ = v___x_5593_;
goto v___jp_5565_;
}
}
}
case 2:
{
lean_object* v___x_5596_; 
v___x_5596_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5596_, 0, v_x_5550_);
lean_ctor_set(v___x_5596_, 1, v_x_5551_);
v___y_5566_ = v___x_5596_;
goto v___jp_5565_;
}
default: LEAN_UNREACHABLE();
}
v___jp_5565_:
{
lean_object* v___x_5567_; lean_object* v___x_5569_; 
v___x_5567_ = lean_array_fset(v_xs_x27_5564_, v_j_5555_, v___y_5566_);
lean_dec(v_j_5555_);
if (v_isShared_5560_ == 0)
{
lean_ctor_set(v___x_5559_, 0, v___x_5567_);
v___x_5569_ = v___x_5559_;
goto v_reusejp_5568_;
}
else
{
lean_object* v_reuseFailAlloc_5570_; 
v_reuseFailAlloc_5570_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5570_, 0, v___x_5567_);
v___x_5569_ = v_reuseFailAlloc_5570_;
goto v_reusejp_5568_;
}
v_reusejp_5568_:
{
return v___x_5569_;
}
}
}
}
}
else
{
lean_object* v_ks_5599_; lean_object* v_vs_5600_; lean_object* v___x_5602_; uint8_t v_isShared_5603_; uint8_t v_isSharedCheck_5618_; 
v_ks_5599_ = lean_ctor_get(v_x_5547_, 0);
v_vs_5600_ = lean_ctor_get(v_x_5547_, 1);
v_isSharedCheck_5618_ = !lean_is_exclusive(v_x_5547_);
if (v_isSharedCheck_5618_ == 0)
{
v___x_5602_ = v_x_5547_;
v_isShared_5603_ = v_isSharedCheck_5618_;
goto v_resetjp_5601_;
}
else
{
lean_inc(v_vs_5600_);
lean_inc(v_ks_5599_);
lean_dec(v_x_5547_);
v___x_5602_ = lean_box(0);
v_isShared_5603_ = v_isSharedCheck_5618_;
goto v_resetjp_5601_;
}
v_resetjp_5601_:
{
lean_object* v___x_5605_; 
if (v_isShared_5603_ == 0)
{
v___x_5605_ = v___x_5602_;
goto v_reusejp_5604_;
}
else
{
lean_object* v_reuseFailAlloc_5617_; 
v_reuseFailAlloc_5617_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5617_, 0, v_ks_5599_);
lean_ctor_set(v_reuseFailAlloc_5617_, 1, v_vs_5600_);
v___x_5605_ = v_reuseFailAlloc_5617_;
goto v_reusejp_5604_;
}
v_reusejp_5604_:
{
lean_object* v_newNode_5606_; size_t v___x_5607_; uint8_t v___x_5608_; 
v_newNode_5606_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6___redArg(v___x_5605_, v_x_5550_, v_x_5551_);
v___x_5607_ = ((size_t)7ULL);
v___x_5608_ = lean_usize_dec_le(v___x_5607_, v_x_5549_);
if (v___x_5608_ == 0)
{
lean_object* v___x_5609_; lean_object* v___x_5610_; uint8_t v___x_5611_; 
v___x_5609_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_5606_);
v___x_5610_ = lean_unsigned_to_nat(4u);
v___x_5611_ = lean_nat_dec_lt(v___x_5609_, v___x_5610_);
lean_dec(v___x_5609_);
if (v___x_5611_ == 0)
{
lean_object* v_ks_5612_; lean_object* v_vs_5613_; lean_object* v___x_5614_; lean_object* v___x_5615_; lean_object* v___x_5616_; 
v_ks_5612_ = lean_ctor_get(v_newNode_5606_, 0);
lean_inc_ref(v_ks_5612_);
v_vs_5613_ = lean_ctor_get(v_newNode_5606_, 1);
lean_inc_ref(v_vs_5613_);
lean_dec_ref(v_newNode_5606_);
v___x_5614_ = lean_unsigned_to_nat(0u);
v___x_5615_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg___closed__0);
v___x_5616_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___redArg(v_x_5549_, v_ks_5612_, v_vs_5613_, v___x_5614_, v___x_5615_);
lean_dec_ref(v_vs_5613_);
lean_dec_ref(v_ks_5612_);
return v___x_5616_;
}
else
{
return v_newNode_5606_;
}
}
else
{
return v_newNode_5606_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___redArg(size_t v_depth_5619_, lean_object* v_keys_5620_, lean_object* v_vals_5621_, lean_object* v_i_5622_, lean_object* v_entries_5623_){
_start:
{
lean_object* v___x_5624_; uint8_t v___x_5625_; 
v___x_5624_ = lean_array_get_size(v_keys_5620_);
v___x_5625_ = lean_nat_dec_lt(v_i_5622_, v___x_5624_);
if (v___x_5625_ == 0)
{
lean_dec(v_i_5622_);
return v_entries_5623_;
}
else
{
lean_object* v_k_5626_; lean_object* v_v_5627_; uint64_t v___x_5628_; size_t v_h_5629_; size_t v___x_5630_; lean_object* v___x_5631_; size_t v___x_5632_; size_t v___x_5633_; size_t v___x_5634_; size_t v_h_5635_; lean_object* v___x_5636_; lean_object* v___x_5637_; 
v_k_5626_ = lean_array_fget_borrowed(v_keys_5620_, v_i_5622_);
v_v_5627_ = lean_array_fget_borrowed(v_vals_5621_, v_i_5622_);
v___x_5628_ = l_Lean_instHashableMVarId_hash(v_k_5626_);
v_h_5629_ = lean_uint64_to_usize(v___x_5628_);
v___x_5630_ = ((size_t)5ULL);
v___x_5631_ = lean_unsigned_to_nat(1u);
v___x_5632_ = ((size_t)1ULL);
v___x_5633_ = lean_usize_sub(v_depth_5619_, v___x_5632_);
v___x_5634_ = lean_usize_mul(v___x_5630_, v___x_5633_);
v_h_5635_ = lean_usize_shift_right(v_h_5629_, v___x_5634_);
v___x_5636_ = lean_nat_add(v_i_5622_, v___x_5631_);
lean_dec(v_i_5622_);
lean_inc(v_v_5627_);
lean_inc(v_k_5626_);
v___x_5637_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg(v_entries_5623_, v_h_5635_, v_depth_5619_, v_k_5626_, v_v_5627_);
v_i_5622_ = v___x_5636_;
v_entries_5623_ = v___x_5637_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___redArg___boxed(lean_object* v_depth_5639_, lean_object* v_keys_5640_, lean_object* v_vals_5641_, lean_object* v_i_5642_, lean_object* v_entries_5643_){
_start:
{
size_t v_depth_boxed_5644_; lean_object* v_res_5645_; 
v_depth_boxed_5644_ = lean_unbox_usize(v_depth_5639_);
lean_dec(v_depth_5639_);
v_res_5645_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___redArg(v_depth_boxed_5644_, v_keys_5640_, v_vals_5641_, v_i_5642_, v_entries_5643_);
lean_dec_ref(v_vals_5641_);
lean_dec_ref(v_keys_5640_);
return v_res_5645_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg___boxed(lean_object* v_x_5646_, lean_object* v_x_5647_, lean_object* v_x_5648_, lean_object* v_x_5649_, lean_object* v_x_5650_){
_start:
{
size_t v_x_112287__boxed_5651_; size_t v_x_112288__boxed_5652_; lean_object* v_res_5653_; 
v_x_112287__boxed_5651_ = lean_unbox_usize(v_x_5647_);
lean_dec(v_x_5647_);
v_x_112288__boxed_5652_ = lean_unbox_usize(v_x_5648_);
lean_dec(v_x_5648_);
v_res_5653_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg(v_x_5646_, v_x_112287__boxed_5651_, v_x_112288__boxed_5652_, v_x_5649_, v_x_5650_);
return v_res_5653_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4___redArg(lean_object* v_x_5654_, lean_object* v_x_5655_, lean_object* v_x_5656_){
_start:
{
uint64_t v___x_5657_; size_t v___x_5658_; size_t v___x_5659_; lean_object* v___x_5660_; 
v___x_5657_ = l_Lean_instHashableMVarId_hash(v_x_5655_);
v___x_5658_ = lean_uint64_to_usize(v___x_5657_);
v___x_5659_ = ((size_t)1ULL);
v___x_5660_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg(v_x_5654_, v___x_5658_, v___x_5659_, v_x_5655_, v_x_5656_);
return v___x_5660_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___redArg(lean_object* v_mvarId_5661_, lean_object* v_val_5662_, lean_object* v___y_5663_){
_start:
{
lean_object* v___x_5665_; lean_object* v_mctx_5666_; lean_object* v_cache_5667_; lean_object* v_zetaDeltaFVarIds_5668_; lean_object* v_postponed_5669_; lean_object* v_diag_5670_; lean_object* v___x_5672_; uint8_t v_isShared_5673_; uint8_t v_isSharedCheck_5699_; 
v___x_5665_ = lean_st_ref_take(v___y_5663_);
v_mctx_5666_ = lean_ctor_get(v___x_5665_, 0);
v_cache_5667_ = lean_ctor_get(v___x_5665_, 1);
v_zetaDeltaFVarIds_5668_ = lean_ctor_get(v___x_5665_, 2);
v_postponed_5669_ = lean_ctor_get(v___x_5665_, 3);
v_diag_5670_ = lean_ctor_get(v___x_5665_, 4);
v_isSharedCheck_5699_ = !lean_is_exclusive(v___x_5665_);
if (v_isSharedCheck_5699_ == 0)
{
v___x_5672_ = v___x_5665_;
v_isShared_5673_ = v_isSharedCheck_5699_;
goto v_resetjp_5671_;
}
else
{
lean_inc(v_diag_5670_);
lean_inc(v_postponed_5669_);
lean_inc(v_zetaDeltaFVarIds_5668_);
lean_inc(v_cache_5667_);
lean_inc(v_mctx_5666_);
lean_dec(v___x_5665_);
v___x_5672_ = lean_box(0);
v_isShared_5673_ = v_isSharedCheck_5699_;
goto v_resetjp_5671_;
}
v_resetjp_5671_:
{
lean_object* v_depth_5674_; lean_object* v_levelAssignDepth_5675_; lean_object* v_lmvarCounter_5676_; lean_object* v_mvarCounter_5677_; lean_object* v_lDecls_5678_; lean_object* v_decls_5679_; lean_object* v_userNames_5680_; lean_object* v_lAssignment_5681_; lean_object* v_eAssignment_5682_; lean_object* v_dAssignment_5683_; lean_object* v_instanceTypedMVars_5684_; lean_object* v___x_5686_; uint8_t v_isShared_5687_; uint8_t v_isSharedCheck_5698_; 
v_depth_5674_ = lean_ctor_get(v_mctx_5666_, 0);
v_levelAssignDepth_5675_ = lean_ctor_get(v_mctx_5666_, 1);
v_lmvarCounter_5676_ = lean_ctor_get(v_mctx_5666_, 2);
v_mvarCounter_5677_ = lean_ctor_get(v_mctx_5666_, 3);
v_lDecls_5678_ = lean_ctor_get(v_mctx_5666_, 4);
v_decls_5679_ = lean_ctor_get(v_mctx_5666_, 5);
v_userNames_5680_ = lean_ctor_get(v_mctx_5666_, 6);
v_lAssignment_5681_ = lean_ctor_get(v_mctx_5666_, 7);
v_eAssignment_5682_ = lean_ctor_get(v_mctx_5666_, 8);
v_dAssignment_5683_ = lean_ctor_get(v_mctx_5666_, 9);
v_instanceTypedMVars_5684_ = lean_ctor_get(v_mctx_5666_, 10);
v_isSharedCheck_5698_ = !lean_is_exclusive(v_mctx_5666_);
if (v_isSharedCheck_5698_ == 0)
{
v___x_5686_ = v_mctx_5666_;
v_isShared_5687_ = v_isSharedCheck_5698_;
goto v_resetjp_5685_;
}
else
{
lean_inc(v_instanceTypedMVars_5684_);
lean_inc(v_dAssignment_5683_);
lean_inc(v_eAssignment_5682_);
lean_inc(v_lAssignment_5681_);
lean_inc(v_userNames_5680_);
lean_inc(v_decls_5679_);
lean_inc(v_lDecls_5678_);
lean_inc(v_mvarCounter_5677_);
lean_inc(v_lmvarCounter_5676_);
lean_inc(v_levelAssignDepth_5675_);
lean_inc(v_depth_5674_);
lean_dec(v_mctx_5666_);
v___x_5686_ = lean_box(0);
v_isShared_5687_ = v_isSharedCheck_5698_;
goto v_resetjp_5685_;
}
v_resetjp_5685_:
{
lean_object* v___x_5688_; lean_object* v___x_5689_; lean_object* v___x_5691_; 
v___x_5688_ = lean_box(0);
v___x_5689_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4___redArg(v_eAssignment_5682_, v_mvarId_5661_, v_val_5662_);
if (v_isShared_5687_ == 0)
{
lean_ctor_set(v___x_5686_, 8, v___x_5689_);
v___x_5691_ = v___x_5686_;
goto v_reusejp_5690_;
}
else
{
lean_object* v_reuseFailAlloc_5697_; 
v_reuseFailAlloc_5697_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_5697_, 0, v_depth_5674_);
lean_ctor_set(v_reuseFailAlloc_5697_, 1, v_levelAssignDepth_5675_);
lean_ctor_set(v_reuseFailAlloc_5697_, 2, v_lmvarCounter_5676_);
lean_ctor_set(v_reuseFailAlloc_5697_, 3, v_mvarCounter_5677_);
lean_ctor_set(v_reuseFailAlloc_5697_, 4, v_lDecls_5678_);
lean_ctor_set(v_reuseFailAlloc_5697_, 5, v_decls_5679_);
lean_ctor_set(v_reuseFailAlloc_5697_, 6, v_userNames_5680_);
lean_ctor_set(v_reuseFailAlloc_5697_, 7, v_lAssignment_5681_);
lean_ctor_set(v_reuseFailAlloc_5697_, 8, v___x_5689_);
lean_ctor_set(v_reuseFailAlloc_5697_, 9, v_dAssignment_5683_);
lean_ctor_set(v_reuseFailAlloc_5697_, 10, v_instanceTypedMVars_5684_);
v___x_5691_ = v_reuseFailAlloc_5697_;
goto v_reusejp_5690_;
}
v_reusejp_5690_:
{
lean_object* v___x_5693_; 
if (v_isShared_5673_ == 0)
{
lean_ctor_set(v___x_5672_, 0, v___x_5691_);
v___x_5693_ = v___x_5672_;
goto v_reusejp_5692_;
}
else
{
lean_object* v_reuseFailAlloc_5696_; 
v_reuseFailAlloc_5696_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_5696_, 0, v___x_5691_);
lean_ctor_set(v_reuseFailAlloc_5696_, 1, v_cache_5667_);
lean_ctor_set(v_reuseFailAlloc_5696_, 2, v_zetaDeltaFVarIds_5668_);
lean_ctor_set(v_reuseFailAlloc_5696_, 3, v_postponed_5669_);
lean_ctor_set(v_reuseFailAlloc_5696_, 4, v_diag_5670_);
v___x_5693_ = v_reuseFailAlloc_5696_;
goto v_reusejp_5692_;
}
v_reusejp_5692_:
{
lean_object* v___x_5694_; uint8_t v_tag_5695_; 
v___x_5694_ = lean_st_ref_put(v___y_5663_, v___x_5693_);
v_tag_5695_ = 0;
struct lean_results_1 _res = {v___x_5688_, v_tag_5695_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___redArg___boxed(lean_object* v_mvarId_5700_, lean_object* v_val_5701_, lean_object* v___y_5702_, lean_object* v___y_5703_){
_start:
{
lean_object* v_res_5704_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___redArg(v_mvarId_5700_, v_val_5701_, v___y_5702_);
v_res_5704_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5704_, 0, _res.v0);
}
lean_dec(v___y_5702_);
return v_res_5704_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3(lean_object* v_goal_5709_, lean_object* v_c_5710_, lean_object* v_numCases_5711_, uint8_t v_isRec_5712_, lean_object* v_candidates_x3f_5713_, uint8_t v_compress_5714_, lean_object* v_kp_5715_, uint8_t v_stopAtFirstFailure_5716_, lean_object* v___y_5717_, lean_object* v___y_5718_, lean_object* v___y_5719_, lean_object* v___y_5720_, lean_object* v___y_5721_, lean_object* v___y_5722_, lean_object* v___y_5723_, lean_object* v___y_5724_, lean_object* v___y_5725_){
_start:
{
lean_object* v___y_5727_; uint8_t v___y_5728_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v___y_5718_);
v___y_5727_ = _res.v0;
v___y_5728_ = _res.v1;
}
if (v___y_5728_ == 0)
{
uint8_t v_trace_5729_; lean_object* v___y_5730_; uint8_t v___y_5731_; 
v_trace_5729_ = lean_ctor_get_uint8(v___y_5727_, sizeof(void*)*19);
lean_dec(v___y_5727_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_saveStateIfTracing___redArg(v___y_5718_, v___y_5719_, v___y_5723_, v___y_5725_);
v___y_5730_ = _res.v0;
v___y_5731_ = _res.v1;
}
if (v___y_5731_ == 0)
{
lean_object* v___y_5732_; uint8_t v___y_5733_; 
lean_inc_ref(v_goal_5709_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_mkAuxMVar(v_goal_5709_, v___y_5722_, v___y_5723_, v___y_5724_, v___y_5725_);
v___y_5732_ = _res.v0;
v___y_5733_ = _res.v1;
}
if (v___y_5733_ == 0)
{
lean_object* v_mvarId_5734_; lean_object* v___x_5735_; lean_object* v___x_5736_; lean_object* v___f_5737_; lean_object* v___x_5738_; lean_object* v___f_5739_; lean_object* v___y_5740_; uint8_t v___y_5741_; 
v_mvarId_5734_ = lean_ctor_get(v_goal_5709_, 1);
v___x_5735_ = l_Lean_Meta_Grind_SplitInfo_getExpr(v_c_5710_);
v___x_5736_ = lean_box(v_isRec_5712_);
lean_inc(v___y_5732_);
lean_inc_ref_n(v_c_5710_, 2);
lean_inc_ref(v___x_5735_);
v___f_5737_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_splitCore___redArg___lam__0___boxed), 17, 5);
lean_closure_set(v___f_5737_, 0, v___x_5735_);
lean_closure_set(v___f_5737_, 1, v_c_5710_);
lean_closure_set(v___f_5737_, 2, v___y_5732_);
lean_closure_set(v___f_5737_, 3, v_numCases_5711_);
lean_closure_set(v___f_5737_, 4, v___x_5736_);
v___x_5738_ = lean_box(v_trace_5729_);
lean_inc_ref(v_goal_5709_);
v___f_5739_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_splitCore___redArg___lam__1___boxed), 15, 5);
lean_closure_set(v___f_5739_, 0, v_goal_5709_);
lean_closure_set(v___f_5739_, 1, v___x_5738_);
lean_closure_set(v___f_5739_, 2, v___f_5737_);
lean_closure_set(v___f_5739_, 3, v_c_5710_);
lean_closure_set(v___f_5739_, 4, v_candidates_x3f_5713_);
lean_inc(v_mvarId_5734_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(v_mvarId_5734_, v___f_5739_, v___y_5717_, v___y_5718_, v___y_5719_, v___y_5720_, v___y_5721_, v___y_5722_, v___y_5723_, v___y_5724_, v___y_5725_);
v___y_5740_ = _res.v0;
v___y_5741_ = _res.v1;
}
if (v___y_5741_ == 0)
{
lean_object* v_fst_5742_; lean_object* v_snd_5743_; lean_object* v___x_5745_; uint8_t v_isShared_5746_; uint8_t v_isSharedCheck_5860_; 
v_fst_5742_ = lean_ctor_get(v___y_5740_, 0);
v_snd_5743_ = lean_ctor_get(v___y_5740_, 1);
v_isSharedCheck_5860_ = !lean_is_exclusive(v___y_5740_);
if (v_isSharedCheck_5860_ == 0)
{
v___x_5745_ = v___y_5740_;
v_isShared_5746_ = v_isSharedCheck_5860_;
goto v_resetjp_5744_;
}
else
{
lean_inc(v_snd_5743_);
lean_inc(v_fst_5742_);
lean_dec(v___y_5740_);
v___x_5745_ = lean_box(0);
v_isShared_5746_ = v_isSharedCheck_5860_;
goto v_resetjp_5744_;
}
v_resetjp_5744_:
{
lean_object* v_fst_5747_; lean_object* v_snd_5748_; lean_object* v___x_5750_; uint8_t v_isShared_5751_; uint8_t v_isSharedCheck_5859_; 
v_fst_5747_ = lean_ctor_get(v_fst_5742_, 0);
v_snd_5748_ = lean_ctor_get(v_fst_5742_, 1);
v_isSharedCheck_5859_ = !lean_is_exclusive(v_fst_5742_);
if (v_isSharedCheck_5859_ == 0)
{
v___x_5750_ = v_fst_5742_;
v_isShared_5751_ = v_isSharedCheck_5859_;
goto v_resetjp_5749_;
}
else
{
lean_inc(v_snd_5748_);
lean_inc(v_fst_5747_);
lean_dec(v_fst_5742_);
v___x_5750_ = lean_box(0);
v_isShared_5751_ = v_isSharedCheck_5859_;
goto v_resetjp_5749_;
}
v_resetjp_5749_:
{
lean_object* v___y_5753_; lean_object* v___y_5754_; lean_object* v___y_5755_; lean_object* v___y_5756_; lean_object* v___y_5757_; lean_object* v___f_5780_; lean_object* v___x_5781_; lean_object* v___x_5782_; lean_object* v_congrThms_5783_; lean_object* v_simp_5784_; lean_object* v_symSimp_5785_; lean_object* v_symDSimp_5786_; lean_object* v_lastTag_5787_; lean_object* v_counters_5788_; lean_object* v_splitDiags_5789_; lean_object* v_ematchDiags_5790_; lean_object* v_lawfulEqCmpMap_5791_; lean_object* v_reflCmpMap_5792_; lean_object* v_anchors_5793_; lean_object* v_fvarAnchors_5794_; lean_object* v_instanceMap_5795_; lean_object* v_hoistedDecls_5796_; lean_object* v_proofInfos_5797_; lean_object* v_numBranches_5798_; lean_object* v___x_5800_; uint8_t v_isShared_5801_; uint8_t v_isSharedCheck_5858_; 
lean_inc(v_snd_5743_);
v___f_5780_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_splitCore___redArg___lam__2___boxed), 12, 2);
lean_closure_set(v___f_5780_, 0, v_snd_5743_);
lean_closure_set(v___f_5780_, 1, v___y_5732_);
v___x_5781_ = l_List_lengthTR___redArg(v_fst_5747_);
v___x_5782_ = lean_st_ref_take(v___y_5719_);
v_congrThms_5783_ = lean_ctor_get(v___x_5782_, 0);
v_simp_5784_ = lean_ctor_get(v___x_5782_, 1);
v_symSimp_5785_ = lean_ctor_get(v___x_5782_, 2);
v_symDSimp_5786_ = lean_ctor_get(v___x_5782_, 3);
v_lastTag_5787_ = lean_ctor_get(v___x_5782_, 4);
v_counters_5788_ = lean_ctor_get(v___x_5782_, 5);
v_splitDiags_5789_ = lean_ctor_get(v___x_5782_, 6);
v_ematchDiags_5790_ = lean_ctor_get(v___x_5782_, 7);
v_lawfulEqCmpMap_5791_ = lean_ctor_get(v___x_5782_, 8);
v_reflCmpMap_5792_ = lean_ctor_get(v___x_5782_, 9);
v_anchors_5793_ = lean_ctor_get(v___x_5782_, 10);
v_fvarAnchors_5794_ = lean_ctor_get(v___x_5782_, 11);
v_instanceMap_5795_ = lean_ctor_get(v___x_5782_, 12);
v_hoistedDecls_5796_ = lean_ctor_get(v___x_5782_, 13);
v_proofInfos_5797_ = lean_ctor_get(v___x_5782_, 14);
v_numBranches_5798_ = lean_ctor_get(v___x_5782_, 15);
v_isSharedCheck_5858_ = !lean_is_exclusive(v___x_5782_);
if (v_isSharedCheck_5858_ == 0)
{
v___x_5800_ = v___x_5782_;
v_isShared_5801_ = v_isSharedCheck_5858_;
goto v_resetjp_5799_;
}
else
{
lean_inc(v_numBranches_5798_);
lean_inc(v_proofInfos_5797_);
lean_inc(v_hoistedDecls_5796_);
lean_inc(v_instanceMap_5795_);
lean_inc(v_fvarAnchors_5794_);
lean_inc(v_anchors_5793_);
lean_inc(v_reflCmpMap_5792_);
lean_inc(v_lawfulEqCmpMap_5791_);
lean_inc(v_ematchDiags_5790_);
lean_inc(v_splitDiags_5789_);
lean_inc(v_counters_5788_);
lean_inc(v_lastTag_5787_);
lean_inc(v_symDSimp_5786_);
lean_inc(v_symSimp_5785_);
lean_inc(v_simp_5784_);
lean_inc(v_congrThms_5783_);
lean_dec(v___x_5782_);
v___x_5800_ = lean_box(0);
v_isShared_5801_ = v_isSharedCheck_5858_;
goto v_resetjp_5799_;
}
v___jp_5752_:
{
lean_object* v___x_5758_; uint8_t v___x_5759_; 
v___x_5758_ = lean_array_get_size(v___y_5755_);
v___x_5759_ = lean_nat_dec_eq(v___x_5758_, v___y_5753_);
if (v___x_5759_ == 0)
{
lean_object* v___x_5760_; lean_object* v___x_5761_; uint8_t v_tag_5762_; 
lean_dec(v___y_5754_);
lean_dec(v_snd_5748_);
v___x_5760_ = lean_array_to_list(v___y_5755_);
v___x_5761_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_5761_, 0, v___x_5760_);
v_tag_5762_ = 0;
struct lean_results_1 _res = {v___x_5761_, v_tag_5762_};
return _res;
}
else
{
lean_dec(v___y_5755_);
if (lean_obj_tag(v_snd_5748_) == 1)
{
lean_object* v_val_5763_; lean_object* v___x_5765_; uint8_t v_isShared_5766_; uint8_t v_isSharedCheck_5777_; 
v_val_5763_ = lean_ctor_get(v_snd_5748_, 0);
v_isSharedCheck_5777_ = !lean_is_exclusive(v_snd_5748_);
if (v_isSharedCheck_5777_ == 0)
{
v___x_5765_ = v_snd_5748_;
v_isShared_5766_ = v_isSharedCheck_5777_;
goto v_resetjp_5764_;
}
else
{
lean_inc(v_val_5763_);
lean_dec(v_snd_5748_);
v___x_5765_ = lean_box(0);
v_isShared_5766_ = v_isSharedCheck_5777_;
goto v_resetjp_5764_;
}
v_resetjp_5764_:
{
lean_object* v___y_5767_; uint8_t v___y_5768_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_SplitAnchorRefInfo_toSyntax___redArg(v_val_5763_, v___y_5756_);
v___y_5767_ = _res.v0;
v___y_5768_ = _res.v1;
}
lean_dec(v_val_5763_);
if (v___y_5768_ == 0)
{
lean_object* v___y_5769_; uint8_t v___y_5770_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_mkCasesResultSeq(v___y_5767_, v___y_5754_, v_compress_5714_, v___y_5756_, v___y_5757_);
v___y_5769_ = _res.v0;
v___y_5770_ = _res.v1;
}
if (v___y_5770_ == 0)
{
lean_object* v___x_5772_; 
if (v_isShared_5766_ == 0)
{
lean_ctor_set_tag(v___x_5765_, 0);
lean_ctor_set(v___x_5765_, 0, v___y_5769_);
v___x_5772_ = v___x_5765_;
goto v_reusejp_5771_;
}
else
{
lean_object* v_reuseFailAlloc_5774_; 
v_reuseFailAlloc_5774_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_5774_, 0, v___y_5769_);
v___x_5772_ = v_reuseFailAlloc_5774_;
goto v_reusejp_5771_;
}
v_reusejp_5771_:
{
uint8_t v_tag_5773_; 
v_tag_5773_ = 0;
struct lean_results_1 _res = {v___x_5772_, v_tag_5773_};
return _res;
}
}
else
{
uint8_t v_tag_5775_; 
lean_del_object(v___x_5765_);
v_tag_5775_ = 1;
struct lean_results_1 _res = {v___y_5769_, v_tag_5775_};
return _res;
}
}
else
{
uint8_t v_tag_5776_; 
lean_del_object(v___x_5765_);
lean_dec(v___y_5754_);
v_tag_5776_ = 1;
struct lean_results_1 _res = {v___y_5767_, v_tag_5776_};
return _res;
}
}
}
else
{
lean_object* v___x_5778_; uint8_t v_tag_5779_; 
lean_dec(v___y_5754_);
lean_dec(v_snd_5748_);
v___x_5778_ = ((lean_object*)(l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___closed__0));
v_tag_5779_ = 0;
struct lean_results_1 _res = {v___x_5778_, v_tag_5779_};
return _res;
}
}
}
v_resetjp_5799_:
{
lean_object* v___y_5803_; 
if (v_isRec_5712_ == 0)
{
lean_object* v___x_5856_; lean_object* v___x_5857_; 
v___x_5856_ = lean_unsigned_to_nat(1u);
v___x_5857_ = lean_nat_sub(v___x_5781_, v___x_5856_);
v___y_5803_ = v___x_5857_;
goto v___jp_5802_;
}
else
{
lean_inc(v___x_5781_);
v___y_5803_ = v___x_5781_;
goto v___jp_5802_;
}
v___jp_5802_:
{
lean_object* v___x_5804_; lean_object* v___x_5806_; 
v___x_5804_ = lean_nat_add(v_numBranches_5798_, v___y_5803_);
lean_dec(v___y_5803_);
lean_dec(v_numBranches_5798_);
if (v_isShared_5801_ == 0)
{
lean_ctor_set(v___x_5800_, 15, v___x_5804_);
v___x_5806_ = v___x_5800_;
goto v_reusejp_5805_;
}
else
{
lean_object* v_reuseFailAlloc_5855_; 
v_reuseFailAlloc_5855_ = lean_alloc_ctor(0, 16, 0);
lean_ctor_set(v_reuseFailAlloc_5855_, 0, v_congrThms_5783_);
lean_ctor_set(v_reuseFailAlloc_5855_, 1, v_simp_5784_);
lean_ctor_set(v_reuseFailAlloc_5855_, 2, v_symSimp_5785_);
lean_ctor_set(v_reuseFailAlloc_5855_, 3, v_symDSimp_5786_);
lean_ctor_set(v_reuseFailAlloc_5855_, 4, v_lastTag_5787_);
lean_ctor_set(v_reuseFailAlloc_5855_, 5, v_counters_5788_);
lean_ctor_set(v_reuseFailAlloc_5855_, 6, v_splitDiags_5789_);
lean_ctor_set(v_reuseFailAlloc_5855_, 7, v_ematchDiags_5790_);
lean_ctor_set(v_reuseFailAlloc_5855_, 8, v_lawfulEqCmpMap_5791_);
lean_ctor_set(v_reuseFailAlloc_5855_, 9, v_reflCmpMap_5792_);
lean_ctor_set(v_reuseFailAlloc_5855_, 10, v_anchors_5793_);
lean_ctor_set(v_reuseFailAlloc_5855_, 11, v_fvarAnchors_5794_);
lean_ctor_set(v_reuseFailAlloc_5855_, 12, v_instanceMap_5795_);
lean_ctor_set(v_reuseFailAlloc_5855_, 13, v_hoistedDecls_5796_);
lean_ctor_set(v_reuseFailAlloc_5855_, 14, v_proofInfos_5797_);
lean_ctor_set(v_reuseFailAlloc_5855_, 15, v___x_5804_);
v___x_5806_ = v_reuseFailAlloc_5855_;
goto v_reusejp_5805_;
}
v_reusejp_5805_:
{
lean_object* v___x_5807_; lean_object* v_toGoalState_5808_; lean_object* v_mvarId_5809_; lean_object* v_goalStack_5810_; lean_object* v___x_5812_; 
v___x_5807_ = lean_st_ref_put(v___y_5719_, v___x_5806_);
v_toGoalState_5808_ = lean_ctor_get(v_snd_5743_, 0);
v_mvarId_5809_ = lean_ctor_get(v_snd_5743_, 1);
lean_inc_n(v_mvarId_5809_, 2);
v_goalStack_5810_ = lean_ctor_get(v_toGoalState_5808_, 19);
lean_inc_ref(v_goalStack_5810_);
lean_inc_ref(v_toGoalState_5808_);
if (v_isShared_5751_ == 0)
{
lean_ctor_set(v___x_5750_, 1, v_toGoalState_5808_);
lean_ctor_set(v___x_5750_, 0, v_mvarId_5809_);
v___x_5812_ = v___x_5750_;
goto v_reusejp_5811_;
}
else
{
lean_object* v_reuseFailAlloc_5854_; 
v_reuseFailAlloc_5854_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5854_, 0, v_mvarId_5809_);
lean_ctor_set(v_reuseFailAlloc_5854_, 1, v_toGoalState_5808_);
v___x_5812_ = v_reuseFailAlloc_5854_;
goto v_reusejp_5811_;
}
v_reusejp_5811_:
{
lean_object* v___x_5813_; lean_object* v___x_5814_; lean_object* v___y_5815_; uint8_t v___y_5816_; 
lean_inc_ref(v_goalStack_5810_);
v___x_5813_ = lean_array_push(v_goalStack_5810_, v___x_5812_);
lean_inc_ref(v_c_5710_);
v___x_5814_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_SplitInfo_getAnchor___boxed), 11, 1);
lean_closure_set(v___x_5814_, 0, v_c_5710_);
lean_inc(v_mvarId_5809_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(v_mvarId_5809_, v___x_5814_, v___y_5717_, v___y_5718_, v___y_5719_, v___y_5720_, v___y_5721_, v___y_5722_, v___y_5723_, v___y_5724_, v___y_5725_);
v___y_5815_ = _res.v0;
v___y_5816_ = _res.v1;
}
if (v___y_5816_ == 0)
{
lean_object* v___x_5817_; lean_object* v___x_5818_; uint64_t v___x_5819_; lean_object* v___x_5820_; lean_object* v___x_5821_; lean_object* v___x_5822_; lean_object* v___x_5823_; lean_object* v___x_5825_; 
v___x_5817_ = lean_unsigned_to_nat(0u);
v___x_5818_ = ((lean_object*)(l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___closed__1));
v___x_5819_ = lean_unbox_uint64(v___y_5815_);
lean_dec(v___y_5815_);
lean_inc_n(v___x_5781_, 2);
lean_inc_ref(v_toGoalState_5808_);
v___x_5820_ = l_List_mapIdx_go___at___00Lean_Meta_Grind_Action_splitCore_spec__2(v_toGoalState_5808_, v_c_5710_, v___x_5735_, v___x_5781_, v___x_5813_, v___x_5819_, v_fst_5747_, v___x_5818_);
lean_dec_ref(v_c_5710_);
v___x_5821_ = lean_box(0);
v___x_5822_ = lean_unsigned_to_nat(1u);
v___x_5823_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_5823_, 0, v___x_5817_);
lean_ctor_set(v___x_5823_, 1, v___x_5781_);
lean_ctor_set(v___x_5823_, 2, v___x_5822_);
if (v_isShared_5746_ == 0)
{
lean_ctor_set(v___x_5745_, 1, v___x_5823_);
lean_ctor_set(v___x_5745_, 0, v___x_5821_);
v___x_5825_ = v___x_5745_;
goto v_reusejp_5824_;
}
else
{
lean_object* v_reuseFailAlloc_5852_; 
v_reuseFailAlloc_5852_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_5852_, 0, v___x_5821_);
lean_ctor_set(v_reuseFailAlloc_5852_, 1, v___x_5823_);
v___x_5825_ = v_reuseFailAlloc_5852_;
goto v_reusejp_5824_;
}
v_reusejp_5824_:
{
lean_object* v___x_5826_; lean_object* v___x_5827_; lean_object* v___x_5828_; lean_object* v___y_5829_; uint8_t v___y_5830_; 
v___x_5826_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5826_, 0, v___x_5818_);
lean_ctor_set(v___x_5826_, 1, v___x_5825_);
v___x_5827_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5827_, 0, v___x_5818_);
lean_ctor_set(v___x_5827_, 1, v___x_5826_);
v___x_5828_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_5828_, 0, v___x_5821_);
lean_ctor_set(v___x_5828_, 1, v___x_5827_);
lean_inc(v_mvarId_5809_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg(v_kp_5715_, v___y_5730_, v_goal_5709_, v___x_5781_, v_snd_5743_, v_mvarId_5809_, v_stopAtFirstFailure_5716_, v_goalStack_5810_, v___x_5820_, v___x_5828_, v___y_5717_, v___y_5718_, v___y_5719_, v___y_5720_, v___y_5721_, v___y_5722_, v___y_5723_, v___y_5724_, v___y_5725_);
v___y_5829_ = _res.v0;
v___y_5830_ = _res.v1;
}
lean_dec(v___x_5820_);
lean_dec_ref(v_goalStack_5810_);
lean_dec(v___x_5781_);
if (v___y_5830_ == 0)
{
lean_object* v_fst_5831_; 
v_fst_5831_ = lean_ctor_get(v___y_5829_, 0);
if (!lean_is_scalar(v_fst_5831_))
{
lean_object* v_val_5849_; uint8_t v_tag_5850_; 
lean_inc_ref(v_fst_5831_);
lean_dec(v___y_5829_);
lean_dec(v_mvarId_5809_);
lean_dec_ref(v___f_5780_);
lean_dec(v_snd_5748_);
v_val_5849_ = lean_ctor_get(v_fst_5831_, 0);
lean_inc(v_val_5849_);
lean_dec_ref_known(v_fst_5831_, 1);
v_tag_5850_ = 0;
struct lean_results_1 _res = {v_val_5849_, v_tag_5850_};
return _res;
}
else
{
lean_object* v_snd_5832_; lean_object* v_snd_5833_; lean_object* v_fst_5834_; lean_object* v_fst_5835_; lean_object* v___y_5836_; uint8_t v___y_5837_; 
v_snd_5832_ = lean_ctor_get(v___y_5829_, 1);
lean_inc(v_snd_5832_);
lean_dec(v___y_5829_);
v_snd_5833_ = lean_ctor_get(v_snd_5832_, 1);
lean_inc(v_snd_5833_);
v_fst_5834_ = lean_ctor_get(v_snd_5832_, 0);
lean_inc(v_fst_5834_);
lean_dec(v_snd_5832_);
v_fst_5835_ = lean_ctor_get(v_snd_5833_, 0);
lean_inc(v_fst_5835_);
lean_dec(v_snd_5833_);
lean_inc(v_mvarId_5809_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(v_mvarId_5809_, v___f_5780_, v___y_5717_, v___y_5718_, v___y_5719_, v___y_5720_, v___y_5721_, v___y_5722_, v___y_5723_, v___y_5724_, v___y_5725_);
v___y_5836_ = _res.v0;
v___y_5837_ = _res.v1;
}
if (v___y_5837_ == 0)
{
lean_object* v___y_5838_; uint8_t v___y_5839_; 
lean_inc(v_mvarId_5809_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_5809_, v___y_5722_, v___y_5723_, v___y_5724_, v___y_5725_);
v___y_5838_ = _res.v0;
v___y_5839_ = _res.v1;
}
if (v___y_5839_ == 0)
{
uint8_t v___x_5840_; 
v___x_5840_ = l_Lean_Expr_isFalse(v___y_5838_);
lean_dec(v___y_5838_);
if (v___x_5840_ == 0)
{
lean_object* v___y_5841_; uint8_t v___y_5842_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___redArg(v_mvarId_5809_, v___y_5836_, v___y_5723_);
v___y_5841_ = _res.v0;
v___y_5842_ = _res.v1;
}
lean_dec(v___y_5841_);
v___y_5753_ = v___x_5817_;
v___y_5754_ = v_fst_5834_;
v___y_5755_ = v_fst_5835_;
v___y_5756_ = v___y_5724_;
v___y_5757_ = v___y_5725_;
goto v___jp_5752_;
}
else
{
lean_object* v___x_5843_; lean_object* v___x_5844_; lean_object* v___y_5845_; uint8_t v___y_5846_; 
v___x_5843_ = lean_obj_once(&l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1, &l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1_once, _init_l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg___lam__1___closed__1);
v___x_5844_ = l_Lean_Meta_mkExpectedPropHint(v___y_5836_, v___x_5843_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___redArg(v_mvarId_5809_, v___x_5844_, v___y_5723_);
v___y_5845_ = _res.v0;
v___y_5846_ = _res.v1;
}
lean_dec(v___y_5845_);
v___y_5753_ = v___x_5817_;
v___y_5754_ = v_fst_5834_;
v___y_5755_ = v_fst_5835_;
v___y_5756_ = v___y_5724_;
v___y_5757_ = v___y_5725_;
goto v___jp_5752_;
}
}
else
{
uint8_t v_tag_5847_; 
lean_dec(v___y_5836_);
lean_dec(v_fst_5835_);
lean_dec(v_fst_5834_);
lean_dec(v_mvarId_5809_);
lean_dec(v_snd_5748_);
v_tag_5847_ = 1;
struct lean_results_1 _res = {v___y_5838_, v_tag_5847_};
return _res;
}
}
else
{
uint8_t v_tag_5848_; 
lean_dec(v_fst_5835_);
lean_dec(v_fst_5834_);
lean_dec(v_mvarId_5809_);
lean_dec(v_snd_5748_);
v_tag_5848_ = 1;
struct lean_results_1 _res = {v___y_5836_, v_tag_5848_};
return _res;
}
}
}
else
{
uint8_t v_tag_5851_; 
lean_dec(v_mvarId_5809_);
lean_dec_ref(v___f_5780_);
lean_dec(v_snd_5748_);
v_tag_5851_ = 1;
struct lean_results_1 _res = {v___y_5829_, v_tag_5851_};
return _res;
}
}
}
else
{
uint8_t v_tag_5853_; 
lean_dec_ref(v___x_5813_);
lean_dec_ref(v_goalStack_5810_);
lean_dec(v_mvarId_5809_);
lean_dec(v___x_5781_);
lean_dec_ref(v___f_5780_);
lean_dec(v_snd_5748_);
lean_dec(v_fst_5747_);
lean_del_object(v___x_5745_);
lean_dec(v_snd_5743_);
lean_dec_ref(v___x_5735_);
lean_dec(v___y_5730_);
lean_dec_ref(v_kp_5715_);
lean_dec_ref(v_c_5710_);
lean_dec_ref(v_goal_5709_);
v_tag_5853_ = 1;
struct lean_results_1 _res = {v___y_5815_, v_tag_5853_};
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
uint8_t v_tag_5861_; 
lean_dec_ref(v___x_5735_);
lean_dec(v___y_5732_);
lean_dec(v___y_5730_);
lean_dec_ref(v_kp_5715_);
lean_dec_ref(v_c_5710_);
lean_dec_ref(v_goal_5709_);
v_tag_5861_ = 1;
struct lean_results_1 _res = {v___y_5740_, v_tag_5861_};
return _res;
}
}
else
{
uint8_t v_tag_5862_; 
lean_dec(v___y_5730_);
lean_dec_ref(v_kp_5715_);
lean_dec(v_candidates_x3f_5713_);
lean_dec(v_numCases_5711_);
lean_dec_ref(v_c_5710_);
lean_dec_ref(v_goal_5709_);
v_tag_5862_ = 1;
struct lean_results_1 _res = {v___y_5732_, v_tag_5862_};
return _res;
}
}
else
{
uint8_t v_tag_5863_; 
lean_dec_ref(v_kp_5715_);
lean_dec(v_candidates_x3f_5713_);
lean_dec(v_numCases_5711_);
lean_dec_ref(v_c_5710_);
lean_dec_ref(v_goal_5709_);
v_tag_5863_ = 1;
struct lean_results_1 _res = {v___y_5730_, v_tag_5863_};
return _res;
}
}
else
{
uint8_t v_tag_5864_; 
lean_dec_ref(v_kp_5715_);
lean_dec(v_candidates_x3f_5713_);
lean_dec(v_numCases_5711_);
lean_dec_ref(v_c_5710_);
lean_dec_ref(v_goal_5709_);
v_tag_5864_ = 1;
struct lean_results_1 _res = {v___y_5727_, v_tag_5864_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___boxed(lean_object** _args){
lean_object* v_goal_5865_ = _args[0];
lean_object* v_c_5866_ = _args[1];
lean_object* v_numCases_5867_ = _args[2];
lean_object* v_isRec_5868_ = _args[3];
lean_object* v_candidates_x3f_5869_ = _args[4];
lean_object* v_compress_5870_ = _args[5];
lean_object* v_kp_5871_ = _args[6];
lean_object* v_stopAtFirstFailure_5872_ = _args[7];
lean_object* v___y_5873_ = _args[8];
lean_object* v___y_5874_ = _args[9];
lean_object* v___y_5875_ = _args[10];
lean_object* v___y_5876_ = _args[11];
lean_object* v___y_5877_ = _args[12];
lean_object* v___y_5878_ = _args[13];
lean_object* v___y_5879_ = _args[14];
lean_object* v___y_5880_ = _args[15];
lean_object* v___y_5881_ = _args[16];
lean_object* v___y_5882_ = _args[17];
_start:
{
uint8_t v_isRec_boxed_5883_; uint8_t v_compress_boxed_5884_; uint8_t v_stopAtFirstFailure_boxed_5885_; lean_object* v_res_5886_; 
v_isRec_boxed_5883_ = lean_unbox(v_isRec_5868_);
v_compress_boxed_5884_ = lean_unbox(v_compress_5870_);
v_stopAtFirstFailure_boxed_5885_ = lean_unbox(v_stopAtFirstFailure_5872_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3(v_goal_5865_, v_c_5866_, v_numCases_5867_, v_isRec_boxed_5883_, v_candidates_x3f_5869_, v_compress_boxed_5884_, v_kp_5871_, v_stopAtFirstFailure_boxed_5885_, v___y_5873_, v___y_5874_, v___y_5875_, v___y_5876_, v___y_5877_, v___y_5878_, v___y_5879_, v___y_5880_, v___y_5881_);
v_res_5886_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5886_, 0, _res.v0);
}
lean_dec(v___y_5881_);
lean_dec_ref(v___y_5880_);
lean_dec(v___y_5879_);
lean_dec_ref(v___y_5878_);
lean_dec(v___y_5877_);
lean_dec_ref(v___y_5876_);
lean_dec(v___y_5875_);
lean_dec_ref(v___y_5874_);
lean_dec(v___y_5873_);
return v_res_5886_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore___redArg(lean_object* v_c_5887_, lean_object* v_numCases_5888_, uint8_t v_isRec_5889_, uint8_t v_stopAtFirstFailure_5890_, uint8_t v_compress_5891_, lean_object* v_candidates_x3f_5892_, lean_object* v_goal_5893_, lean_object* v_kp_5894_, lean_object* v_a_5895_, lean_object* v_a_5896_, lean_object* v_a_5897_, lean_object* v_a_5898_, lean_object* v_a_5899_, lean_object* v_a_5900_, lean_object* v_a_5901_, lean_object* v_a_5902_, lean_object* v_a_5903_){
_start:
{
lean_object* v___x_5905_; lean_object* v___x_5906_; lean_object* v___x_5907_; lean_object* v___f_5908_; 
v___x_5905_ = lean_box(v_isRec_5889_);
v___x_5906_ = lean_box(v_compress_5891_);
v___x_5907_ = lean_box(v_stopAtFirstFailure_5890_);
lean_inc_ref(v_goal_5893_);
v___f_5908_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_splitCore___redArg___lam__3___boxed), 18, 8);
lean_closure_set(v___f_5908_, 0, v_goal_5893_);
lean_closure_set(v___f_5908_, 1, v_c_5887_);
lean_closure_set(v___f_5908_, 2, v_numCases_5888_);
lean_closure_set(v___f_5908_, 3, v___x_5905_);
lean_closure_set(v___f_5908_, 4, v_candidates_x3f_5892_);
lean_closure_set(v___f_5908_, 5, v___x_5906_);
lean_closure_set(v___f_5908_, 6, v_kp_5894_);
lean_closure_set(v___f_5908_, 7, v___x_5907_);
return l_Lean_Meta_Grind_withHoistedDecls___redArg(v_goal_5893_, v___f_5908_, v_a_5895_, v_a_5896_, v_a_5897_, v_a_5898_, v_a_5899_, v_a_5900_, v_a_5901_, v_a_5902_, v_a_5903_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___redArg___boxed(lean_object** _args){
lean_object* v_c_5911_ = _args[0];
lean_object* v_numCases_5912_ = _args[1];
lean_object* v_isRec_5913_ = _args[2];
lean_object* v_stopAtFirstFailure_5914_ = _args[3];
lean_object* v_compress_5915_ = _args[4];
lean_object* v_candidates_x3f_5916_ = _args[5];
lean_object* v_goal_5917_ = _args[6];
lean_object* v_kp_5918_ = _args[7];
lean_object* v_a_5919_ = _args[8];
lean_object* v_a_5920_ = _args[9];
lean_object* v_a_5921_ = _args[10];
lean_object* v_a_5922_ = _args[11];
lean_object* v_a_5923_ = _args[12];
lean_object* v_a_5924_ = _args[13];
lean_object* v_a_5925_ = _args[14];
lean_object* v_a_5926_ = _args[15];
lean_object* v_a_5927_ = _args[16];
lean_object* v_a_5928_ = _args[17];
_start:
{
uint8_t v_isRec_boxed_5929_; uint8_t v_stopAtFirstFailure_boxed_5930_; uint8_t v_compress_boxed_5931_; lean_object* v_res_5932_; 
v_isRec_boxed_5929_ = lean_unbox(v_isRec_5913_);
v_stopAtFirstFailure_boxed_5930_ = lean_unbox(v_stopAtFirstFailure_5914_);
v_compress_boxed_5931_ = lean_unbox(v_compress_5915_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitCore___redArg(v_c_5911_, v_numCases_5912_, v_isRec_boxed_5929_, v_stopAtFirstFailure_boxed_5930_, v_compress_boxed_5931_, v_candidates_x3f_5916_, v_goal_5917_, v_kp_5918_, v_a_5919_, v_a_5920_, v_a_5921_, v_a_5922_, v_a_5923_, v_a_5924_, v_a_5925_, v_a_5926_, v_a_5927_);
v_res_5932_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5932_, 0, _res.v0);
}
lean_dec(v_a_5927_);
lean_dec_ref(v_a_5926_);
lean_dec(v_a_5925_);
lean_dec_ref(v_a_5924_);
lean_dec(v_a_5923_);
lean_dec_ref(v_a_5922_);
lean_dec(v_a_5921_);
lean_dec_ref(v_a_5920_);
lean_dec(v_a_5919_);
return v_res_5932_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitCore(lean_object* v_c_5933_, lean_object* v_numCases_5934_, uint8_t v_isRec_5935_, uint8_t v_stopAtFirstFailure_5936_, uint8_t v_compress_5937_, lean_object* v_candidates_x3f_5938_, lean_object* v_goal_5939_, lean_object* v_x_5940_, lean_object* v_kp_5941_, lean_object* v_a_5942_, lean_object* v_a_5943_, lean_object* v_a_5944_, lean_object* v_a_5945_, lean_object* v_a_5946_, lean_object* v_a_5947_, lean_object* v_a_5948_, lean_object* v_a_5949_, lean_object* v_a_5950_){
_start:
{
return l_Lean_Meta_Grind_Action_splitCore___redArg(v_c_5933_, v_numCases_5934_, v_isRec_5935_, v_stopAtFirstFailure_5936_, v_compress_5937_, v_candidates_x3f_5938_, v_goal_5939_, v_kp_5941_, v_a_5942_, v_a_5943_, v_a_5944_, v_a_5945_, v_a_5946_, v_a_5947_, v_a_5948_, v_a_5949_, v_a_5950_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitCore___boxed(lean_object** _args){
lean_object* v_c_5954_ = _args[0];
lean_object* v_numCases_5955_ = _args[1];
lean_object* v_isRec_5956_ = _args[2];
lean_object* v_stopAtFirstFailure_5957_ = _args[3];
lean_object* v_compress_5958_ = _args[4];
lean_object* v_candidates_x3f_5959_ = _args[5];
lean_object* v_goal_5960_ = _args[6];
lean_object* v_x_5961_ = _args[7];
lean_object* v_kp_5962_ = _args[8];
lean_object* v_a_5963_ = _args[9];
lean_object* v_a_5964_ = _args[10];
lean_object* v_a_5965_ = _args[11];
lean_object* v_a_5966_ = _args[12];
lean_object* v_a_5967_ = _args[13];
lean_object* v_a_5968_ = _args[14];
lean_object* v_a_5969_ = _args[15];
lean_object* v_a_5970_ = _args[16];
lean_object* v_a_5971_ = _args[17];
lean_object* v_a_5972_ = _args[18];
_start:
{
uint8_t v_isRec_boxed_5973_; uint8_t v_stopAtFirstFailure_boxed_5974_; uint8_t v_compress_boxed_5975_; lean_object* v_res_5976_; 
v_isRec_boxed_5973_ = lean_unbox(v_isRec_5956_);
v_stopAtFirstFailure_boxed_5974_ = lean_unbox(v_stopAtFirstFailure_5957_);
v_compress_boxed_5975_ = lean_unbox(v_compress_5958_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitCore(v_c_5954_, v_numCases_5955_, v_isRec_boxed_5973_, v_stopAtFirstFailure_boxed_5974_, v_compress_boxed_5975_, v_candidates_x3f_5959_, v_goal_5960_, v_x_5961_, v_kp_5962_, v_a_5963_, v_a_5964_, v_a_5965_, v_a_5966_, v_a_5967_, v_a_5968_, v_a_5969_, v_a_5970_, v_a_5971_);
v_res_5976_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_5976_, 0, _res.v0);
}
lean_dec(v_a_5971_);
lean_dec_ref(v_a_5970_);
lean_dec(v_a_5969_);
lean_dec_ref(v_a_5968_);
lean_dec(v_a_5967_);
lean_dec_ref(v_a_5966_);
lean_dec(v_a_5965_);
lean_dec_ref(v_a_5964_);
lean_dec(v_a_5963_);
lean_dec_ref(v_x_5961_);
return v_res_5976_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3(lean_object* v_kp_5977_, lean_object* v_a_5978_, lean_object* v_goal_5979_, lean_object* v___x_5980_, lean_object* v_snd_5981_, lean_object* v___x_5982_, uint8_t v_stopAtFirstFailure_5983_, lean_object* v___x_5984_, lean_object* v_as_5985_, lean_object* v_as_x27_5986_, lean_object* v_b_5987_, lean_object* v_a_5988_, lean_object* v___y_5989_, lean_object* v___y_5990_, lean_object* v___y_5991_, lean_object* v___y_5992_, lean_object* v___y_5993_, lean_object* v___y_5994_, lean_object* v___y_5995_, lean_object* v___y_5996_, lean_object* v___y_5997_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___redArg(v_kp_5977_, v_a_5978_, v_goal_5979_, v___x_5980_, v_snd_5981_, v___x_5982_, v_stopAtFirstFailure_5983_, v___x_5984_, v_as_x27_5986_, v_b_5987_, v___y_5989_, v___y_5990_, v___y_5991_, v___y_5992_, v___y_5993_, v___y_5994_, v___y_5995_, v___y_5996_, v___y_5997_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3___boxed(lean_object** _args){
lean_object* v_kp_6001_ = _args[0];
lean_object* v_a_6002_ = _args[1];
lean_object* v_goal_6003_ = _args[2];
lean_object* v___x_6004_ = _args[3];
lean_object* v_snd_6005_ = _args[4];
lean_object* v___x_6006_ = _args[5];
lean_object* v_stopAtFirstFailure_6007_ = _args[6];
lean_object* v___x_6008_ = _args[7];
lean_object* v_as_6009_ = _args[8];
lean_object* v_as_x27_6010_ = _args[9];
lean_object* v_b_6011_ = _args[10];
lean_object* v_a_6012_ = _args[11];
lean_object* v___y_6013_ = _args[12];
lean_object* v___y_6014_ = _args[13];
lean_object* v___y_6015_ = _args[14];
lean_object* v___y_6016_ = _args[15];
lean_object* v___y_6017_ = _args[16];
lean_object* v___y_6018_ = _args[17];
lean_object* v___y_6019_ = _args[18];
lean_object* v___y_6020_ = _args[19];
lean_object* v___y_6021_ = _args[20];
lean_object* v___y_6022_ = _args[21];
_start:
{
uint8_t v_stopAtFirstFailure_boxed_6023_; lean_object* v_res_6024_; 
v_stopAtFirstFailure_boxed_6023_ = lean_unbox(v_stopAtFirstFailure_6007_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Meta_Grind_Action_splitCore_spec__3(v_kp_6001_, v_a_6002_, v_goal_6003_, v___x_6004_, v_snd_6005_, v___x_6006_, v_stopAtFirstFailure_boxed_6023_, v___x_6008_, v_as_6009_, v_as_x27_6010_, v_b_6011_, v_a_6012_, v___y_6013_, v___y_6014_, v___y_6015_, v___y_6016_, v___y_6017_, v___y_6018_, v___y_6019_, v___y_6020_, v___y_6021_);
v_res_6024_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6024_, 0, _res.v0);
}
lean_dec(v___y_6021_);
lean_dec_ref(v___y_6020_);
lean_dec(v___y_6019_);
lean_dec_ref(v___y_6018_);
lean_dec(v___y_6017_);
lean_dec_ref(v___y_6016_);
lean_dec(v___y_6015_);
lean_dec_ref(v___y_6014_);
lean_dec(v___y_6013_);
lean_dec(v_as_x27_6010_);
lean_dec(v_as_6009_);
lean_dec_ref(v___x_6008_);
lean_dec(v___x_6004_);
return v_res_6024_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4(lean_object* v_mvarId_6025_, lean_object* v_val_6026_, lean_object* v___y_6027_, lean_object* v___y_6028_, lean_object* v___y_6029_, lean_object* v___y_6030_, lean_object* v___y_6031_, lean_object* v___y_6032_, lean_object* v___y_6033_, lean_object* v___y_6034_, lean_object* v___y_6035_){
_start:
{
return l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___redArg(v_mvarId_6025_, v_val_6026_, v___y_6033_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4___boxed(lean_object* v_mvarId_6039_, lean_object* v_val_6040_, lean_object* v___y_6041_, lean_object* v___y_6042_, lean_object* v___y_6043_, lean_object* v___y_6044_, lean_object* v___y_6045_, lean_object* v___y_6046_, lean_object* v___y_6047_, lean_object* v___y_6048_, lean_object* v___y_6049_, lean_object* v___y_6050_){
_start:
{
lean_object* v_res_6051_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4(v_mvarId_6039_, v_val_6040_, v___y_6041_, v___y_6042_, v___y_6043_, v___y_6044_, v___y_6045_, v___y_6046_, v___y_6047_, v___y_6048_, v___y_6049_);
v_res_6051_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6051_, 0, _res.v0);
}
lean_dec(v___y_6049_);
lean_dec_ref(v___y_6048_);
lean_dec(v___y_6047_);
lean_dec_ref(v___y_6046_);
lean_dec(v___y_6045_);
lean_dec_ref(v___y_6044_);
lean_dec(v___y_6043_);
lean_dec_ref(v___y_6042_);
lean_dec(v___y_6041_);
return v_res_6051_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4(lean_object* v_00_u03b2_6052_, lean_object* v_x_6053_, lean_object* v_x_6054_, lean_object* v_x_6055_){
_start:
{
lean_object* v___x_6056_; 
v___x_6056_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4___redArg(v_x_6053_, v_x_6054_, v_x_6055_);
return v___x_6056_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5(lean_object* v_00_u03b2_6057_, lean_object* v_x_6058_, size_t v_x_6059_, size_t v_x_6060_, lean_object* v_x_6061_, lean_object* v_x_6062_){
_start:
{
lean_object* v___x_6063_; 
v___x_6063_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___redArg(v_x_6058_, v_x_6059_, v_x_6060_, v_x_6061_, v_x_6062_);
return v___x_6063_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5___boxed(lean_object* v_00_u03b2_6064_, lean_object* v_x_6065_, lean_object* v_x_6066_, lean_object* v_x_6067_, lean_object* v_x_6068_, lean_object* v_x_6069_){
_start:
{
size_t v_x_112937__boxed_6070_; size_t v_x_112938__boxed_6071_; lean_object* v_res_6072_; 
v_x_112937__boxed_6070_ = lean_unbox_usize(v_x_6066_);
lean_dec(v_x_6066_);
v_x_112938__boxed_6071_ = lean_unbox_usize(v_x_6067_);
lean_dec(v_x_6067_);
v_res_6072_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5(v_00_u03b2_6064_, v_x_6065_, v_x_112937__boxed_6070_, v_x_112938__boxed_6071_, v_x_6068_, v_x_6069_);
return v_res_6072_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6(lean_object* v_00_u03b2_6073_, lean_object* v_n_6074_, lean_object* v_k_6075_, lean_object* v_v_6076_){
_start:
{
lean_object* v___x_6077_; 
v___x_6077_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6___redArg(v_n_6074_, v_k_6075_, v_v_6076_);
return v___x_6077_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7(lean_object* v_00_u03b2_6078_, size_t v_depth_6079_, lean_object* v_keys_6080_, lean_object* v_vals_6081_, lean_object* v_heq_6082_, lean_object* v_i_6083_, lean_object* v_entries_6084_){
_start:
{
lean_object* v___x_6085_; 
v___x_6085_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___redArg(v_depth_6079_, v_keys_6080_, v_vals_6081_, v_i_6083_, v_entries_6084_);
return v___x_6085_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7___boxed(lean_object* v_00_u03b2_6086_, lean_object* v_depth_6087_, lean_object* v_keys_6088_, lean_object* v_vals_6089_, lean_object* v_heq_6090_, lean_object* v_i_6091_, lean_object* v_entries_6092_){
_start:
{
size_t v_depth_boxed_6093_; lean_object* v_res_6094_; 
v_depth_boxed_6093_ = lean_unbox_usize(v_depth_6087_);
lean_dec(v_depth_6087_);
v_res_6094_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__7(v_00_u03b2_6086_, v_depth_boxed_6093_, v_keys_6088_, v_vals_6089_, v_heq_6090_, v_i_6091_, v_entries_6092_);
lean_dec_ref(v_vals_6089_);
lean_dec_ref(v_keys_6088_);
return v_res_6094_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6_spec__7(lean_object* v_00_u03b2_6095_, lean_object* v_x_6096_, lean_object* v_x_6097_, lean_object* v_x_6098_, lean_object* v_x_6099_){
_start:
{
lean_object* v___x_6100_; 
v___x_6100_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00Lean_Meta_Grind_Action_splitCore_spec__4_spec__4_spec__5_spec__6_spec__7___redArg(v_x_6096_, v_x_6097_, v_x_6098_, v_x_6099_);
return v___x_6100_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitNext___lam__0(lean_object* v___y_6101_, lean_object* v___y_6102_, lean_object* v___y_6103_, lean_object* v___y_6104_, lean_object* v___y_6105_, lean_object* v___y_6106_, lean_object* v___y_6107_, lean_object* v___y_6108_, lean_object* v___y_6109_, lean_object* v___y_6110_, lean_object* v___y_6111_, lean_object* v___y_6112_){
_start:
{
return l_Lean_Meta_Grind_Action_assertAll___redArg(v___y_6101_, v___y_6103_, v___y_6104_, v___y_6105_, v___y_6106_, v___y_6107_, v___y_6108_, v___y_6109_, v___y_6110_, v___y_6111_, v___y_6112_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitNext___lam__0___boxed(lean_object* v___y_6116_, lean_object* v___y_6117_, lean_object* v___y_6118_, lean_object* v___y_6119_, lean_object* v___y_6120_, lean_object* v___y_6121_, lean_object* v___y_6122_, lean_object* v___y_6123_, lean_object* v___y_6124_, lean_object* v___y_6125_, lean_object* v___y_6126_, lean_object* v___y_6127_, lean_object* v___y_6128_){
_start:
{
lean_object* v_res_6129_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitNext___lam__0(v___y_6116_, v___y_6117_, v___y_6118_, v___y_6119_, v___y_6120_, v___y_6121_, v___y_6122_, v___y_6123_, v___y_6124_, v___y_6125_, v___y_6126_, v___y_6127_);
v_res_6129_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6129_, 0, _res.v0);
}
lean_dec(v___y_6127_);
lean_dec_ref(v___y_6126_);
lean_dec(v___y_6125_);
lean_dec_ref(v___y_6124_);
lean_dec(v___y_6123_);
lean_dec_ref(v___y_6122_);
lean_dec(v___y_6121_);
lean_dec_ref(v___y_6120_);
lean_dec(v___y_6119_);
lean_dec_ref(v___y_6117_);
return v_res_6129_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitNext___lam__1(lean_object* v_goal_6130_, lean_object* v___y_6131_, lean_object* v___y_6132_, lean_object* v___y_6133_, lean_object* v___y_6134_, lean_object* v___y_6135_, lean_object* v___y_6136_, lean_object* v___y_6137_, lean_object* v___y_6138_, lean_object* v___y_6139_){
_start:
{
lean_object* v___x_6141_; lean_object* v___y_6142_; uint8_t v___y_6143_; 
v___x_6141_ = lean_st_mk_ref(v_goal_6130_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_selectNextSplit_x3f(v___x_6141_, v___y_6131_, v___y_6132_, v___y_6133_, v___y_6134_, v___y_6135_, v___y_6136_, v___y_6137_, v___y_6138_, v___y_6139_);
v___y_6142_ = _res.v0;
v___y_6143_ = _res.v1;
}
if (v___y_6143_ == 0)
{
lean_object* v___x_6144_; lean_object* v___x_6145_; uint8_t v_tag_6146_; 
v___x_6144_ = lean_st_ref_get(v___x_6141_);
lean_dec(v___x_6141_);
v___x_6145_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_6145_, 0, v___y_6142_);
lean_ctor_set(v___x_6145_, 1, v___x_6144_);
v_tag_6146_ = 0;
struct lean_results_1 _res = {v___x_6145_, v_tag_6146_};
return _res;
}
else
{
uint8_t v_tag_6147_; 
lean_dec(v___x_6141_);
v_tag_6147_ = 1;
struct lean_results_1 _res = {v___y_6142_, v_tag_6147_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitNext___lam__1___boxed(lean_object* v_goal_6148_, lean_object* v___y_6149_, lean_object* v___y_6150_, lean_object* v___y_6151_, lean_object* v___y_6152_, lean_object* v___y_6153_, lean_object* v___y_6154_, lean_object* v___y_6155_, lean_object* v___y_6156_, lean_object* v___y_6157_, lean_object* v___y_6158_){
_start:
{
lean_object* v_res_6159_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitNext___lam__1(v_goal_6148_, v___y_6149_, v___y_6150_, v___y_6151_, v___y_6152_, v___y_6153_, v___y_6154_, v___y_6155_, v___y_6156_, v___y_6157_);
v_res_6159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6159_, 0, _res.v0);
}
lean_dec(v___y_6157_);
lean_dec_ref(v___y_6156_);
lean_dec(v___y_6155_);
lean_dec_ref(v___y_6154_);
lean_dec(v___y_6153_);
lean_dec_ref(v___y_6152_);
lean_dec(v___y_6151_);
lean_dec_ref(v___y_6150_);
lean_dec(v___y_6149_);
return v_res_6159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitNext___lam__2(lean_object* v___y_6160_, lean_object* v___f_6161_, lean_object* v___y_6162_, lean_object* v___y_6163_, lean_object* v___y_6164_, lean_object* v___y_6165_, lean_object* v___y_6166_, lean_object* v___y_6167_, lean_object* v___y_6168_, lean_object* v___y_6169_, lean_object* v___y_6170_, lean_object* v___y_6171_, lean_object* v___y_6172_, lean_object* v___y_6173_){
_start:
{
lean_object* v___x_6175_; 
v___x_6175_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_intros___boxed), 14, 1);
lean_closure_set(v___x_6175_, 0, v___y_6160_);
return l_Lean_Meta_Grind_Action_andThen(v___x_6175_, v___f_6161_, v___y_6162_, v___y_6163_, v___y_6164_, v___y_6165_, v___y_6166_, v___y_6167_, v___y_6168_, v___y_6169_, v___y_6170_, v___y_6171_, v___y_6172_, v___y_6173_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitNext___lam__2___boxed(lean_object* v___y_6178_, lean_object* v___f_6179_, lean_object* v___y_6180_, lean_object* v___y_6181_, lean_object* v___y_6182_, lean_object* v___y_6183_, lean_object* v___y_6184_, lean_object* v___y_6185_, lean_object* v___y_6186_, lean_object* v___y_6187_, lean_object* v___y_6188_, lean_object* v___y_6189_, lean_object* v___y_6190_, lean_object* v___y_6191_, lean_object* v___y_6192_){
_start:
{
lean_object* v_res_6193_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitNext___lam__2(v___y_6178_, v___f_6179_, v___y_6180_, v___y_6181_, v___y_6182_, v___y_6183_, v___y_6184_, v___y_6185_, v___y_6186_, v___y_6187_, v___y_6188_, v___y_6189_, v___y_6190_, v___y_6191_);
v_res_6193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6193_, 0, _res.v0);
}
lean_dec(v___y_6191_);
lean_dec_ref(v___y_6190_);
lean_dec(v___y_6189_);
lean_dec_ref(v___y_6188_);
lean_dec(v___y_6187_);
lean_dec_ref(v___y_6186_);
lean_dec(v___y_6185_);
lean_dec_ref(v___y_6184_);
lean_dec(v___y_6183_);
return v_res_6193_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_splitNext(uint8_t v_stopAtFirstFailure_6195_, uint8_t v_compress_6196_, lean_object* v_goal_6197_, lean_object* v_kna_6198_, lean_object* v_kp_6199_, lean_object* v_a_6200_, lean_object* v_a_6201_, lean_object* v_a_6202_, lean_object* v_a_6203_, lean_object* v_a_6204_, lean_object* v_a_6205_, lean_object* v_a_6206_, lean_object* v_a_6207_, lean_object* v_a_6208_){
_start:
{
lean_object* v_toGoalState_6210_; lean_object* v_split_6211_; lean_object* v_mvarId_6212_; lean_object* v_candidates_6213_; lean_object* v___f_6214_; lean_object* v___f_6215_; lean_object* v___y_6216_; uint8_t v___y_6217_; 
v_toGoalState_6210_ = lean_ctor_get(v_goal_6197_, 0);
v_split_6211_ = lean_ctor_get(v_toGoalState_6210_, 16);
v_mvarId_6212_ = lean_ctor_get(v_goal_6197_, 1);
lean_inc(v_mvarId_6212_);
v_candidates_6213_ = lean_ctor_get(v_split_6211_, 0);
lean_inc(v_candidates_6213_);
v___f_6214_ = ((lean_object*)(l_Lean_Meta_Grind_Action_splitNext___closed__0));
v___f_6215_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_splitNext___lam__1___boxed), 11, 1);
lean_closure_set(v___f_6215_, 0, v_goal_6197_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Split_0__Lean_Meta_Grind_Action_getFalseProof_x3f_spec__0___redArg(v_mvarId_6212_, v___f_6215_, v_a_6200_, v_a_6201_, v_a_6202_, v_a_6203_, v_a_6204_, v_a_6205_, v_a_6206_, v_a_6207_, v_a_6208_);
v___y_6216_ = _res.v0;
v___y_6217_ = _res.v1;
}
if (v___y_6217_ == 0)
{
lean_object* v_fst_6218_; 
v_fst_6218_ = lean_ctor_get(v___y_6216_, 0);
if (lean_obj_tag(v_fst_6218_) == 1)
{
lean_object* v_snd_6219_; lean_object* v_c_6220_; lean_object* v_numCases_6221_; uint8_t v_isRec_6222_; lean_object* v___y_6224_; lean_object* v___x_6233_; lean_object* v___x_6234_; lean_object* v___x_6235_; uint8_t v___x_6238_; 
lean_inc_ref(v_fst_6218_);
v_snd_6219_ = lean_ctor_get(v___y_6216_, 1);
lean_inc(v_snd_6219_);
lean_dec(v___y_6216_);
v_c_6220_ = lean_ctor_get(v_fst_6218_, 0);
lean_inc_ref(v_c_6220_);
v_numCases_6221_ = lean_ctor_get(v_fst_6218_, 1);
lean_inc(v_numCases_6221_);
v_isRec_6222_ = lean_ctor_get_uint8(v_fst_6218_, sizeof(void*)*2);
lean_dec_ref_known(v_fst_6218_, 2);
v___x_6233_ = l_Lean_Meta_Grind_SplitInfo_getExpr(v_c_6220_);
v___x_6234_ = l_Lean_Meta_Grind_Goal_getGeneration(v_snd_6219_, v___x_6233_);
lean_dec_ref(v___x_6233_);
v___x_6235_ = lean_unsigned_to_nat(1u);
v___x_6238_ = lean_nat_dec_lt(v___x_6235_, v_numCases_6221_);
if (v___x_6238_ == 0)
{
if (v_isRec_6222_ == 0)
{
v___y_6224_ = v___x_6234_;
goto v___jp_6223_;
}
else
{
goto v___jp_6236_;
}
}
else
{
goto v___jp_6236_;
}
v___jp_6223_:
{
lean_object* v___f_6225_; lean_object* v___x_6226_; lean_object* v___x_6227_; lean_object* v___x_6228_; lean_object* v___x_6229_; lean_object* v___x_6230_; 
v___f_6225_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_splitNext___lam__2___boxed), 15, 2);
lean_closure_set(v___f_6225_, 0, v___y_6224_);
lean_closure_set(v___f_6225_, 1, v___f_6214_);
v___x_6226_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_6226_, 0, v_candidates_6213_);
v___x_6227_ = lean_box(v_isRec_6222_);
v___x_6228_ = lean_box(v_stopAtFirstFailure_6195_);
v___x_6229_ = lean_box(v_compress_6196_);
v___x_6230_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_splitCore___boxed), 19, 6);
lean_closure_set(v___x_6230_, 0, v_c_6220_);
lean_closure_set(v___x_6230_, 1, v_numCases_6221_);
lean_closure_set(v___x_6230_, 2, v___x_6227_);
lean_closure_set(v___x_6230_, 3, v___x_6228_);
lean_closure_set(v___x_6230_, 4, v___x_6229_);
lean_closure_set(v___x_6230_, 5, v___x_6226_);
return l_Lean_Meta_Grind_Action_andThen(v___x_6230_, v___f_6225_, v_snd_6219_, v_kna_6198_, v_kp_6199_, v_a_6200_, v_a_6201_, v_a_6202_, v_a_6203_, v_a_6204_, v_a_6205_, v_a_6206_, v_a_6207_, v_a_6208_);
}
v___jp_6236_:
{
lean_object* v___x_6237_; 
v___x_6237_ = lean_nat_add(v___x_6234_, v___x_6235_);
lean_dec(v___x_6234_);
v___y_6224_ = v___x_6237_;
goto v___jp_6223_;
}
}
else
{
lean_object* v_snd_6239_; lean_object* v___x_6240_; 
lean_dec(v_candidates_6213_);
lean_dec_ref(v_kp_6199_);
v_snd_6239_ = lean_ctor_get(v___y_6216_, 1);
lean_inc(v_snd_6239_);
lean_dec(v___y_6216_);
lean_inc(v_a_6208_);
lean_inc_ref(v_a_6207_);
lean_inc(v_a_6206_);
lean_inc_ref(v_a_6205_);
lean_inc(v_a_6204_);
lean_inc_ref(v_a_6203_);
lean_inc(v_a_6202_);
lean_inc_ref(v_a_6201_);
lean_inc(v_a_6200_);
v___x_6240_ = lean_apply_11(v_kna_6198_, v_snd_6239_, v_a_6200_, v_a_6201_, v_a_6202_, v_a_6203_, v_a_6204_, v_a_6205_, v_a_6206_, v_a_6207_, v_a_6208_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_6240_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_6240_);
lean_dec_ref(v___x_6240_);
return _res;
}
}
else
{
uint8_t v_tag_6241_; 
lean_dec(v_candidates_6213_);
lean_dec_ref(v_kp_6199_);
lean_dec_ref(v_kna_6198_);
v_tag_6241_ = 1;
struct lean_results_1 _res = {v___y_6216_, v_tag_6241_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_splitNext___boxed(lean_object* v_stopAtFirstFailure_6242_, lean_object* v_compress_6243_, lean_object* v_goal_6244_, lean_object* v_kna_6245_, lean_object* v_kp_6246_, lean_object* v_a_6247_, lean_object* v_a_6248_, lean_object* v_a_6249_, lean_object* v_a_6250_, lean_object* v_a_6251_, lean_object* v_a_6252_, lean_object* v_a_6253_, lean_object* v_a_6254_, lean_object* v_a_6255_, lean_object* v_a_6256_){
_start:
{
uint8_t v_stopAtFirstFailure_boxed_6257_; uint8_t v_compress_boxed_6258_; lean_object* v_res_6259_; 
v_stopAtFirstFailure_boxed_6257_ = lean_unbox(v_stopAtFirstFailure_6242_);
v_compress_boxed_6258_ = lean_unbox(v_compress_6243_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_splitNext(v_stopAtFirstFailure_boxed_6257_, v_compress_boxed_6258_, v_goal_6244_, v_kna_6245_, v_kp_6246_, v_a_6247_, v_a_6248_, v_a_6249_, v_a_6250_, v_a_6251_, v_a_6252_, v_a_6253_, v_a_6254_, v_a_6255_);
v_res_6259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_6259_, 0, _res.v0);
}
lean_dec(v_a_6255_);
lean_dec_ref(v_a_6254_);
lean_dec(v_a_6253_);
lean_dec_ref(v_a_6252_);
lean_dec(v_a_6251_);
lean_dec_ref(v_a_6250_);
lean_dec(v_a_6249_);
lean_dec_ref(v_a_6248_);
lean_dec(v_a_6247_);
return v_res_6259_;
}
}
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Action(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Intro(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_CasesMatch(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Internalize(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Init_Omega(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Split(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Meta_Tactic_Grind_Action(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_CasesMatch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_instInhabitedSplitStatus_default = _init_l_Lean_Meta_Grind_instInhabitedSplitStatus_default();
lean_mark_persistent(l_Lean_Meta_Grind_instInhabitedSplitStatus_default);
l_Lean_Meta_Grind_instInhabitedSplitStatus = _init_l_Lean_Meta_Grind_instInhabitedSplitStatus();
lean_mark_persistent(l_Lean_Meta_Grind_instInhabitedSplitStatus);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Split(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Meta_Tactic_Grind_Action(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Intro(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_CasesMatch(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Internalize(uint8_t builtin);
lean_object* initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
lean_object* initialize_Init_Omega(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Split(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Meta_Tactic_Grind_Action(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_CasesMatch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Internalize(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Omega(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Split(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Split(builtin);
}
#ifdef __cplusplus
}
#endif
