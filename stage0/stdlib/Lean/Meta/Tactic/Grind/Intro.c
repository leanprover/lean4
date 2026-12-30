// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.Intro
// Imports: public import Init.Grind.Lemmas public import Lean.Meta.Tactic.Grind.Action import Lean.Meta.Tactic.Apply import Lean.Meta.Tactic.Grind.Util import Lean.Meta.Tactic.Grind.CasesMatch import Lean.Meta.Tactic.Grind.Injection import Lean.Meta.Tactic.Grind.Core import Lean.Meta.Tactic.Grind.Simp import Lean.Meta.Tactic.Grind.MarkAccessible import Lean.Meta.Tactic.Grind.Anchor import Lean.Meta.Tactic.Grind.Relevance import Init.Data.List.MapIdx import Init.Grind.Util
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Std_Queue_dequeue_x3f___redArg(lean_object*);
lean_object* lean_st_mk_ref(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_Grind_registerRelevantFact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_preprocess(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Simp_Result_getProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_add(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_st_ref_get(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEagerSplit___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_Core_mkFreshUserName(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_assert(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_getAnchor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Goal_setIntroBase(lean_object*, uint64_t);
struct lean_results_1 l_Lean_Meta_Grind_Action_group___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isForall(lean_object*);
uint8_t l_Lean_Expr_isLet(lean_object*);
struct lean_results_1 l_Lean_MVarId_byContra_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isFalse(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getConfig___redArg(lean_object*);
lean_object* lean_st_ref_take(lean_object*);
size_t lean_uint64_to_usize(uint64_t);
size_t lean_usize_land(size_t, size_t);
lean_object* lean_usize_to_nat(size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_ensure_exclusive_array(lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_fset_exclusive_no_dec(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_fset(lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_PersistentHashMap_mkCollisionNode___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_usize_shift_right(size_t, size_t);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_usize_dec_le(size_t, size_t);
lean_object* l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(lean_object*);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
size_t lean_usize_sub(size_t, size_t);
size_t lean_usize_mul(size_t, size_t);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_isProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_string_utf8_next_fast(lean_object*, lean_object*);
uint8_t l_String_Slice_isNat(lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* lean_string_utf8_extract_fast(lean_object*, lean_object*, lean_object*);
uint32_t lean_string_utf8_get_fast(lean_object*, lean_object*);
uint8_t lean_uint32_dec_eq(uint32_t, uint32_t);
lean_object* l_Lean_Meta_Grind_getOriginalName_x3f(lean_object*);
uint8_t l_Lean_Name_hasMacroScopes(lean_object*);
lean_object* l_Lean_Name_eraseMacroScopes(lean_object*);
struct lean_results_1 l_Lean_MVarId_intro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerFVarAnchor___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
struct lean_results_1 l_Lean_FVarId_getDecl___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalDecl_type(lean_object*);
lean_object* l_Lean_LocalDecl_value(lean_object*, uint8_t);
uint8_t l_Lean_Meta_Grind_isMatchCondCandidate(lean_object*);
uint8_t l_Lean_Expr_isBVar(lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
uint8_t l_Lean_Expr_isTrue(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isInterpreted(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
lean_object* l_Lean_Expr_consumeMData(lean_object*);
uint8_t l_Lean_Expr_isRawNatLit(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_canon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_markAsPreMatchCond(lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addNewEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_expandLet(lean_object*, lean_object*, uint8_t);
struct lean_results_1 l_Lean_MVarId_getTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint64_t l_Lean_instHashableMVarId_hash(lean_object*);
uint8_t l_Lean_instBEqMVarId_beq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_mvarId_x21(lean_object*);
lean_object* l_Lean_Expr_bindingDomain_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_checkIrrelevant_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_skipFact___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingBody_x21(lean_object*);
lean_object* l_Lean_Name_num___override(lean_object*, lean_object*);
lean_object* l_Lean_Expr_bindingName_x21(lean_object*);
uint8_t l_Lean_Expr_bindingInfo_x21(lean_object*);
lean_object* l_Lean_LocalContext_mkLocalDecl(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVarAt(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isArrow(lean_object*);
lean_object* lean_expr_instantiate1(lean_object*, lean_object*);
lean_object* l_Lean_mkLambda(lean_object*, uint8_t, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isClass_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_exfalso(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_simpCore(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_addHypothesis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_injection_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_markCaseSplitAsResolved(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_cases(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getAnchor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_to_list(lean_object*);
uint64_t lean_uint64_of_nat(lean_object*);
uint64_t lean_uint64_mix_hash(uint64_t, uint64_t);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_saveCases___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Meta_Grind_isBuiltinEagerCases(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_cheapCasesOnly___redArg(lean_object*);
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
lean_object* l_Lean_InductiveVal_numCtors(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Action_loop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_andThen(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_Grind_Action_ungroup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_Action_loop___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_getDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_LocalContext_lastDecl(lean_object*);
extern lean_object* l_Lean_Meta_Grind_instInhabitedGoal_default;
struct lean_results_1 l_Lean_Meta_Grind_Solvers_mkActionCore();
lean_object* lean_obj_tag_nat(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorIdx___impl(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorIdx___impl___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_done_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_done_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newHyp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newHyp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newDepHyp_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newDepHyp_elim(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newLocal_elim___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newLocal_elim(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Meta_Grind_instInhabitedIntroResult_default___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_instInhabitedIntroResult_default___closed__0;
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_instInhabitedIntroResult_default;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_instInhabitedIntroResult;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "alreadyNorm"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(243, 221, 60, 184, 251, 204, 208, 244)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Int8"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__0_value),LEAN_SCALAR_PTR_LITERAL(17, 171, 155, 218, 43, 77, 1, 67)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int16"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__2_value),LEAN_SCALAR_PTR_LITERAL(61, 121, 89, 120, 57, 100, 28, 22)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int32"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__4_value),LEAN_SCALAR_PTR_LITERAL(202, 24, 245, 188, 10, 96, 206, 241)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__5_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Int64"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__6 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__6_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__6_value),LEAN_SCALAR_PTR_LITERAL(67, 100, 38, 50, 157, 43, 83, 90)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__7 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__7_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___boxed(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "Neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "neg"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__2_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__0_value),LEAN_SCALAR_PTR_LITERAL(94, 4, 109, 108, 64, 81, 153, 133)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__2_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__1_value),LEAN_SCALAR_PTR_LITERAL(105, 26, 70, 221, 245, 238, 127, 238)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "OfNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__3_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "ofNat"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__4_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 241, 166, 108, 243, 216, 193, 244)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__4_value),LEAN_SCALAR_PTR_LITERAL(2, 108, 58, 34, 100, 49, 50, 216)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__5 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__5_value;
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPatternLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPatternLitValue___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg___closed__0_value;
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__2_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "HAdd"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__1_value),LEAN_SCALAR_PTR_LITERAL(221, 239, 47, 196, 170, 166, 59, 144)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__2_value),LEAN_SCALAR_PTR_LITERAL(134, 172, 115, 219, 189, 252, 56, 148)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_preprocessHypothesis(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_preprocessHypothesis___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "h"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__2_value),LEAN_SCALAR_PTR_LITERAL(176, 181, 207, 77, 197, 87, 68, 121)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___redArg(lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0;
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___redArg(lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___redArg___boxed(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "a"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__0_value),LEAN_SCALAR_PTR_LITERAL(247, 80, 99, 121, 74, 33, 203, 108)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5(lean_object*, lean_object*, size_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "`grind` internal error, binder expected"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg(lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___redArg(size_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "intro_with_eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__0_value),LEAN_SCALAR_PTR_LITERAL(193, 88, 152, 82, 213, 6, 119, 183)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "intro_with_eq'"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__1_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__0_value),LEAN_SCALAR_PTR_LITERAL(152, 115, 213, 198, 106, 77, 45, 3)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__2(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "mpr_prop"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__0_value),LEAN_SCALAR_PTR_LITERAL(169, 177, 76, 157, 211, 15, 217, 219)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__1_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__2;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3(lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7(lean_object*, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__7(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_applyInjection_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_applyInjection_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_lastDecl_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_lastDecl_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__0(lean_object*, uint8_t, uint64_t, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__0_value),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__0_value)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intro___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intro___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intro___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intro___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Meta_Grind_Action_intro___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Meta_Grind_Action_intro___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_intro___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intro(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intro___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_hugeNumber;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intros___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intros___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intros___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intros___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Action_intros___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_intros___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Action_intros___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Action_intros___closed__0_value;
static const lean_closure_object l_Lean_Meta_Grind_Action_intros___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Action_ungroup___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Action_intros___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_Action_intros___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intros(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intros___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mp"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__0_value),LEAN_SCALAR_PTR_LITERAL(183, 66, 254, 161, 210, 133, 94, 78)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__1_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__3;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_assertNext(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_assertNext___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_assertAll___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_assertAll___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_assertAll(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_assertAll___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Solvers_mkAction___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Solvers_mkAction___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Solvers_mkAction___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Solvers_mkAction___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_Solvers_mkAction___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_Solvers_mkAction___lam__0___boxed, .m_arity = 13, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Meta_Grind_Solvers_mkAction___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_Solvers_mkAction___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Solvers_mkAction();
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Solvers_mkAction___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorIdx___impl(lean_object* v_x_1_){
_start:
{
lean_object* v___x_2_; 
v___x_2_ = lean_obj_tag_nat(v_x_1_);
return v___x_2_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorIdx___impl___boxed(lean_object* v_x_3_){
_start:
{
lean_object* v_res_4_; 
v_res_4_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorIdx___impl(v_x_3_);
lean_dec_ref(v_x_3_);
return v_res_4_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(lean_object* v_t_5_, lean_object* v_k_6_){
_start:
{
switch(lean_ptr_tag(v_t_5_))
{
case 1:
{
lean_object* v_fvarId_7_; lean_object* v_goal_8_; lean_object* v___x_9_; 
v_fvarId_7_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_fvarId_7_);
v_goal_8_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_goal_8_);
lean_dec_ref_known(v_t_5_, 2);
v___x_9_ = lean_apply_2(v_k_6_, v_fvarId_7_, v_goal_8_);
return v___x_9_;
}
case 3:
{
lean_object* v_fvarId_10_; lean_object* v_goal_11_; lean_object* v___x_12_; 
v_fvarId_10_ = lean_ctor_get(v_t_5_, 0);
lean_inc(v_fvarId_10_);
v_goal_11_ = lean_ctor_get(v_t_5_, 1);
lean_inc_ref(v_goal_11_);
lean_dec_ref_known(v_t_5_, 2);
v___x_12_ = lean_apply_2(v_k_6_, v_fvarId_10_, v_goal_11_);
return v___x_12_;
}
default: 
{
lean_object* v_goal_13_; lean_object* v___x_14_; 
v_goal_13_ = lean_ctor_get(v_t_5_, 0);
lean_inc_ref(v_goal_13_);
lean_dec_ref(v_t_5_);
v___x_14_ = lean_apply_1(v_k_6_, v_goal_13_);
return v___x_14_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim(lean_object* v_motive_15_, lean_object* v_ctorIdx_16_, lean_object* v_t_17_, lean_object* v_h_18_, lean_object* v_k_19_){
_start:
{
lean_object* v___x_20_; 
v___x_20_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_17_, v_k_19_);
return v___x_20_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___boxed(lean_object* v_motive_21_, lean_object* v_ctorIdx_22_, lean_object* v_t_23_, lean_object* v_h_24_, lean_object* v_k_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim(v_motive_21_, v_ctorIdx_22_, v_t_23_, v_h_24_, v_k_25_);
lean_dec(v_ctorIdx_22_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_done_elim___redArg(lean_object* v_t_27_, lean_object* v_done_28_){
_start:
{
lean_object* v___x_29_; 
v___x_29_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_27_, v_done_28_);
return v___x_29_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_done_elim(lean_object* v_motive_30_, lean_object* v_t_31_, lean_object* v_h_32_, lean_object* v_done_33_){
_start:
{
lean_object* v___x_34_; 
v___x_34_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_31_, v_done_33_);
return v___x_34_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newHyp_elim___redArg(lean_object* v_t_35_, lean_object* v_newHyp_36_){
_start:
{
lean_object* v___x_37_; 
v___x_37_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_35_, v_newHyp_36_);
return v___x_37_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newHyp_elim(lean_object* v_motive_38_, lean_object* v_t_39_, lean_object* v_h_40_, lean_object* v_newHyp_41_){
_start:
{
lean_object* v___x_42_; 
v___x_42_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_39_, v_newHyp_41_);
return v___x_42_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newDepHyp_elim___redArg(lean_object* v_t_43_, lean_object* v_newDepHyp_44_){
_start:
{
lean_object* v___x_45_; 
v___x_45_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_43_, v_newDepHyp_44_);
return v___x_45_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newDepHyp_elim(lean_object* v_motive_46_, lean_object* v_t_47_, lean_object* v_h_48_, lean_object* v_newDepHyp_49_){
_start:
{
lean_object* v___x_50_; 
v___x_50_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_47_, v_newDepHyp_49_);
return v___x_50_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newLocal_elim___redArg(lean_object* v_t_51_, lean_object* v_newLocal_52_){
_start:
{
lean_object* v___x_53_; 
v___x_53_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_51_, v_newLocal_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_newLocal_elim(lean_object* v_motive_54_, lean_object* v_t_55_, lean_object* v_h_56_, lean_object* v_newLocal_57_){
_start:
{
lean_object* v___x_58_; 
v___x_58_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_IntroResult_ctorElim___redArg(v_t_55_, v_newLocal_57_);
return v___x_58_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedIntroResult_default___closed__0(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; 
v___x_59_ = l_Lean_Meta_Grind_instInhabitedGoal_default;
v___x_60_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_60_, 0, v___x_59_);
return v___x_60_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_instInhabitedIntroResult_default(void){
_start:
{
lean_object* v___x_61_; 
v___x_61_ = lean_obj_once(&l_Lean_Meta_Grind_instInhabitedIntroResult_default___closed__0, &l_Lean_Meta_Grind_instInhabitedIntroResult_default___closed__0_once, _init_l_Lean_Meta_Grind_instInhabitedIntroResult_default___closed__0);
return v___x_61_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_instInhabitedIntroResult(void){
_start:
{
lean_object* v___x_62_; 
v___x_62_ = l_Lean_Meta_Grind_instInhabitedIntroResult_default;
return v___x_62_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f(lean_object* v_e_70_){
_start:
{
lean_object* v___x_71_; uint8_t v___x_72_; 
v___x_71_ = l_Lean_Expr_cleanupAnnotations(v_e_70_);
v___x_72_ = l_Lean_Expr_isApp(v___x_71_);
if (v___x_72_ == 0)
{
lean_object* v___x_73_; 
lean_dec_ref(v___x_71_);
v___x_73_ = lean_box(0);
return v___x_73_;
}
else
{
lean_object* v___x_74_; lean_object* v___x_75_; uint8_t v___x_76_; 
v___x_74_ = l_Lean_Expr_appFnCleanup___redArg(v___x_71_);
v___x_75_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___closed__3));
v___x_76_ = l_Lean_Expr_isConstOf(v___x_74_, v___x_75_);
lean_dec_ref(v___x_74_);
if (v___x_76_ == 0)
{
lean_object* v___x_77_; 
lean_dec_ref(v___x_71_);
v___x_77_ = lean_box(0);
return v___x_77_;
}
else
{
lean_object* v_arg_78_; lean_object* v___x_79_; 
v_arg_78_ = lean_ctor_get(v___x_71_, 1);
lean_inc_ref(v_arg_78_);
lean_dec_ref(v___x_71_);
v___x_79_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_79_, 0, v_arg_78_);
return v___x_79_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f___boxed(lean_object* v_e_80_){
_start:
{
lean_object* v_res_81_; 
v_res_81_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f(v_e_80_);
lean_dec_ref(v_e_80_);
return v_res_81_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType(lean_object* v_type_94_){
_start:
{
lean_object* v_type_95_; lean_object* v___x_96_; uint8_t v___x_97_; 
v_type_95_ = l_Lean_Expr_consumeMData(v_type_94_);
v___x_96_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__1));
v___x_97_ = l_Lean_Expr_isConstOf(v_type_95_, v___x_96_);
if (v___x_97_ == 0)
{
lean_object* v___x_98_; uint8_t v___x_99_; 
v___x_98_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__3));
v___x_99_ = l_Lean_Expr_isConstOf(v_type_95_, v___x_98_);
if (v___x_99_ == 0)
{
lean_object* v___x_100_; uint8_t v___x_101_; 
v___x_100_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__5));
v___x_101_ = l_Lean_Expr_isConstOf(v_type_95_, v___x_100_);
if (v___x_101_ == 0)
{
lean_object* v___x_102_; uint8_t v___x_103_; 
v___x_102_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___closed__7));
v___x_103_ = l_Lean_Expr_isConstOf(v_type_95_, v___x_102_);
lean_dec_ref(v_type_95_);
return v___x_103_;
}
else
{
lean_dec_ref(v_type_95_);
return v___x_101_;
}
}
else
{
lean_dec_ref(v_type_95_);
return v___x_99_;
}
}
else
{
lean_dec_ref(v_type_95_);
return v___x_97_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType___boxed(lean_object* v_type_104_){
_start:
{
uint8_t v_res_105_; lean_object* v_r_106_; 
v_res_105_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType(v_type_104_);
lean_dec_ref(v_type_104_);
v_r_106_ = lean_box(v_res_105_);
return v_r_106_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue(lean_object* v_e_117_){
_start:
{
lean_object* v___x_118_; uint8_t v___x_119_; 
v___x_118_ = l_Lean_Expr_cleanupAnnotations(v_e_117_);
v___x_119_ = l_Lean_Expr_isApp(v___x_118_);
if (v___x_119_ == 0)
{
lean_dec_ref(v___x_118_);
return v___x_119_;
}
else
{
lean_object* v___x_120_; uint8_t v___x_121_; 
v___x_120_ = l_Lean_Expr_appFnCleanup___redArg(v___x_118_);
v___x_121_ = l_Lean_Expr_isApp(v___x_120_);
if (v___x_121_ == 0)
{
lean_dec_ref(v___x_120_);
lean_dec_ref(v___x_118_);
return v___x_121_;
}
else
{
lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_122_ = l_Lean_Expr_appFnCleanup___redArg(v___x_120_);
v___x_123_ = l_Lean_Expr_isApp(v___x_122_);
if (v___x_123_ == 0)
{
lean_dec_ref(v___x_122_);
lean_dec_ref(v___x_120_);
lean_dec_ref(v___x_118_);
return v___x_123_;
}
else
{
lean_object* v_arg_124_; lean_object* v___x_125_; lean_object* v___x_126_; uint8_t v___x_127_; 
v_arg_124_ = lean_ctor_get(v___x_122_, 1);
lean_inc_ref(v_arg_124_);
v___x_125_ = l_Lean_Expr_appFnCleanup___redArg(v___x_122_);
lean_dec_ref(v___x_122_);
v___x_126_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__2));
v___x_127_ = l_Lean_Expr_isConstOf(v___x_125_, v___x_126_);
if (v___x_127_ == 0)
{
lean_object* v___x_128_; uint8_t v___x_129_; 
lean_dec_ref(v___x_118_);
v___x_128_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__5));
v___x_129_ = l_Lean_Expr_isConstOf(v___x_125_, v___x_128_);
lean_dec_ref(v___x_125_);
if (v___x_129_ == 0)
{
lean_dec_ref(v_arg_124_);
lean_dec_ref(v___x_120_);
return v___x_129_;
}
else
{
uint8_t v___x_130_; 
v___x_130_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType(v_arg_124_);
lean_dec_ref(v_arg_124_);
if (v___x_130_ == 0)
{
lean_dec_ref(v___x_120_);
return v___x_130_;
}
else
{
lean_object* v_arg_131_; lean_object* v___x_132_; uint8_t v___x_133_; 
v_arg_131_ = lean_ctor_get(v___x_120_, 1);
lean_inc_ref(v_arg_131_);
lean_dec_ref(v___x_120_);
v___x_132_ = l_Lean_Expr_consumeMData(v_arg_131_);
lean_dec_ref(v_arg_131_);
v___x_133_ = l_Lean_Expr_isRawNatLit(v___x_132_);
lean_dec_ref(v___x_132_);
return v___x_133_;
}
}
}
else
{
lean_object* v_arg_134_; lean_object* v___x_135_; uint8_t v___x_136_; 
lean_dec_ref(v___x_125_);
lean_dec_ref(v___x_120_);
v_arg_134_ = lean_ctor_get(v___x_118_, 1);
lean_inc_ref(v_arg_134_);
lean_dec_ref(v___x_118_);
v___x_135_ = l_Lean_Expr_cleanupAnnotations(v_arg_134_);
lean_dec_ref(v_arg_134_);
v___x_136_ = l_Lean_Expr_isApp(v___x_135_);
if (v___x_136_ == 0)
{
lean_dec_ref(v___x_135_);
lean_dec_ref(v_arg_124_);
return v___x_136_;
}
else
{
lean_object* v___x_137_; uint8_t v___x_138_; 
v___x_137_ = l_Lean_Expr_appFnCleanup___redArg(v___x_135_);
lean_dec_ref(v___x_135_);
v___x_138_ = l_Lean_Expr_isApp(v___x_137_);
if (v___x_138_ == 0)
{
lean_dec_ref(v___x_137_);
lean_dec_ref(v_arg_124_);
return v___x_138_;
}
else
{
lean_object* v___x_139_; uint8_t v___x_140_; 
v___x_139_ = l_Lean_Expr_appFnCleanup___redArg(v___x_137_);
v___x_140_ = l_Lean_Expr_isApp(v___x_139_);
if (v___x_140_ == 0)
{
lean_dec_ref(v___x_139_);
lean_dec_ref(v___x_137_);
lean_dec_ref(v_arg_124_);
return v___x_140_;
}
else
{
lean_object* v___x_141_; lean_object* v___x_142_; uint8_t v___x_143_; 
v___x_141_ = l_Lean_Expr_appFnCleanup___redArg(v___x_139_);
v___x_142_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___closed__5));
v___x_143_ = l_Lean_Expr_isConstOf(v___x_141_, v___x_142_);
lean_dec_ref(v___x_141_);
if (v___x_143_ == 0)
{
lean_dec_ref(v___x_139_);
lean_dec_ref(v___x_137_);
lean_dec_ref(v_arg_124_);
return v___x_143_;
}
else
{
lean_object* v_arg_144_; lean_object* v___x_145_; lean_object* v___x_146_; uint8_t v___x_147_; 
v_arg_144_ = lean_ctor_get(v___x_139_, 1);
lean_inc_ref(v_arg_144_);
lean_dec_ref(v___x_139_);
v___x_145_ = l_Lean_Expr_consumeMData(v_arg_124_);
v___x_146_ = l_Lean_Expr_consumeMData(v_arg_144_);
lean_dec_ref(v_arg_144_);
v___x_147_ = lean_expr_eqv(v___x_145_, v___x_146_);
lean_dec_ref(v___x_146_);
lean_dec_ref(v___x_145_);
if (v___x_147_ == 0)
{
lean_dec_ref(v___x_137_);
lean_dec_ref(v_arg_124_);
return v___x_147_;
}
else
{
uint8_t v___x_148_; 
v___x_148_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue_isSIntType(v_arg_124_);
lean_dec_ref(v_arg_124_);
if (v___x_148_ == 0)
{
lean_dec_ref(v___x_137_);
return v___x_148_;
}
else
{
lean_object* v_arg_149_; lean_object* v___x_150_; uint8_t v___x_151_; 
v_arg_149_ = lean_ctor_get(v___x_137_, 1);
lean_inc_ref(v_arg_149_);
lean_dec_ref(v___x_137_);
v___x_150_ = l_Lean_Expr_consumeMData(v_arg_149_);
lean_dec_ref(v_arg_149_);
v___x_151_ = l_Lean_Expr_isRawNatLit(v___x_150_);
lean_dec_ref(v___x_150_);
return v___x_151_;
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
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue___boxed(lean_object* v_e_152_){
_start:
{
uint8_t v_res_153_; lean_object* v_r_154_; 
v_res_153_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue(v_e_152_);
lean_dec_ref(v_e_152_);
v_r_154_ = lean_box(v_res_153_);
return v_r_154_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPatternLitValue(lean_object* v_e_155_, lean_object* v_a_156_, lean_object* v_a_157_, lean_object* v_a_158_, lean_object* v_a_159_){
_start:
{
uint8_t v___x_165_; 
v___x_165_ = l_Lean_Expr_hasLooseBVars(v_e_155_);
if (v___x_165_ == 0)
{
uint8_t v___x_166_; 
v___x_166_ = l_Lean_Expr_isTrue(v_e_155_);
if (v___x_166_ == 0)
{
uint8_t v___x_167_; 
v___x_167_ = l_Lean_Expr_isFalse(v_e_155_);
if (v___x_167_ == 0)
{
lean_object* v___y_168_; uint8_t v___y_169_; 
lean_inc_ref(v_e_155_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isInterpreted(v_e_155_, v_a_156_, v_a_157_, v_a_158_, v_a_159_);
v___y_168_ = _res.v0;
v___y_169_ = _res.v1;
}
if (v___y_169_ == 0)
{
uint8_t v___x_170_; 
v___x_170_ = lean_unbox(v___y_168_);
if (v___x_170_ == 0)
{
uint8_t v___x_171_; uint8_t v_tag_172_; lean_object* v___x_173_; 
lean_dec(v___y_168_);
v___x_171_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue(v_e_155_);
lean_dec_ref(v_e_155_);
v_tag_172_ = 0;
v___x_173_ = lean_box(v___x_171_);
struct lean_results_1 _res = {v___x_173_, v_tag_172_};
return _res;
}
else
{
lean_dec_ref(v_e_155_);
struct lean_results_1 _res = {v___y_168_, v___y_169_};
return _res;
}
}
else
{
lean_dec_ref(v_e_155_);
struct lean_results_1 _res = {v___y_168_, v___y_169_};
return _res;
}
}
else
{
lean_dec_ref(v_e_155_);
goto v___jp_161_;
}
}
else
{
lean_dec_ref(v_e_155_);
goto v___jp_161_;
}
}
else
{
lean_dec_ref(v_e_155_);
goto v___jp_161_;
}
v___jp_161_:
{
uint8_t v___x_162_; uint8_t v_tag_163_; lean_object* v___x_164_; 
v___x_162_ = 0;
v_tag_163_ = 0;
v___x_164_ = lean_box(v___x_162_);
struct lean_results_1 _res = {v___x_164_, v_tag_163_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPatternLitValue___boxed(lean_object* v_e_174_, lean_object* v_a_175_, lean_object* v_a_176_, lean_object* v_a_177_, lean_object* v_a_178_, lean_object* v_a_179_){
_start:
{
lean_object* v_res_180_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPatternLitValue(v_e_174_, v_a_175_, v_a_176_, v_a_177_, v_a_178_);
v_res_180_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_180_, 0, _res.v0);
}
lean_dec(v_a_178_);
lean_dec_ref(v_a_177_);
lean_dec(v_a_176_);
lean_dec_ref(v_a_175_);
return v_res_180_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern(lean_object* v_e_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_){
_start:
{
lean_object* v___x_197_; uint8_t v___x_198_; uint8_t v___x_199_; lean_object* v___y_201_; lean_object* v___y_202_; lean_object* v___y_203_; lean_object* v___y_204_; lean_object* v___y_205_; lean_object* v___y_206_; 
v___x_197_ = l_Lean_Expr_getAppFn(v_e_191_);
v___x_198_ = l_Lean_Expr_isBVar(v___x_197_);
v___x_199_ = 1;
if (v___x_198_ == 0)
{
lean_object* v___y_217_; uint8_t v___y_218_; 
lean_inc_ref(v_e_191_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPatternLitValue(v_e_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
v___y_217_ = _res.v0;
v___y_218_ = _res.v1;
}
if (v___y_218_ == 0)
{
lean_object* v___y_220_; lean_object* v___y_221_; lean_object* v___y_222_; lean_object* v___y_223_; uint8_t v___x_244_; 
v___x_244_ = lean_unbox(v___y_217_);
if (v___x_244_ == 0)
{
lean_object* v___y_245_; uint8_t v___y_246_; 
lean_inc_ref(v_e_191_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_191_, v_a_193_);
v___y_245_ = _res.v0;
v___y_246_ = _res.v1;
}
if (v___y_246_ == 0)
{
lean_object* v___x_247_; uint8_t v___x_248_; 
v___x_247_ = l_Lean_Expr_cleanupAnnotations(v___y_245_);
lean_dec(v___y_245_);
v___x_248_ = l_Lean_Expr_isApp(v___x_247_);
if (v___x_248_ == 0)
{
lean_dec_ref(v___x_247_);
v___y_220_ = v_a_192_;
v___y_221_ = v_a_193_;
v___y_222_ = v_a_194_;
v___y_223_ = v_a_195_;
goto v___jp_219_;
}
else
{
lean_object* v___x_249_; uint8_t v___x_250_; 
v___x_249_ = l_Lean_Expr_appFnCleanup___redArg(v___x_247_);
v___x_250_ = l_Lean_Expr_isApp(v___x_249_);
if (v___x_250_ == 0)
{
lean_dec_ref(v___x_249_);
lean_dec_ref(v___x_247_);
v___y_220_ = v_a_192_;
v___y_221_ = v_a_193_;
v___y_222_ = v_a_194_;
v___y_223_ = v_a_195_;
goto v___jp_219_;
}
else
{
lean_object* v___x_251_; uint8_t v___x_252_; 
v___x_251_ = l_Lean_Expr_appFnCleanup___redArg(v___x_249_);
v___x_252_ = l_Lean_Expr_isApp(v___x_251_);
if (v___x_252_ == 0)
{
lean_dec_ref(v___x_251_);
lean_dec_ref(v___x_249_);
lean_dec_ref(v___x_247_);
v___y_220_ = v_a_192_;
v___y_221_ = v_a_193_;
v___y_222_ = v_a_194_;
v___y_223_ = v_a_195_;
goto v___jp_219_;
}
else
{
lean_object* v___x_253_; uint8_t v___x_254_; 
v___x_253_ = l_Lean_Expr_appFnCleanup___redArg(v___x_251_);
lean_dec_ref(v___x_251_);
v___x_254_ = l_Lean_Expr_isApp(v___x_253_);
if (v___x_254_ == 0)
{
lean_dec_ref(v___x_253_);
lean_dec_ref(v___x_249_);
lean_dec_ref(v___x_247_);
v___y_220_ = v_a_192_;
v___y_221_ = v_a_193_;
v___y_222_ = v_a_194_;
v___y_223_ = v_a_195_;
goto v___jp_219_;
}
else
{
lean_object* v___x_255_; uint8_t v___x_256_; 
v___x_255_ = l_Lean_Expr_appFnCleanup___redArg(v___x_253_);
lean_dec_ref(v___x_253_);
v___x_256_ = l_Lean_Expr_isApp(v___x_255_);
if (v___x_256_ == 0)
{
lean_dec_ref(v___x_255_);
lean_dec_ref(v___x_249_);
lean_dec_ref(v___x_247_);
v___y_220_ = v_a_192_;
v___y_221_ = v_a_193_;
v___y_222_ = v_a_194_;
v___y_223_ = v_a_195_;
goto v___jp_219_;
}
else
{
lean_object* v___x_257_; uint8_t v___x_258_; 
v___x_257_ = l_Lean_Expr_appFnCleanup___redArg(v___x_255_);
lean_dec_ref(v___x_255_);
v___x_258_ = l_Lean_Expr_isApp(v___x_257_);
if (v___x_258_ == 0)
{
lean_dec_ref(v___x_257_);
lean_dec_ref(v___x_249_);
lean_dec_ref(v___x_247_);
v___y_220_ = v_a_192_;
v___y_221_ = v_a_193_;
v___y_222_ = v_a_194_;
v___y_223_ = v_a_195_;
goto v___jp_219_;
}
else
{
lean_object* v___x_259_; lean_object* v___x_260_; uint8_t v___x_261_; 
v___x_259_ = l_Lean_Expr_appFnCleanup___redArg(v___x_257_);
lean_dec_ref(v___x_257_);
v___x_260_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__3));
v___x_261_ = l_Lean_Expr_isConstOf(v___x_259_, v___x_260_);
lean_dec_ref(v___x_259_);
if (v___x_261_ == 0)
{
lean_dec_ref(v___x_249_);
lean_dec_ref(v___x_247_);
v___y_220_ = v_a_192_;
v___y_221_ = v_a_193_;
v___y_222_ = v_a_194_;
v___y_223_ = v_a_195_;
goto v___jp_219_;
}
else
{
lean_object* v_arg_262_; uint8_t v___x_263_; 
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_191_);
v_arg_262_ = lean_ctor_get(v___x_247_, 1);
lean_inc_ref(v_arg_262_);
lean_dec_ref(v___x_247_);
v___x_263_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isSIntPatternLitValue(v_arg_262_);
if (v___x_263_ == 0)
{
lean_object* v_arg_264_; lean_object* v___y_265_; uint8_t v___y_266_; 
lean_dec(v___y_217_);
v_arg_264_ = lean_ctor_get(v___x_249_, 1);
lean_inc_ref(v_arg_264_);
lean_dec_ref(v___x_249_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPatternLitValue(v_arg_262_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
v___y_265_ = _res.v0;
v___y_266_ = _res.v1;
}
if (v___y_266_ == 0)
{
uint8_t v___x_267_; 
v___x_267_ = lean_unbox(v___y_265_);
if (v___x_267_ == 0)
{
lean_dec_ref(v_arg_264_);
struct lean_results_1 _res = {v___y_265_, v___y_266_};
return _res;
}
else
{
lean_dec(v___y_265_);
v_e_191_ = v_arg_264_;
goto _start;
}
}
else
{
lean_dec_ref(v_arg_264_);
struct lean_results_1 _res = {v___y_265_, v___y_266_};
return _res;
}
}
else
{
uint8_t v_tag_270_; 
lean_dec_ref(v_arg_262_);
lean_dec_ref(v___x_249_);
v_tag_270_ = 0;
struct lean_results_1 _res = {v___y_217_, v_tag_270_};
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
uint8_t v_tag_271_; 
lean_dec(v___y_217_);
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_191_);
v_tag_271_ = 1;
struct lean_results_1 _res = {v___y_245_, v_tag_271_};
return _res;
}
}
else
{
uint8_t v_tag_272_; lean_object* v___x_273_; 
lean_dec(v___y_217_);
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_191_);
v_tag_272_ = 0;
v___x_273_ = lean_box(v___x_199_);
struct lean_results_1 _res = {v___x_273_, v_tag_272_};
return _res;
}
v___jp_219_:
{
if (lean_ptr_tag(v___x_197_) == 4)
{
lean_object* v_declName_224_; lean_object* v___x_225_; lean_object* v_env_226_; uint8_t v___x_227_; lean_object* v___x_228_; 
v_declName_224_ = lean_ctor_get(v___x_197_, 0);
lean_inc(v_declName_224_);
lean_dec_ref_known(v___x_197_, 2);
v___x_225_ = lean_st_ref_get(v___y_223_);
v_env_226_ = lean_ctor_get(v___x_225_, 0);
lean_inc_ref(v_env_226_);
lean_dec(v___x_225_);
v___x_227_ = lean_unbox(v___y_217_);
v___x_228_ = l_Lean_Environment_find_x3f(v_env_226_, v_declName_224_, v___x_227_);
lean_dec(v_declName_224_);
lean_dec_ref(v_env_226_);
if (lean_obj_tag(v___x_228_) == 1)
{
lean_object* v_val_229_; 
v_val_229_ = lean_ctor_get(v___x_228_, 0);
lean_inc(v_val_229_);
lean_dec_ref_known(v___x_228_, 1);
if (lean_obj_tag(v_val_229_) == 6)
{
lean_object* v_val_230_; lean_object* v_numParams_231_; lean_object* v_numFields_232_; lean_object* v___x_233_; lean_object* v___x_234_; uint8_t v___x_235_; 
lean_dec(v___y_217_);
v_val_230_ = lean_ctor_get(v_val_229_, 0);
lean_inc_ref(v_val_230_);
lean_dec_ref_known(v_val_229_, 1);
v_numParams_231_ = lean_ctor_get(v_val_230_, 3);
lean_inc(v_numParams_231_);
v_numFields_232_ = lean_ctor_get(v_val_230_, 4);
lean_inc(v_numFields_232_);
lean_dec_ref(v_val_230_);
v___x_233_ = l_Lean_Expr_getAppNumArgs(v_e_191_);
v___x_234_ = lean_nat_add(v_numParams_231_, v_numFields_232_);
lean_dec(v_numFields_232_);
v___x_235_ = lean_nat_dec_eq(v___x_233_, v___x_234_);
lean_dec(v___x_234_);
if (v___x_235_ == 0)
{
uint8_t v_tag_236_; lean_object* v___x_237_; 
lean_dec(v___x_233_);
lean_dec(v_numParams_231_);
lean_dec_ref(v_e_191_);
v_tag_236_ = 0;
v___x_237_ = lean_box(v___x_235_);
struct lean_results_1 _res = {v___x_237_, v_tag_236_};
return _res;
}
else
{
uint8_t v___x_238_; 
v___x_238_ = l_Lean_Expr_isApp(v_e_191_);
if (v___x_238_ == 0)
{
lean_object* v___x_239_; 
lean_dec(v___x_233_);
lean_dec_ref(v_e_191_);
v___x_239_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__0));
v___y_201_ = v___y_222_;
v___y_202_ = v___y_220_;
v___y_203_ = v_numParams_231_;
v___y_204_ = v___y_221_;
v___y_205_ = v___y_223_;
v___y_206_ = v___x_239_;
goto v___jp_200_;
}
else
{
lean_object* v___x_240_; 
v___x_240_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_233_, v_e_191_);
lean_dec_ref(v_e_191_);
lean_dec(v___x_233_);
v___y_201_ = v___y_222_;
v___y_202_ = v___y_220_;
v___y_203_ = v_numParams_231_;
v___y_204_ = v___y_221_;
v___y_205_ = v___y_223_;
v___y_206_ = v___x_240_;
goto v___jp_200_;
}
}
}
else
{
uint8_t v_tag_241_; 
lean_dec(v_val_229_);
lean_dec_ref(v_e_191_);
v_tag_241_ = 0;
struct lean_results_1 _res = {v___y_217_, v_tag_241_};
return _res;
}
}
else
{
uint8_t v_tag_242_; 
lean_dec(v___x_228_);
lean_dec_ref(v_e_191_);
v_tag_242_ = 0;
struct lean_results_1 _res = {v___y_217_, v_tag_242_};
return _res;
}
}
else
{
uint8_t v_tag_243_; 
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_191_);
v_tag_243_ = 0;
struct lean_results_1 _res = {v___y_217_, v_tag_243_};
return _res;
}
}
}
else
{
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_191_);
struct lean_results_1 _res = {v___y_217_, v___y_218_};
return _res;
}
}
else
{
uint8_t v_tag_274_; lean_object* v___x_275_; 
lean_dec_ref(v___x_197_);
lean_dec_ref(v_e_191_);
v_tag_274_ = 0;
v___x_275_ = lean_box(v___x_199_);
struct lean_results_1 _res = {v___x_275_, v_tag_274_};
return _res;
}
v___jp_200_:
{
lean_object* v___x_207_; lean_object* v___x_208_; lean_object* v___y_209_; uint8_t v___y_210_; 
v___x_207_ = lean_array_get_size(v___y_206_);
v___x_208_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg(v___x_207_, v___y_206_, v___y_203_, v___x_208_, v___y_202_, v___y_204_, v___y_201_, v___y_205_);
v___y_209_ = _res.v0;
v___y_210_ = _res.v1;
}
lean_dec_ref(v___y_206_);
if (v___y_210_ == 0)
{
lean_object* v_fst_211_; 
v_fst_211_ = lean_ctor_get(v___y_209_, 0);
lean_inc(v_fst_211_);
lean_dec(v___y_209_);
if (!lean_is_scalar(v_fst_211_))
{
lean_object* v_val_214_; uint8_t v_tag_215_; 
v_val_214_ = lean_ctor_get(v_fst_211_, 0);
lean_inc(v_val_214_);
lean_dec_ref_known(v_fst_211_, 1);
v_tag_215_ = 0;
struct lean_results_1 _res = {v_val_214_, v_tag_215_};
return _res;
}
else
{
uint8_t v_tag_212_; lean_object* v___x_213_; 
v_tag_212_ = 0;
v___x_213_ = lean_box(v___x_199_);
struct lean_results_1 _res = {v___x_213_, v_tag_212_};
return _res;
}
}
else
{
uint8_t v_tag_216_; 
v_tag_216_ = 1;
struct lean_results_1 _res = {v___y_209_, v_tag_216_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg(lean_object* v_upperBound_276_, lean_object* v___y_277_, lean_object* v_a_278_, lean_object* v_b_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_){
_start:
{
uint8_t v___x_285_; 
v___x_285_ = lean_nat_dec_lt(v_a_278_, v_upperBound_276_);
if (v___x_285_ == 0)
{
uint8_t v_tag_286_; 
lean_dec(v_a_278_);
v_tag_286_ = 0;
struct lean_results_1 _res = {v_b_279_, v_tag_286_};
return _res;
}
else
{
lean_object* v___x_287_; lean_object* v___x_288_; lean_object* v___x_289_; lean_object* v___x_290_; lean_object* v___y_291_; uint8_t v___y_292_; 
lean_dec_ref(v_b_279_);
v___x_287_ = l_Lean_instInhabitedExpr;
v___x_288_ = lean_box(0);
v___x_289_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg___closed__0));
v___x_290_ = lean_array_get_borrowed(v___x_287_, v___y_277_, v_a_278_);
lean_inc(v___x_290_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern(v___x_290_, v___y_280_, v___y_281_, v___y_282_, v___y_283_);
v___y_291_ = _res.v0;
v___y_292_ = _res.v1;
}
if (v___y_292_ == 0)
{
uint8_t v___x_293_; 
v___x_293_ = lean_unbox(v___y_291_);
if (v___x_293_ == 0)
{
lean_object* v___x_294_; lean_object* v___x_295_; uint8_t v_tag_296_; 
lean_dec(v_a_278_);
v___x_294_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_294_, 0, v___y_291_);
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v___x_294_);
lean_ctor_set(v___x_295_, 1, v___x_288_);
v_tag_296_ = 0;
struct lean_results_1 _res = {v___x_295_, v_tag_296_};
return _res;
}
else
{
lean_object* v___x_297_; lean_object* v___x_298_; 
lean_dec(v___y_291_);
v___x_297_ = lean_unsigned_to_nat(1u);
v___x_298_ = lean_nat_add(v_a_278_, v___x_297_);
lean_dec(v_a_278_);
v_a_278_ = v___x_298_;
v_b_279_ = v___x_289_;
goto _start;
}
}
else
{
uint8_t v_tag_301_; 
lean_dec(v_a_278_);
v_tag_301_ = 1;
struct lean_results_1 _res = {v___y_291_, v_tag_301_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg___boxed(lean_object* v_upperBound_302_, lean_object* v___y_303_, lean_object* v_a_304_, lean_object* v_b_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_, lean_object* v___y_309_, lean_object* v___y_310_){
_start:
{
lean_object* v_res_311_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg(v_upperBound_302_, v___y_303_, v_a_304_, v_b_305_, v___y_306_, v___y_307_, v___y_308_, v___y_309_);
v_res_311_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_311_, 0, _res.v0);
}
lean_dec(v___y_309_);
lean_dec_ref(v___y_308_);
lean_dec(v___y_307_);
lean_dec_ref(v___y_306_);
lean_dec_ref(v___y_303_);
lean_dec(v_upperBound_302_);
return v_res_311_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___boxed(lean_object* v_e_312_, lean_object* v_a_313_, lean_object* v_a_314_, lean_object* v_a_315_, lean_object* v_a_316_, lean_object* v_a_317_){
_start:
{
lean_object* v_res_318_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern(v_e_312_, v_a_313_, v_a_314_, v_a_315_, v_a_316_);
v_res_318_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_318_, 0, _res.v0);
}
lean_dec(v_a_316_);
lean_dec_ref(v_a_315_);
lean_dec(v_a_314_);
lean_dec_ref(v_a_313_);
return v_res_318_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0(lean_object* v_upperBound_319_, lean_object* v___y_320_, lean_object* v_inst_321_, lean_object* v_R_322_, lean_object* v_a_323_, lean_object* v_b_324_, lean_object* v_c_325_, lean_object* v___y_326_, lean_object* v___y_327_, lean_object* v___y_328_, lean_object* v___y_329_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___redArg(v_upperBound_319_, v___y_320_, v_a_323_, v_b_324_, v___y_326_, v___y_327_, v___y_328_, v___y_329_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0___boxed(lean_object* v_upperBound_333_, lean_object* v___y_334_, lean_object* v_inst_335_, lean_object* v_R_336_, lean_object* v_a_337_, lean_object* v_b_338_, lean_object* v_c_339_, lean_object* v___y_340_, lean_object* v___y_341_, lean_object* v___y_342_, lean_object* v___y_343_, lean_object* v___y_344_){
_start:
{
lean_object* v_res_345_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern_spec__0(v_upperBound_333_, v___y_334_, v_inst_335_, v_R_336_, v_a_337_, v_b_338_, v_c_339_, v___y_340_, v___y_341_, v___y_342_, v___y_343_);
v_res_345_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_345_, 0, _res.v0);
}
lean_dec(v___y_343_);
lean_dec_ref(v___y_342_);
lean_dec(v___y_341_);
lean_dec_ref(v___y_340_);
lean_dec_ref(v___y_334_);
lean_dec(v_upperBound_333_);
return v_res_345_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go(lean_object* v_e_352_, lean_object* v_a_353_, lean_object* v_a_354_, lean_object* v_a_355_, lean_object* v_a_356_){
_start:
{
if (lean_ptr_tag(v_e_352_) == 7)
{
lean_object* v_binderType_358_; lean_object* v_body_359_; lean_object* v_rhs_361_; lean_object* v___y_362_; lean_object* v___y_363_; lean_object* v___y_364_; lean_object* v___y_365_; lean_object* v___y_371_; uint8_t v___y_372_; 
v_binderType_358_ = lean_ctor_get(v_e_352_, 1);
lean_inc_ref(v_binderType_358_);
v_body_359_ = lean_ctor_get(v_e_352_, 2);
lean_inc_ref(v_body_359_);
lean_dec_ref_known(v_e_352_, 3);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_binderType_358_, v_a_354_);
v___y_371_ = _res.v0;
v___y_372_ = _res.v1;
}
if (v___y_372_ == 0)
{
lean_object* v___x_373_; uint8_t v___x_374_; 
v___x_373_ = l_Lean_Expr_cleanupAnnotations(v___y_371_);
lean_dec(v___y_371_);
v___x_374_ = l_Lean_Expr_isApp(v___x_373_);
if (v___x_374_ == 0)
{
lean_dec_ref(v___x_373_);
v_e_352_ = v_body_359_;
goto _start;
}
else
{
lean_object* v___x_377_; uint8_t v___x_378_; 
v___x_377_ = l_Lean_Expr_appFnCleanup___redArg(v___x_373_);
v___x_378_ = l_Lean_Expr_isApp(v___x_377_);
if (v___x_378_ == 0)
{
lean_dec_ref(v___x_377_);
lean_dec_ref(v___x_373_);
v_e_352_ = v_body_359_;
goto _start;
}
else
{
lean_object* v___x_381_; uint8_t v___x_382_; 
v___x_381_ = l_Lean_Expr_appFnCleanup___redArg(v___x_377_);
lean_dec_ref(v___x_377_);
v___x_382_ = l_Lean_Expr_isApp(v___x_381_);
if (v___x_382_ == 0)
{
lean_dec_ref(v___x_381_);
lean_dec_ref(v___x_373_);
v_e_352_ = v_body_359_;
goto _start;
}
else
{
lean_object* v_arg_385_; lean_object* v___x_386_; lean_object* v___x_387_; uint8_t v___x_388_; 
v_arg_385_ = lean_ctor_get(v___x_373_, 1);
lean_inc_ref(v_arg_385_);
lean_dec_ref(v___x_373_);
v___x_386_ = l_Lean_Expr_appFnCleanup___redArg(v___x_381_);
lean_dec_ref(v___x_381_);
v___x_387_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__1));
v___x_388_ = l_Lean_Expr_isConstOf(v___x_386_, v___x_387_);
if (v___x_388_ == 0)
{
uint8_t v___x_389_; 
v___x_389_ = l_Lean_Expr_isApp(v___x_386_);
if (v___x_389_ == 0)
{
lean_dec_ref(v___x_386_);
lean_dec_ref(v_arg_385_);
v_e_352_ = v_body_359_;
goto _start;
}
else
{
lean_object* v___x_392_; lean_object* v___x_393_; uint8_t v___x_394_; 
v___x_392_ = l_Lean_Expr_appFnCleanup___redArg(v___x_386_);
lean_dec_ref(v___x_386_);
v___x_393_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___closed__3));
v___x_394_ = l_Lean_Expr_isConstOf(v___x_392_, v___x_393_);
lean_dec_ref(v___x_392_);
if (v___x_394_ == 0)
{
lean_dec_ref(v_arg_385_);
v_e_352_ = v_body_359_;
goto _start;
}
else
{
v_rhs_361_ = v_arg_385_;
v___y_362_ = v_a_353_;
v___y_363_ = v_a_354_;
v___y_364_ = v_a_355_;
v___y_365_ = v_a_356_;
goto v___jp_360_;
}
}
}
else
{
lean_dec_ref(v___x_386_);
v_rhs_361_ = v_arg_385_;
v___y_362_ = v_a_353_;
v___y_363_ = v_a_354_;
v___y_364_ = v_a_355_;
v___y_365_ = v_a_356_;
goto v___jp_360_;
}
}
}
}
}
else
{
uint8_t v_tag_397_; 
lean_dec_ref(v_body_359_);
v_tag_397_ = 1;
struct lean_results_1 _res = {v___y_371_, v_tag_397_};
return _res;
}
v___jp_360_:
{
lean_object* v___y_366_; uint8_t v___y_367_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern(v_rhs_361_, v___y_362_, v___y_363_, v___y_364_, v___y_365_);
v___y_366_ = _res.v0;
v___y_367_ = _res.v1;
}
if (v___y_367_ == 0)
{
uint8_t v___x_368_; 
v___x_368_ = lean_unbox(v___y_366_);
if (v___x_368_ == 0)
{
lean_dec_ref(v_body_359_);
struct lean_results_1 _res = {v___y_366_, v___y_367_};
return _res;
}
else
{
lean_dec(v___y_366_);
v_e_352_ = v_body_359_;
v_a_353_ = v___y_362_;
v_a_354_ = v___y_363_;
v_a_355_ = v___y_364_;
v_a_356_ = v___y_365_;
goto _start;
}
}
else
{
lean_dec_ref(v_body_359_);
struct lean_results_1 _res = {v___y_366_, v___y_367_};
return _res;
}
}
}
else
{
uint8_t v___x_398_; uint8_t v_tag_399_; lean_object* v___x_400_; 
lean_dec_ref(v_e_352_);
v___x_398_ = 1;
v_tag_399_ = 0;
v___x_400_ = lean_box(v___x_398_);
struct lean_results_1 _res = {v___x_400_, v_tag_399_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go___boxed(lean_object* v_e_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_, lean_object* v_a_405_, lean_object* v_a_406_){
_start:
{
lean_object* v_res_407_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go(v_e_401_, v_a_402_, v_a_403_, v_a_404_, v_a_405_);
v_res_407_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_407_, 0, _res.v0);
}
lean_dec(v_a_405_);
lean_dec_ref(v_a_404_);
lean_dec(v_a_403_);
lean_dec_ref(v_a_402_);
return v_res_407_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp(lean_object* v_e_408_, lean_object* v_a_409_, lean_object* v_a_410_, lean_object* v_a_411_, lean_object* v_a_412_){
_start:
{
uint8_t v___x_414_; 
v___x_414_ = l_Lean_Meta_Grind_isMatchCondCandidate(v_e_408_);
if (v___x_414_ == 0)
{
uint8_t v_tag_415_; lean_object* v___x_416_; 
lean_dec_ref(v_e_408_);
v_tag_415_ = 0;
v___x_416_ = lean_box(v___x_414_);
struct lean_results_1 _res = {v___x_416_, v_tag_415_};
return _res;
}
else
{
return l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp_go(v_e_408_, v_a_409_, v_a_410_, v_a_411_, v_a_412_);
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp___boxed(lean_object* v_e_419_, lean_object* v_a_420_, lean_object* v_a_421_, lean_object* v_a_422_, lean_object* v_a_423_, lean_object* v_a_424_){
_start:
{
lean_object* v_res_425_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp(v_e_419_, v_a_420_, v_a_421_, v_a_422_, v_a_423_);
v_res_425_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_425_, 0, _res.v0);
}
lean_dec(v_a_423_);
lean_dec_ref(v_a_422_);
lean_dec(v_a_421_);
lean_dec_ref(v_a_420_);
return v_res_425_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_preprocessHypothesis(lean_object* v_e_426_, lean_object* v_a_427_, lean_object* v_a_428_, lean_object* v_a_429_, lean_object* v_a_430_, lean_object* v_a_431_, lean_object* v_a_432_, lean_object* v_a_433_, lean_object* v_a_434_, lean_object* v_a_435_, lean_object* v_a_436_){
_start:
{
lean_object* v___y_438_; uint8_t v___y_439_; 
lean_inc_ref(v_e_426_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isMatchCondHyp(v_e_426_, v_a_433_, v_a_434_, v_a_435_, v_a_436_);
v___y_438_ = _res.v0;
v___y_439_ = _res.v1;
}
if (v___y_439_ == 0)
{
uint8_t v___x_440_; 
v___x_440_ = lean_unbox(v___y_438_);
lean_dec(v___y_438_);
if (v___x_440_ == 0)
{
lean_object* v___x_441_; 
v___x_441_ = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isAlreadyNorm_x3f(v_e_426_);
if (lean_obj_tag(v___x_441_) == 1)
{
lean_object* v_val_442_; uint8_t v___x_443_; lean_object* v___y_444_; uint8_t v___y_445_; 
lean_dec_ref(v_e_426_);
v_val_442_ = lean_ctor_get(v___x_441_, 0);
lean_inc(v_val_442_);
lean_dec_ref_known(v___x_441_, 1);
v___x_443_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_Sym_canon(v_val_442_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_);
v___y_444_ = _res.v0;
v___y_445_ = _res.v1;
}
if (v___y_445_ == 0)
{
lean_object* v___y_446_; uint8_t v___y_447_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___y_444_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_);
v___y_446_ = _res.v0;
v___y_447_ = _res.v1;
}
if (v___y_447_ == 0)
{
lean_object* v___x_448_; lean_object* v___x_449_; uint8_t v_tag_450_; 
v___x_448_ = lean_box(0);
v___x_449_ = lean_alloc_ctor(0, 2, 1);
lean_ctor_set(v___x_449_, 0, v___y_446_);
lean_ctor_set(v___x_449_, 1, v___x_448_);
lean_ctor_set_uint8(v___x_449_, sizeof(void*)*2, v___x_443_);
v_tag_450_ = 0;
struct lean_results_1 _res = {v___x_449_, v_tag_450_};
return _res;
}
else
{
uint8_t v_tag_451_; 
v_tag_451_ = 1;
struct lean_results_1 _res = {v___y_446_, v_tag_451_};
return _res;
}
}
else
{
uint8_t v_tag_452_; 
v_tag_452_ = 1;
struct lean_results_1 _res = {v___y_444_, v_tag_452_};
return _res;
}
}
else
{
lean_object* v___x_453_; 
lean_dec(v___x_441_);
v___x_453_ = lean_grind_preprocess(v_e_426_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_);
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
lean_object* v___x_454_; lean_object* v___x_455_; 
v___x_454_ = l_Lean_Meta_Grind_markAsPreMatchCond(v_e_426_);
v___x_455_ = lean_grind_preprocess(v___x_454_, v_a_427_, v_a_428_, v_a_429_, v_a_430_, v_a_431_, v_a_432_, v_a_433_, v_a_434_, v_a_435_, v_a_436_);
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_455_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_455_);
lean_dec_ref(v___x_455_);
return _res;
}
}
else
{
uint8_t v_tag_456_; 
lean_dec_ref(v_e_426_);
v_tag_456_ = 1;
struct lean_results_1 _res = {v___y_438_, v_tag_456_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_preprocessHypothesis___boxed(lean_object* v_e_457_, lean_object* v_a_458_, lean_object* v_a_459_, lean_object* v_a_460_, lean_object* v_a_461_, lean_object* v_a_462_, lean_object* v_a_463_, lean_object* v_a_464_, lean_object* v_a_465_, lean_object* v_a_466_, lean_object* v_a_467_, lean_object* v_a_468_){
_start:
{
lean_object* v_res_469_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessHypothesis(v_e_457_, v_a_458_, v_a_459_, v_a_460_, v_a_461_, v_a_462_, v_a_463_, v_a_464_, v_a_465_, v_a_466_, v_a_467_);
v_res_469_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_469_, 0, _res.v0);
}
lean_dec(v_a_467_);
lean_dec_ref(v_a_466_);
lean_dec(v_a_465_);
lean_dec_ref(v_a_464_);
lean_dec(v_a_463_);
lean_dec_ref(v_a_462_);
lean_dec(v_a_461_);
lean_dec_ref(v_a_460_);
lean_dec(v_a_459_);
lean_dec(v_a_458_);
return v_res_469_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___redArg(lean_object* v___x_470_, lean_object* v_str_471_, lean_object* v_a_472_, lean_object* v_b_473_){
_start:
{
uint8_t v_decide_474_; 
v_decide_474_ = lean_nat_dec_eq(v_a_472_, v___x_470_);
if (v_decide_474_ == 0)
{
uint32_t v___x_475_; uint32_t v___x_476_; uint8_t v___x_477_; 
v___x_475_ = lean_string_utf8_get_fast(v_str_471_, v_a_472_);
v___x_476_ = 95;
v___x_477_ = lean_uint32_dec_eq(v___x_475_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; lean_object* v___x_479_; 
v___x_478_ = lean_box(0);
v___x_479_ = lean_string_utf8_next_fast(v_str_471_, v_a_472_);
lean_dec(v_a_472_);
v_a_472_ = v___x_479_;
v_b_473_ = v___x_478_;
goto _start;
}
else
{
lean_object* v___x_481_; 
v___x_481_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_481_, 0, v_a_472_);
return v___x_481_;
}
}
else
{
lean_dec(v_a_472_);
lean_inc(v_b_473_);
return v_b_473_;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___redArg___boxed(lean_object* v___x_482_, lean_object* v_str_483_, lean_object* v_a_484_, lean_object* v_b_485_){
_start:
{
lean_object* v_res_486_; 
v_res_486_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___redArg(v___x_482_, v_str_483_, v_a_484_, v_b_485_);
lean_dec(v_b_485_);
lean_dec_ref(v_str_483_);
lean_dec(v___x_482_);
return v_res_486_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName(lean_object* v_name_493_, lean_object* v_type_494_, lean_object* v_a_495_, lean_object* v_a_496_, lean_object* v_a_497_, lean_object* v_a_498_){
_start:
{
lean_object* v___y_501_; lean_object* v___y_502_; lean_object* v___y_503_; lean_object* v___y_504_; 
if (lean_obj_tag(v_name_493_) == 1)
{
lean_object* v_str_513_; lean_object* v___y_515_; lean_object* v_searcher_533_; lean_object* v___x_534_; lean_object* v___x_535_; lean_object* v___x_536_; 
v_str_513_ = lean_ctor_get(v_name_493_, 1);
lean_inc_ref(v_str_513_);
lean_dec_ref_known(v_name_493_, 2);
v_searcher_533_ = lean_unsigned_to_nat(0u);
v___x_534_ = lean_string_utf8_byte_size(v_str_513_);
v___x_535_ = lean_box(0);
v___x_536_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___redArg(v___x_534_, v_str_513_, v_searcher_533_, v___x_535_);
if (!lean_is_scalar(v___x_536_))
{
lean_object* v_val_537_; 
v_val_537_ = lean_ctor_get(v___x_536_, 0);
lean_inc(v_val_537_);
lean_dec_ref_known(v___x_536_, 1);
v___y_515_ = v_val_537_;
goto v___jp_514_;
}
else
{
v___y_515_ = v___x_534_;
goto v___jp_514_;
}
v___jp_514_:
{
lean_object* v___x_516_; uint8_t v_decide_517_; 
v___x_516_ = lean_string_utf8_byte_size(v_str_513_);
v_decide_517_ = lean_nat_dec_eq(v___y_515_, v___x_516_);
if (v_decide_517_ == 0)
{
lean_object* v___x_518_; lean_object* v_suffix_519_; uint8_t v___x_520_; 
v___x_518_ = lean_string_utf8_next_fast(v_str_513_, v___y_515_);
lean_inc_ref(v_str_513_);
v_suffix_519_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_suffix_519_, 0, v_str_513_);
lean_ctor_set(v_suffix_519_, 1, v___x_518_);
lean_ctor_set(v_suffix_519_, 2, v___x_516_);
v___x_520_ = l_String_Slice_isNat(v_suffix_519_);
lean_dec_ref_known(v_suffix_519_, 3);
if (v___x_520_ == 0)
{
lean_object* v___x_521_; lean_object* v___x_522_; uint8_t v_tag_523_; 
lean_dec(v___y_515_);
lean_dec_ref(v_type_494_);
v___x_521_ = lean_box(0);
v___x_522_ = l_Lean_Name_str___override(v___x_521_, v_str_513_);
v_tag_523_ = 0;
struct lean_results_1 _res = {v___x_522_, v_tag_523_};
return _res;
}
else
{
lean_object* v___x_524_; uint8_t v___x_525_; 
v___x_524_ = lean_unsigned_to_nat(0u);
v___x_525_ = lean_nat_dec_eq(v___y_515_, v___x_524_);
if (v___x_525_ == 0)
{
lean_object* v___x_526_; lean_object* v___x_527_; lean_object* v___x_528_; uint8_t v_tag_529_; 
lean_dec_ref(v_type_494_);
v___x_526_ = lean_string_utf8_extract_fast(v_str_513_, v___x_524_, v___y_515_);
lean_dec(v___y_515_);
lean_dec_ref(v_str_513_);
v___x_527_ = lean_box(0);
v___x_528_ = l_Lean_Name_str___override(v___x_527_, v___x_526_);
v_tag_529_ = 0;
struct lean_results_1 _res = {v___x_528_, v_tag_529_};
return _res;
}
else
{
lean_dec(v___y_515_);
lean_dec_ref(v_str_513_);
v___y_501_ = v_a_495_;
v___y_502_ = v_a_496_;
v___y_503_ = v_a_497_;
v___y_504_ = v_a_498_;
goto v___jp_500_;
}
}
}
else
{
lean_object* v___x_530_; lean_object* v___x_531_; uint8_t v_tag_532_; 
lean_dec(v___y_515_);
lean_dec_ref(v_type_494_);
v___x_530_ = lean_box(0);
v___x_531_ = l_Lean_Name_str___override(v___x_530_, v_str_513_);
v_tag_532_ = 0;
struct lean_results_1 _res = {v___x_531_, v_tag_532_};
return _res;
}
}
}
else
{
lean_dec(v_name_493_);
v___y_501_ = v_a_495_;
v___y_502_ = v_a_496_;
v___y_503_ = v_a_497_;
v___y_504_ = v_a_498_;
goto v___jp_500_;
}
v___jp_500_:
{
lean_object* v___y_505_; uint8_t v___y_506_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_494_, v___y_501_, v___y_502_, v___y_503_, v___y_504_);
v___y_505_ = _res.v0;
v___y_506_ = _res.v1;
}
if (v___y_506_ == 0)
{
uint8_t v___x_507_; 
v___x_507_ = lean_unbox(v___y_505_);
lean_dec(v___y_505_);
if (v___x_507_ == 0)
{
lean_object* v___x_508_; uint8_t v_tag_509_; 
v___x_508_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__1));
v_tag_509_ = 0;
struct lean_results_1 _res = {v___x_508_, v_tag_509_};
return _res;
}
else
{
lean_object* v___x_510_; uint8_t v_tag_511_; 
v___x_510_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__3));
v_tag_511_ = 0;
struct lean_results_1 _res = {v___x_510_, v_tag_511_};
return _res;
}
}
else
{
uint8_t v_tag_512_; 
v_tag_512_ = 1;
struct lean_results_1 _res = {v___y_505_, v_tag_512_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___boxed(lean_object* v_name_538_, lean_object* v_type_539_, lean_object* v_a_540_, lean_object* v_a_541_, lean_object* v_a_542_, lean_object* v_a_543_, lean_object* v_a_544_){
_start:
{
lean_object* v_res_545_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName(v_name_538_, v_type_539_, v_a_540_, v_a_541_, v_a_542_, v_a_543_);
v_res_545_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_545_, 0, _res.v0);
}
lean_dec(v_a_543_);
lean_dec_ref(v_a_542_);
lean_dec(v_a_541_);
lean_dec_ref(v_a_540_);
return v_res_545_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0(lean_object* v___x_546_, lean_object* v___x_547_, lean_object* v_str_548_, lean_object* v_inst_549_, lean_object* v_R_550_, lean_object* v_a_551_, lean_object* v_b_552_, lean_object* v_c_553_){
_start:
{
lean_object* v___x_554_; 
v___x_554_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___redArg(v___x_546_, v_str_548_, v_a_551_, v_b_552_);
return v___x_554_;
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0___boxed(lean_object* v___x_555_, lean_object* v___x_556_, lean_object* v_str_557_, lean_object* v_inst_558_, lean_object* v_R_559_, lean_object* v_a_560_, lean_object* v_b_561_, lean_object* v_c_562_){
_start:
{
lean_object* v_res_563_; 
v_res_563_ = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName_spec__0(v___x_555_, v___x_556_, v_str_557_, v_inst_558_, v_R_559_, v_a_560_, v_b_561_, v_c_562_);
lean_dec(v_b_561_);
lean_dec_ref(v_str_557_);
lean_dec_ref(v___x_556_);
lean_dec(v___x_555_);
return v_res_563_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___redArg(lean_object* v_keys_564_, lean_object* v_k_565_, uint8_t v_miss_566_, size_t v_i_567_){
_start:
{
size_t v___x_568_; uint8_t v___x_569_; 
v___x_568_ = lean_array_size(v_keys_564_);
v___x_569_ = lean_usize_dec_lt(v_i_567_, v___x_568_);
if (v___x_569_ == 0)
{
return v_miss_566_;
}
else
{
lean_object* v_key_570_; uint8_t v___x_571_; 
v_key_570_ = lean_array_uget_borrowed(v_keys_564_, v_i_567_);
v___x_571_ = lean_name_eq(v_k_565_, v_key_570_);
if (v___x_571_ == 0)
{
size_t v___x_572_; size_t v___x_573_; 
v___x_572_ = ((size_t)1ULL);
v___x_573_ = lean_usize_add(v_i_567_, v___x_572_);
v_i_567_ = v___x_573_;
goto _start;
}
else
{
return v___x_571_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___redArg___boxed(lean_object* v_keys_575_, lean_object* v_k_576_, lean_object* v_miss_577_, lean_object* v_i_578_){
_start:
{
uint8_t v_miss_boxed_579_; size_t v_i_boxed_580_; uint8_t v_res_581_; lean_object* v_r_582_; 
v_miss_boxed_579_ = lean_unbox(v_miss_577_);
v_i_boxed_580_ = lean_unbox_usize(v_i_578_);
lean_dec(v_i_578_);
v_res_581_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___redArg(v_keys_575_, v_k_576_, v_miss_boxed_579_, v_i_boxed_580_);
lean_dec(v_k_576_);
lean_dec_ref(v_keys_575_);
v_r_582_ = lean_box(v_res_581_);
return v_r_582_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___redArg(lean_object* v_x_583_, size_t v_x_584_, lean_object* v_x_585_){
_start:
{
if (lean_ptr_tag(v_x_583_) == 0)
{
lean_object* v_es_586_; lean_object* v___x_587_; size_t v___x_588_; size_t v___x_589_; lean_object* v_j_590_; lean_object* v___x_591_; 
v_es_586_ = lean_ctor_get(v_x_583_, 0);
v___x_587_ = lean_box(2);
v___x_588_ = ((size_t)31ULL);
v___x_589_ = lean_usize_land(v_x_584_, v___x_588_);
v_j_590_ = lean_usize_to_nat(v___x_589_);
v___x_591_ = lean_array_get_borrowed(v___x_587_, v_es_586_, v_j_590_);
lean_dec(v_j_590_);
switch(lean_obj_tag(v___x_591_))
{
case 0:
{
lean_object* v_key_592_; uint8_t v___x_593_; 
v_key_592_ = lean_ctor_get(v___x_591_, 0);
v___x_593_ = lean_name_eq(v_x_585_, v_key_592_);
return v___x_593_;
}
case 1:
{
lean_object* v_node_594_; size_t v___x_595_; size_t v___x_596_; 
v_node_594_ = lean_ctor_get(v___x_591_, 0);
v___x_595_ = ((size_t)5ULL);
v___x_596_ = lean_usize_shift_right(v_x_584_, v___x_595_);
v_x_583_ = v_node_594_;
v_x_584_ = v___x_596_;
goto _start;
}
case 2:
{
uint8_t v___x_598_; 
v___x_598_ = 0;
return v___x_598_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_599_; uint8_t v___x_600_; size_t v_i_601_; uint8_t v___x_602_; 
v_ks_599_ = lean_ctor_get(v_x_583_, 0);
v___x_600_ = 0;
v_i_601_ = ((size_t)0ULL);
v___x_602_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___redArg(v_ks_599_, v_x_585_, v___x_600_, v_i_601_);
return v___x_602_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___redArg___boxed(lean_object* v_x_603_, lean_object* v_x_604_, lean_object* v_x_605_){
_start:
{
size_t v_x_31869__boxed_606_; uint8_t v_res_607_; lean_object* v_r_608_; 
v_x_31869__boxed_606_ = lean_unbox_usize(v_x_604_);
lean_dec(v_x_604_);
v_res_607_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___redArg(v_x_603_, v_x_31869__boxed_606_, v_x_605_);
lean_dec(v_x_605_);
lean_dec_ref(v_x_603_);
v_r_608_ = lean_box(v_res_607_);
return v_r_608_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___redArg(lean_object* v_x_609_, lean_object* v_x_610_){
_start:
{
uint64_t v___y_612_; 
if (lean_obj_tag(v_x_610_) == 0)
{
uint64_t v___x_615_; 
v___x_615_ = 1723ULL;
v___y_612_ = v___x_615_;
goto v___jp_611_;
}
else
{
uint64_t v_hash_616_; 
v_hash_616_ = lean_ctor_get_uint64(v_x_610_, sizeof(void*)*2);
v___y_612_ = v_hash_616_;
goto v___jp_611_;
}
v___jp_611_:
{
size_t v___x_613_; uint8_t v___x_614_; 
v___x_613_ = lean_uint64_to_usize(v___y_612_);
v___x_614_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___redArg(v_x_609_, v___x_613_, v_x_610_);
return v___x_614_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___redArg___boxed(lean_object* v_x_617_, lean_object* v_x_618_){
_start:
{
uint8_t v_res_619_; lean_object* v_r_620_; 
v_res_619_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___redArg(v_x_617_, v_x_618_);
lean_dec(v_x_618_);
lean_dec_ref(v_x_617_);
v_r_620_ = lean_box(v_res_619_);
return v_r_620_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___redArg(lean_object* v_a_621_, lean_object* v_a_622_, lean_object* v___y_623_){
_start:
{
lean_object* v_snd_625_; lean_object* v___x_627_; uint8_t v_isShared_628_; uint8_t v_isSharedCheck_646_; 
v_snd_625_ = lean_ctor_get(v_a_622_, 1);
v_isSharedCheck_646_ = !lean_is_exclusive(v_a_622_);
if (v_isSharedCheck_646_ == 0)
{
lean_object* v_unused_647_; 
v_unused_647_ = lean_ctor_get(v_a_622_, 0);
lean_dec(v_unused_647_);
v___x_627_ = v_a_622_;
v_isShared_628_ = v_isSharedCheck_646_;
goto v_resetjp_626_;
}
else
{
lean_inc(v_snd_625_);
lean_dec(v_a_622_);
v___x_627_ = lean_box(0);
v_isShared_628_ = v_isSharedCheck_646_;
goto v_resetjp_626_;
}
v_resetjp_626_:
{
lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v_toGoalState_633_; lean_object* v_clean_634_; lean_object* v_used_635_; uint8_t v___x_636_; 
lean_inc(v_snd_625_);
lean_inc(v_a_621_);
v___x_629_ = lean_name_append_index_after(v_a_621_, v_snd_625_);
v___x_630_ = lean_unsigned_to_nat(1u);
v___x_631_ = lean_nat_add(v_snd_625_, v___x_630_);
lean_dec(v_snd_625_);
v___x_632_ = lean_st_ref_get(v___y_623_);
v_toGoalState_633_ = lean_ctor_get(v___x_632_, 0);
lean_inc_ref(v_toGoalState_633_);
lean_dec(v___x_632_);
v_clean_634_ = lean_ctor_get(v_toGoalState_633_, 17);
lean_inc_ref(v_clean_634_);
lean_dec_ref(v_toGoalState_633_);
v_used_635_ = lean_ctor_get(v_clean_634_, 0);
lean_inc_ref(v_used_635_);
lean_dec_ref(v_clean_634_);
v___x_636_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___redArg(v_used_635_, v___x_629_);
lean_dec_ref(v_used_635_);
if (v___x_636_ == 0)
{
lean_object* v___x_638_; 
lean_dec(v_a_621_);
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 1, v___x_631_);
lean_ctor_set(v___x_627_, 0, v___x_629_);
v___x_638_ = v___x_627_;
goto v_reusejp_637_;
}
else
{
lean_object* v_reuseFailAlloc_640_; 
v_reuseFailAlloc_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_640_, 0, v___x_629_);
lean_ctor_set(v_reuseFailAlloc_640_, 1, v___x_631_);
v___x_638_ = v_reuseFailAlloc_640_;
goto v_reusejp_637_;
}
v_reusejp_637_:
{
uint8_t v_tag_639_; 
v_tag_639_ = 0;
struct lean_results_1 _res = {v___x_638_, v_tag_639_};
return _res;
}
}
else
{
lean_object* v___x_642_; 
if (v_isShared_628_ == 0)
{
lean_ctor_set(v___x_627_, 1, v___x_631_);
lean_ctor_set(v___x_627_, 0, v___x_629_);
v___x_642_ = v___x_627_;
goto v_reusejp_641_;
}
else
{
lean_object* v_reuseFailAlloc_645_; 
v_reuseFailAlloc_645_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_645_, 0, v___x_629_);
lean_ctor_set(v_reuseFailAlloc_645_, 1, v___x_631_);
v___x_642_ = v_reuseFailAlloc_645_;
goto v_reusejp_641_;
}
v_reusejp_641_:
{
v_a_622_ = v___x_642_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___redArg___boxed(lean_object* v_a_648_, lean_object* v_a_649_, lean_object* v___y_650_, lean_object* v___y_651_){
_start:
{
lean_object* v_res_652_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___redArg(v_a_648_, v_a_649_, v___y_650_);
v_res_652_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_652_, 0, _res.v0);
}
lean_dec(v___y_650_);
return v_res_652_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1_spec__5___redArg(lean_object* v_x_653_, lean_object* v_x_654_, lean_object* v_x_655_, lean_object* v_x_656_){
_start:
{
lean_object* v_ks_657_; lean_object* v_vs_658_; lean_object* v___x_660_; uint8_t v_isShared_661_; uint8_t v_isSharedCheck_682_; 
v_ks_657_ = lean_ctor_get(v_x_653_, 0);
v_vs_658_ = lean_ctor_get(v_x_653_, 1);
v_isSharedCheck_682_ = !lean_is_exclusive(v_x_653_);
if (v_isSharedCheck_682_ == 0)
{
v___x_660_ = v_x_653_;
v_isShared_661_ = v_isSharedCheck_682_;
goto v_resetjp_659_;
}
else
{
lean_inc(v_vs_658_);
lean_inc(v_ks_657_);
lean_dec(v_x_653_);
v___x_660_ = lean_box(0);
v_isShared_661_ = v_isSharedCheck_682_;
goto v_resetjp_659_;
}
v_resetjp_659_:
{
lean_object* v___x_662_; uint8_t v___x_663_; 
v___x_662_ = lean_array_get_size(v_ks_657_);
v___x_663_ = lean_nat_dec_lt(v_x_654_, v___x_662_);
if (v___x_663_ == 0)
{
lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_667_; 
lean_dec(v_x_654_);
v___x_664_ = lean_array_push(v_ks_657_, v_x_655_);
v___x_665_ = lean_array_push(v_vs_658_, v_x_656_);
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 1, v___x_665_);
lean_ctor_set(v___x_660_, 0, v___x_664_);
v___x_667_ = v___x_660_;
goto v_reusejp_666_;
}
else
{
lean_object* v_reuseFailAlloc_668_; 
v_reuseFailAlloc_668_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_668_, 0, v___x_664_);
lean_ctor_set(v_reuseFailAlloc_668_, 1, v___x_665_);
v___x_667_ = v_reuseFailAlloc_668_;
goto v_reusejp_666_;
}
v_reusejp_666_:
{
return v___x_667_;
}
}
else
{
lean_object* v_k_x27_669_; uint8_t v___x_670_; 
v_k_x27_669_ = lean_array_fget_borrowed(v_ks_657_, v_x_654_);
v___x_670_ = lean_name_eq(v_x_655_, v_k_x27_669_);
if (v___x_670_ == 0)
{
lean_object* v___x_672_; 
if (v_isShared_661_ == 0)
{
v___x_672_ = v___x_660_;
goto v_reusejp_671_;
}
else
{
lean_object* v_reuseFailAlloc_676_; 
v_reuseFailAlloc_676_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_676_, 0, v_ks_657_);
lean_ctor_set(v_reuseFailAlloc_676_, 1, v_vs_658_);
v___x_672_ = v_reuseFailAlloc_676_;
goto v_reusejp_671_;
}
v_reusejp_671_:
{
lean_object* v___x_673_; lean_object* v___x_674_; 
v___x_673_ = lean_unsigned_to_nat(1u);
v___x_674_ = lean_nat_add(v_x_654_, v___x_673_);
lean_dec(v_x_654_);
v_x_653_ = v___x_672_;
v_x_654_ = v___x_674_;
goto _start;
}
}
else
{
lean_object* v___x_677_; lean_object* v___x_678_; lean_object* v___x_680_; 
v___x_677_ = lean_array_fset(v_ks_657_, v_x_654_, v_x_655_);
v___x_678_ = lean_array_fset(v_vs_658_, v_x_654_, v_x_656_);
lean_dec(v_x_654_);
if (v_isShared_661_ == 0)
{
lean_ctor_set(v___x_660_, 1, v___x_678_);
lean_ctor_set(v___x_660_, 0, v___x_677_);
v___x_680_ = v___x_660_;
goto v_reusejp_679_;
}
else
{
lean_object* v_reuseFailAlloc_681_; 
v_reuseFailAlloc_681_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_681_, 0, v___x_677_);
lean_ctor_set(v_reuseFailAlloc_681_, 1, v___x_678_);
v___x_680_ = v_reuseFailAlloc_681_;
goto v_reusejp_679_;
}
v_reusejp_679_:
{
return v___x_680_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1___redArg(lean_object* v_n_683_, lean_object* v_k_684_, lean_object* v_v_685_){
_start:
{
lean_object* v___x_686_; lean_object* v___x_687_; 
v___x_686_ = lean_unsigned_to_nat(0u);
v___x_687_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1_spec__5___redArg(v_n_683_, v___x_686_, v_k_684_, v_v_685_);
return v___x_687_;
}
}
static lean_object* _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_688_; 
v___x_688_ = l_Lean_PersistentHashMap_mkEmptyEntries___redArg();
return v___x_688_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg(lean_object* v_x_689_, size_t v_x_690_, size_t v_x_691_, lean_object* v_x_692_, lean_object* v_x_693_){
_start:
{
if (lean_ptr_tag(v_x_689_) == 0)
{
lean_object* v_es_694_; size_t v___x_695_; size_t v___x_696_; lean_object* v_j_697_; lean_object* v___x_698_; uint8_t v___x_699_; 
v_es_694_ = lean_ctor_get(v_x_689_, 0);
v___x_695_ = ((size_t)31ULL);
v___x_696_ = lean_usize_land(v_x_690_, v___x_695_);
v_j_697_ = lean_usize_to_nat(v___x_696_);
v___x_698_ = lean_array_get_size(v_es_694_);
v___x_699_ = lean_nat_dec_lt(v_j_697_, v___x_698_);
if (v___x_699_ == 0)
{
lean_dec(v_j_697_);
lean_dec(v_x_693_);
lean_dec(v_x_692_);
return v_x_689_;
}
else
{
lean_object* v___x_701_; uint8_t v_isShared_702_; uint8_t v_isSharedCheck_739_; 
lean_inc_ref(v_es_694_);
v_isSharedCheck_739_ = !lean_is_exclusive(v_x_689_);
if (v_isSharedCheck_739_ == 0)
{
lean_object* v_unused_740_; 
v_unused_740_ = lean_ctor_get(v_x_689_, 0);
lean_dec(v_unused_740_);
v___x_701_ = v_x_689_;
v_isShared_702_ = v_isSharedCheck_739_;
goto v_resetjp_700_;
}
else
{
lean_dec(v_x_689_);
v___x_701_ = lean_box(0);
v_isShared_702_ = v_isSharedCheck_739_;
goto v_resetjp_700_;
}
v_resetjp_700_:
{
lean_object* v_xs_703_; lean_object* v_v_704_; lean_object* v___x_705_; lean_object* v_xs_x27_706_; lean_object* v___y_708_; 
v_xs_703_ = lean_ensure_exclusive_array(v_es_694_);
v_v_704_ = lean_array_fget_borrowed(v_xs_703_, v_j_697_);
v___x_705_ = lean_box(0);
v_xs_x27_706_ = lean_array_fset_exclusive_no_dec(v_xs_703_, v_j_697_, v___x_705_);
switch(lean_obj_tag(v_v_704_))
{
case 0:
{
lean_object* v_key_713_; lean_object* v_val_714_; lean_object* v___x_716_; uint8_t v_isShared_717_; uint8_t v_isSharedCheck_724_; 
v_key_713_ = lean_ctor_get(v_v_704_, 0);
v_val_714_ = lean_ctor_get(v_v_704_, 1);
v_isSharedCheck_724_ = !lean_is_exclusive(v_v_704_);
if (v_isSharedCheck_724_ == 0)
{
v___x_716_ = v_v_704_;
v_isShared_717_ = v_isSharedCheck_724_;
goto v_resetjp_715_;
}
else
{
lean_inc(v_val_714_);
lean_inc(v_key_713_);
lean_dec(v_v_704_);
v___x_716_ = lean_box(0);
v_isShared_717_ = v_isSharedCheck_724_;
goto v_resetjp_715_;
}
v_resetjp_715_:
{
uint8_t v___x_718_; 
v___x_718_ = lean_name_eq(v_x_692_, v_key_713_);
if (v___x_718_ == 0)
{
lean_object* v___x_719_; lean_object* v___x_720_; 
lean_del_object(v___x_716_);
v___x_719_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_713_, v_val_714_, v_x_692_, v_x_693_);
v___x_720_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_720_, 0, v___x_719_);
v___y_708_ = v___x_720_;
goto v___jp_707_;
}
else
{
lean_object* v___x_722_; 
lean_dec(v_val_714_);
lean_dec(v_key_713_);
if (v_isShared_717_ == 0)
{
lean_ctor_set(v___x_716_, 1, v_x_693_);
lean_ctor_set(v___x_716_, 0, v_x_692_);
v___x_722_ = v___x_716_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_x_692_);
lean_ctor_set(v_reuseFailAlloc_723_, 1, v_x_693_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
v___y_708_ = v___x_722_;
goto v___jp_707_;
}
}
}
}
case 1:
{
lean_object* v_node_725_; lean_object* v___x_727_; uint8_t v_isShared_728_; uint8_t v_isSharedCheck_737_; 
v_node_725_ = lean_ctor_get(v_v_704_, 0);
v_isSharedCheck_737_ = !lean_is_exclusive(v_v_704_);
if (v_isSharedCheck_737_ == 0)
{
v___x_727_ = v_v_704_;
v_isShared_728_ = v_isSharedCheck_737_;
goto v_resetjp_726_;
}
else
{
lean_inc(v_node_725_);
lean_dec(v_v_704_);
v___x_727_ = lean_box(0);
v_isShared_728_ = v_isSharedCheck_737_;
goto v_resetjp_726_;
}
v_resetjp_726_:
{
size_t v___x_729_; size_t v___x_730_; size_t v___x_731_; size_t v___x_732_; lean_object* v___x_733_; lean_object* v___x_735_; 
v___x_729_ = ((size_t)5ULL);
v___x_730_ = lean_usize_shift_right(v_x_690_, v___x_729_);
v___x_731_ = ((size_t)1ULL);
v___x_732_ = lean_usize_add(v_x_691_, v___x_731_);
v___x_733_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg(v_node_725_, v___x_730_, v___x_732_, v_x_692_, v_x_693_);
if (v_isShared_728_ == 0)
{
lean_ctor_set(v___x_727_, 0, v___x_733_);
v___x_735_ = v___x_727_;
goto v_reusejp_734_;
}
else
{
lean_object* v_reuseFailAlloc_736_; 
v_reuseFailAlloc_736_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_736_, 0, v___x_733_);
v___x_735_ = v_reuseFailAlloc_736_;
goto v_reusejp_734_;
}
v_reusejp_734_:
{
v___y_708_ = v___x_735_;
goto v___jp_707_;
}
}
}
case 2:
{
lean_object* v___x_738_; 
v___x_738_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_738_, 0, v_x_692_);
lean_ctor_set(v___x_738_, 1, v_x_693_);
v___y_708_ = v___x_738_;
goto v___jp_707_;
}
default: LEAN_UNREACHABLE();
}
v___jp_707_:
{
lean_object* v___x_709_; lean_object* v___x_711_; 
v___x_709_ = lean_array_fset(v_xs_x27_706_, v_j_697_, v___y_708_);
lean_dec(v_j_697_);
if (v_isShared_702_ == 0)
{
lean_ctor_set(v___x_701_, 0, v___x_709_);
v___x_711_ = v___x_701_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v___x_709_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
}
}
else
{
lean_object* v_ks_741_; lean_object* v_vs_742_; lean_object* v___x_744_; uint8_t v_isShared_745_; uint8_t v_isSharedCheck_760_; 
v_ks_741_ = lean_ctor_get(v_x_689_, 0);
v_vs_742_ = lean_ctor_get(v_x_689_, 1);
v_isSharedCheck_760_ = !lean_is_exclusive(v_x_689_);
if (v_isSharedCheck_760_ == 0)
{
v___x_744_ = v_x_689_;
v_isShared_745_ = v_isSharedCheck_760_;
goto v_resetjp_743_;
}
else
{
lean_inc(v_vs_742_);
lean_inc(v_ks_741_);
lean_dec(v_x_689_);
v___x_744_ = lean_box(0);
v_isShared_745_ = v_isSharedCheck_760_;
goto v_resetjp_743_;
}
v_resetjp_743_:
{
lean_object* v___x_747_; 
if (v_isShared_745_ == 0)
{
v___x_747_ = v___x_744_;
goto v_reusejp_746_;
}
else
{
lean_object* v_reuseFailAlloc_759_; 
v_reuseFailAlloc_759_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_759_, 0, v_ks_741_);
lean_ctor_set(v_reuseFailAlloc_759_, 1, v_vs_742_);
v___x_747_ = v_reuseFailAlloc_759_;
goto v_reusejp_746_;
}
v_reusejp_746_:
{
lean_object* v_newNode_748_; size_t v___x_749_; uint8_t v___x_750_; 
v_newNode_748_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1___redArg(v___x_747_, v_x_692_, v_x_693_);
v___x_749_ = ((size_t)7ULL);
v___x_750_ = lean_usize_dec_le(v___x_749_, v_x_691_);
if (v___x_750_ == 0)
{
lean_object* v___x_751_; lean_object* v___x_752_; uint8_t v___x_753_; 
v___x_751_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_748_);
v___x_752_ = lean_unsigned_to_nat(4u);
v___x_753_ = lean_nat_dec_lt(v___x_751_, v___x_752_);
lean_dec(v___x_751_);
if (v___x_753_ == 0)
{
lean_object* v_ks_754_; lean_object* v_vs_755_; lean_object* v___x_756_; lean_object* v___x_757_; lean_object* v___x_758_; 
v_ks_754_ = lean_ctor_get(v_newNode_748_, 0);
lean_inc_ref(v_ks_754_);
v_vs_755_ = lean_ctor_get(v_newNode_748_, 1);
lean_inc_ref(v_vs_755_);
lean_dec_ref(v_newNode_748_);
v___x_756_ = lean_unsigned_to_nat(0u);
v___x_757_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0);
v___x_758_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___redArg(v_x_691_, v_ks_754_, v_vs_755_, v___x_756_, v___x_757_);
lean_dec_ref(v_vs_755_);
lean_dec_ref(v_ks_754_);
return v___x_758_;
}
else
{
return v_newNode_748_;
}
}
else
{
return v_newNode_748_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___redArg(size_t v_depth_761_, lean_object* v_keys_762_, lean_object* v_vals_763_, lean_object* v_i_764_, lean_object* v_entries_765_){
_start:
{
lean_object* v___x_766_; uint8_t v___x_767_; 
v___x_766_ = lean_array_get_size(v_keys_762_);
v___x_767_ = lean_nat_dec_lt(v_i_764_, v___x_766_);
if (v___x_767_ == 0)
{
lean_dec(v_i_764_);
return v_entries_765_;
}
else
{
lean_object* v_k_768_; lean_object* v_v_769_; uint64_t v___y_771_; 
v_k_768_ = lean_array_fget_borrowed(v_keys_762_, v_i_764_);
v_v_769_ = lean_array_fget_borrowed(v_vals_763_, v_i_764_);
if (lean_obj_tag(v_k_768_) == 0)
{
uint64_t v___x_782_; 
v___x_782_ = 1723ULL;
v___y_771_ = v___x_782_;
goto v___jp_770_;
}
else
{
uint64_t v_hash_783_; 
v_hash_783_ = lean_ctor_get_uint64(v_k_768_, sizeof(void*)*2);
v___y_771_ = v_hash_783_;
goto v___jp_770_;
}
v___jp_770_:
{
size_t v_h_772_; size_t v___x_773_; lean_object* v___x_774_; size_t v___x_775_; size_t v___x_776_; size_t v___x_777_; size_t v_h_778_; lean_object* v___x_779_; lean_object* v___x_780_; 
v_h_772_ = lean_uint64_to_usize(v___y_771_);
v___x_773_ = ((size_t)5ULL);
v___x_774_ = lean_unsigned_to_nat(1u);
v___x_775_ = ((size_t)1ULL);
v___x_776_ = lean_usize_sub(v_depth_761_, v___x_775_);
v___x_777_ = lean_usize_mul(v___x_773_, v___x_776_);
v_h_778_ = lean_usize_shift_right(v_h_772_, v___x_777_);
v___x_779_ = lean_nat_add(v_i_764_, v___x_774_);
lean_dec(v_i_764_);
lean_inc(v_v_769_);
lean_inc(v_k_768_);
v___x_780_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg(v_entries_765_, v_h_778_, v_depth_761_, v_k_768_, v_v_769_);
v_i_764_ = v___x_779_;
v_entries_765_ = v___x_780_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_depth_784_, lean_object* v_keys_785_, lean_object* v_vals_786_, lean_object* v_i_787_, lean_object* v_entries_788_){
_start:
{
size_t v_depth_boxed_789_; lean_object* v_res_790_; 
v_depth_boxed_789_ = lean_unbox_usize(v_depth_784_);
lean_dec(v_depth_784_);
v_res_790_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___redArg(v_depth_boxed_789_, v_keys_785_, v_vals_786_, v_i_787_, v_entries_788_);
lean_dec_ref(v_vals_786_);
lean_dec_ref(v_keys_785_);
return v_res_790_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___boxed(lean_object* v_x_791_, lean_object* v_x_792_, lean_object* v_x_793_, lean_object* v_x_794_, lean_object* v_x_795_){
_start:
{
size_t v_x_32054__boxed_796_; size_t v_x_32055__boxed_797_; lean_object* v_res_798_; 
v_x_32054__boxed_796_ = lean_unbox_usize(v_x_792_);
lean_dec(v_x_792_);
v_x_32055__boxed_797_ = lean_unbox_usize(v_x_793_);
lean_dec(v_x_793_);
v_res_798_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg(v_x_791_, v_x_32054__boxed_796_, v_x_32055__boxed_797_, v_x_794_, v_x_795_);
return v_res_798_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0___redArg(lean_object* v_x_799_, lean_object* v_x_800_, lean_object* v_x_801_){
_start:
{
uint64_t v___y_803_; 
if (lean_obj_tag(v_x_800_) == 0)
{
uint64_t v___x_807_; 
v___x_807_ = 1723ULL;
v___y_803_ = v___x_807_;
goto v___jp_802_;
}
else
{
uint64_t v_hash_808_; 
v_hash_808_ = lean_ctor_get_uint64(v_x_800_, sizeof(void*)*2);
v___y_803_ = v_hash_808_;
goto v___jp_802_;
}
v___jp_802_:
{
size_t v___x_804_; size_t v___x_805_; lean_object* v___x_806_; 
v___x_804_ = lean_uint64_to_usize(v___y_803_);
v___x_805_ = ((size_t)1ULL);
v___x_806_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg(v_x_799_, v___x_804_, v___x_805_, v_x_800_, v_x_801_);
return v___x_806_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___redArg(lean_object* v_keys_809_, lean_object* v_vals_810_, lean_object* v_k_811_, lean_object* v_miss_812_, size_t v_i_813_){
_start:
{
size_t v___x_814_; uint8_t v___x_815_; 
v___x_814_ = lean_array_size(v_keys_809_);
v___x_815_ = lean_usize_dec_lt(v_i_813_, v___x_814_);
if (v___x_815_ == 0)
{
lean_inc(v_miss_812_);
return v_miss_812_;
}
else
{
lean_object* v_key_816_; uint8_t v___x_817_; 
v_key_816_ = lean_array_uget_borrowed(v_keys_809_, v_i_813_);
v___x_817_ = lean_name_eq(v_k_811_, v_key_816_);
if (v___x_817_ == 0)
{
size_t v___x_818_; size_t v___x_819_; 
v___x_818_ = ((size_t)1ULL);
v___x_819_ = lean_usize_add(v_i_813_, v___x_818_);
v_i_813_ = v___x_819_;
goto _start;
}
else
{
lean_object* v___x_821_; lean_object* v___x_822_; 
v___x_821_ = lean_array_uget_borrowed(v_vals_810_, v_i_813_);
lean_inc(v___x_821_);
v___x_822_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_822_, 0, v___x_821_);
return v___x_822_;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___redArg___boxed(lean_object* v_keys_823_, lean_object* v_vals_824_, lean_object* v_k_825_, lean_object* v_miss_826_, lean_object* v_i_827_){
_start:
{
size_t v_i_boxed_828_; lean_object* v_res_829_; 
v_i_boxed_828_ = lean_unbox_usize(v_i_827_);
lean_dec(v_i_827_);
v_res_829_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___redArg(v_keys_823_, v_vals_824_, v_k_825_, v_miss_826_, v_i_boxed_828_);
lean_dec(v_miss_826_);
lean_dec(v_k_825_);
lean_dec_ref(v_vals_824_);
lean_dec_ref(v_keys_823_);
return v_res_829_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___redArg(lean_object* v_x_830_, size_t v_x_831_, lean_object* v_x_832_){
_start:
{
if (lean_ptr_tag(v_x_830_) == 0)
{
lean_object* v_es_833_; lean_object* v___x_834_; size_t v___x_835_; size_t v___x_836_; lean_object* v_j_837_; lean_object* v___x_838_; 
v_es_833_ = lean_ctor_get(v_x_830_, 0);
v___x_834_ = lean_box(2);
v___x_835_ = ((size_t)31ULL);
v___x_836_ = lean_usize_land(v_x_831_, v___x_835_);
v_j_837_ = lean_usize_to_nat(v___x_836_);
v___x_838_ = lean_array_get_borrowed(v___x_834_, v_es_833_, v_j_837_);
lean_dec(v_j_837_);
switch(lean_obj_tag(v___x_838_))
{
case 0:
{
lean_object* v_key_839_; lean_object* v_val_840_; uint8_t v___x_841_; 
v_key_839_ = lean_ctor_get(v___x_838_, 0);
v_val_840_ = lean_ctor_get(v___x_838_, 1);
v___x_841_ = lean_name_eq(v_x_832_, v_key_839_);
if (v___x_841_ == 0)
{
lean_object* v___x_842_; 
v___x_842_ = lean_box(0);
return v___x_842_;
}
else
{
lean_object* v___x_843_; 
lean_inc(v_val_840_);
v___x_843_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_843_, 0, v_val_840_);
return v___x_843_;
}
}
case 1:
{
lean_object* v_node_844_; size_t v___x_845_; size_t v___x_846_; 
v_node_844_ = lean_ctor_get(v___x_838_, 0);
v___x_845_ = ((size_t)5ULL);
v___x_846_ = lean_usize_shift_right(v_x_831_, v___x_845_);
v_x_830_ = v_node_844_;
v_x_831_ = v___x_846_;
goto _start;
}
case 2:
{
lean_object* v___x_848_; 
v___x_848_ = lean_box(0);
return v___x_848_;
}
default: LEAN_UNREACHABLE();
}
}
else
{
lean_object* v_ks_849_; lean_object* v_vs_850_; lean_object* v___x_851_; size_t v_i_852_; lean_object* v___x_853_; 
v_ks_849_ = lean_ctor_get(v_x_830_, 0);
v_vs_850_ = lean_ctor_get(v_x_830_, 1);
v___x_851_ = lean_box(0);
v_i_852_ = ((size_t)0ULL);
v___x_853_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___redArg(v_ks_849_, v_vs_850_, v_x_832_, v___x_851_, v_i_852_);
return v___x_853_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___redArg___boxed(lean_object* v_x_854_, lean_object* v_x_855_, lean_object* v_x_856_){
_start:
{
size_t v_x_32244__boxed_857_; lean_object* v_res_858_; 
v_x_32244__boxed_857_ = lean_unbox_usize(v_x_855_);
lean_dec(v_x_855_);
v_res_858_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___redArg(v_x_854_, v_x_32244__boxed_857_, v_x_856_);
lean_dec(v_x_856_);
lean_dec_ref(v_x_854_);
return v_res_858_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___redArg(lean_object* v_x_859_, lean_object* v_x_860_){
_start:
{
uint64_t v___y_862_; 
if (lean_obj_tag(v_x_860_) == 0)
{
uint64_t v___x_865_; 
v___x_865_ = 1723ULL;
v___y_862_ = v___x_865_;
goto v___jp_861_;
}
else
{
uint64_t v_hash_866_; 
v_hash_866_ = lean_ctor_get_uint64(v_x_860_, sizeof(void*)*2);
v___y_862_ = v_hash_866_;
goto v___jp_861_;
}
v___jp_861_:
{
size_t v___x_863_; lean_object* v___x_864_; 
v___x_863_ = lean_uint64_to_usize(v___y_862_);
v___x_864_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___redArg(v_x_859_, v___x_863_, v_x_860_);
return v___x_864_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___redArg___boxed(lean_object* v_x_867_, lean_object* v_x_868_){
_start:
{
lean_object* v_res_869_; 
v_res_869_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___redArg(v_x_867_, v_x_868_);
lean_dec(v_x_868_);
lean_dec_ref(v_x_867_);
return v_res_869_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName(lean_object* v_name_873_, lean_object* v_type_874_, lean_object* v_a_875_, lean_object* v_a_876_, lean_object* v_a_877_, lean_object* v_a_878_, lean_object* v_a_879_, lean_object* v_a_880_, lean_object* v_a_881_, lean_object* v_a_882_, lean_object* v_a_883_, lean_object* v_a_884_){
_start:
{
lean_object* v_name_887_; lean_object* v___y_888_; lean_object* v___y_946_; lean_object* v___y_947_; lean_object* v___y_948_; lean_object* v___y_949_; lean_object* v___y_950_; lean_object* v___y_951_; lean_object* v___y_952_; lean_object* v___y_953_; lean_object* v___y_954_; lean_object* v___y_955_; lean_object* v___y_956_; lean_object* v___y_957_; lean_object* v___y_958_; lean_object* v_name_1020_; lean_object* v___y_1021_; lean_object* v___y_1022_; lean_object* v___y_1023_; lean_object* v___y_1024_; lean_object* v___y_1025_; lean_object* v___y_1026_; lean_object* v___y_1027_; lean_object* v___y_1028_; lean_object* v___y_1029_; lean_object* v___y_1030_; lean_object* v___y_1045_; uint8_t v___y_1046_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v_a_877_);
v___y_1045_ = _res.v0;
v___y_1046_ = _res.v1;
}
if (v___y_1046_ == 0)
{
uint8_t v_clean_1056_; 
v_clean_1056_ = lean_ctor_get_uint8(v___y_1045_, sizeof(void*)*19 + 17);
lean_dec(v___y_1045_);
if (v_clean_1056_ == 0)
{
lean_object* v___x_1057_; 
v___x_1057_ = l_Lean_Meta_Grind_getOriginalName_x3f(v_name_873_);
if (lean_obj_tag(v___x_1057_) == 1)
{
lean_object* v_val_1058_; uint8_t v_tag_1059_; 
lean_dec_ref(v_type_874_);
lean_dec(v_name_873_);
v_val_1058_ = lean_ctor_get(v___x_1057_, 0);
lean_inc(v_val_1058_);
lean_dec_ref_known(v___x_1057_, 1);
v_tag_1059_ = 0;
struct lean_results_1 _res = {v_val_1058_, v_tag_1059_};
return _res;
}
else
{
uint8_t v___x_1060_; 
lean_dec(v___x_1057_);
v___x_1060_ = l_Lean_Name_hasMacroScopes(v_name_873_);
if (v___x_1060_ == 0)
{
lean_dec_ref(v_type_874_);
return l_Lean_Core_mkFreshUserName(v_name_873_, v_a_883_, v_a_884_);
}
else
{
lean_object* v___x_1063_; lean_object* v___x_1064_; uint8_t v___x_1065_; 
v___x_1063_ = l_Lean_Name_eraseMacroScopes(v_name_873_);
v___x_1064_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__1));
v___x_1065_ = lean_name_eq(v___x_1063_, v___x_1064_);
if (v___x_1065_ == 0)
{
lean_object* v___x_1066_; uint8_t v___x_1067_; 
v___x_1066_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__1));
v___x_1067_ = lean_name_eq(v___x_1063_, v___x_1066_);
lean_dec(v___x_1063_);
if (v___x_1067_ == 0)
{
uint8_t v_tag_1068_; 
lean_dec_ref(v_type_874_);
v_tag_1068_ = 0;
struct lean_results_1 _res = {v_name_873_, v_tag_1068_};
return _res;
}
else
{
goto v___jp_1047_;
}
}
else
{
lean_dec(v___x_1063_);
goto v___jp_1047_;
}
}
}
}
else
{
uint8_t v___x_1069_; 
v___x_1069_ = l_Lean_Name_hasMacroScopes(v_name_873_);
if (v___x_1069_ == 0)
{
v_name_1020_ = v_name_873_;
v___y_1021_ = v_a_875_;
v___y_1022_ = v_a_876_;
v___y_1023_ = v_a_877_;
v___y_1024_ = v_a_878_;
v___y_1025_ = v_a_879_;
v___y_1026_ = v_a_880_;
v___y_1027_ = v_a_881_;
v___y_1028_ = v_a_882_;
v___y_1029_ = v_a_883_;
v___y_1030_ = v_a_884_;
goto v___jp_1019_;
}
else
{
lean_object* v___x_1070_; lean_object* v___x_1077_; uint8_t v___x_1078_; 
v___x_1070_ = l_Lean_Name_eraseMacroScopes(v_name_873_);
lean_dec(v_name_873_);
v___x_1077_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__1));
v___x_1078_ = lean_name_eq(v___x_1070_, v___x_1077_);
if (v___x_1078_ == 0)
{
lean_object* v___x_1079_; uint8_t v___x_1080_; 
v___x_1079_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___closed__1));
v___x_1080_ = lean_name_eq(v___x_1070_, v___x_1079_);
if (v___x_1080_ == 0)
{
v_name_1020_ = v___x_1070_;
v___y_1021_ = v_a_875_;
v___y_1022_ = v_a_876_;
v___y_1023_ = v_a_877_;
v___y_1024_ = v_a_878_;
v___y_1025_ = v_a_879_;
v___y_1026_ = v_a_880_;
v___y_1027_ = v_a_881_;
v___y_1028_ = v_a_882_;
v___y_1029_ = v_a_883_;
v___y_1030_ = v_a_884_;
goto v___jp_1019_;
}
else
{
goto v___jp_1071_;
}
}
else
{
goto v___jp_1071_;
}
v___jp_1071_:
{
lean_object* v___y_1072_; uint8_t v___y_1073_; 
lean_inc_ref(v_type_874_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_874_, v_a_881_, v_a_882_, v_a_883_, v_a_884_);
v___y_1072_ = _res.v0;
v___y_1073_ = _res.v1;
}
if (v___y_1073_ == 0)
{
uint8_t v___x_1074_; 
v___x_1074_ = lean_unbox(v___y_1072_);
lean_dec(v___y_1072_);
if (v___x_1074_ == 0)
{
v_name_1020_ = v___x_1070_;
v___y_1021_ = v_a_875_;
v___y_1022_ = v_a_876_;
v___y_1023_ = v_a_877_;
v___y_1024_ = v_a_878_;
v___y_1025_ = v_a_879_;
v___y_1026_ = v_a_880_;
v___y_1027_ = v_a_881_;
v___y_1028_ = v_a_882_;
v___y_1029_ = v_a_883_;
v___y_1030_ = v_a_884_;
goto v___jp_1019_;
}
else
{
lean_object* v___x_1075_; 
lean_dec(v___x_1070_);
v___x_1075_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__3));
v_name_1020_ = v___x_1075_;
v___y_1021_ = v_a_875_;
v___y_1022_ = v_a_876_;
v___y_1023_ = v_a_877_;
v___y_1024_ = v_a_878_;
v___y_1025_ = v_a_879_;
v___y_1026_ = v_a_880_;
v___y_1027_ = v_a_881_;
v___y_1028_ = v_a_882_;
v___y_1029_ = v_a_883_;
v___y_1030_ = v_a_884_;
goto v___jp_1019_;
}
}
else
{
uint8_t v_tag_1076_; 
lean_dec(v___x_1070_);
lean_dec_ref(v_type_874_);
v_tag_1076_ = 1;
struct lean_results_1 _res = {v___y_1072_, v_tag_1076_};
return _res;
}
}
}
}
v___jp_1047_:
{
lean_object* v___y_1048_; uint8_t v___y_1049_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_type_874_, v_a_881_, v_a_882_, v_a_883_, v_a_884_);
v___y_1048_ = _res.v0;
v___y_1049_ = _res.v1;
}
if (v___y_1049_ == 0)
{
uint8_t v___x_1050_; 
v___x_1050_ = lean_unbox(v___y_1048_);
lean_dec(v___y_1048_);
if (v___x_1050_ == 0)
{
uint8_t v_tag_1051_; 
v_tag_1051_ = 0;
struct lean_results_1 _res = {v_name_873_, v_tag_1051_};
return _res;
}
else
{
lean_object* v___x_1052_; 
lean_dec(v_name_873_);
v___x_1052_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__3));
return l_Lean_Core_mkFreshUserName(v___x_1052_, v_a_883_, v_a_884_);
}
}
else
{
uint8_t v_tag_1055_; 
lean_dec(v_name_873_);
v_tag_1055_ = 1;
struct lean_results_1 _res = {v___y_1048_, v_tag_1055_};
return _res;
}
}
}
else
{
uint8_t v_tag_1081_; 
lean_dec_ref(v_type_874_);
lean_dec(v_name_873_);
v_tag_1081_ = 1;
struct lean_results_1 _res = {v___y_1045_, v_tag_1081_};
return _res;
}
v___jp_886_:
{
lean_object* v___x_889_; lean_object* v_toGoalState_890_; lean_object* v_clean_891_; lean_object* v_mvarId_892_; lean_object* v___x_894_; uint8_t v_isShared_895_; uint8_t v_isSharedCheck_943_; 
v___x_889_ = lean_st_ref_take(v___y_888_);
v_toGoalState_890_ = lean_ctor_get(v___x_889_, 0);
lean_inc_ref(v_toGoalState_890_);
v_clean_891_ = lean_ctor_get(v_toGoalState_890_, 17);
lean_inc_ref(v_clean_891_);
v_mvarId_892_ = lean_ctor_get(v___x_889_, 1);
v_isSharedCheck_943_ = !lean_is_exclusive(v___x_889_);
if (v_isSharedCheck_943_ == 0)
{
lean_object* v_unused_944_; 
v_unused_944_ = lean_ctor_get(v___x_889_, 0);
lean_dec(v_unused_944_);
v___x_894_ = v___x_889_;
v_isShared_895_ = v_isSharedCheck_943_;
goto v_resetjp_893_;
}
else
{
lean_inc(v_mvarId_892_);
lean_dec(v___x_889_);
v___x_894_ = lean_box(0);
v_isShared_895_ = v_isSharedCheck_943_;
goto v_resetjp_893_;
}
v_resetjp_893_:
{
lean_object* v_nextDeclIdx_896_; lean_object* v_enodeMap_897_; lean_object* v_exprs_898_; lean_object* v_parents_899_; lean_object* v_congrTable_900_; lean_object* v_appMap_901_; lean_object* v_indicesFound_902_; lean_object* v_toProcess_903_; lean_object* v_internalizing_904_; uint8_t v_inconsistent_905_; lean_object* v_nextIdx_906_; lean_object* v_newRawFacts_907_; lean_object* v_facts_908_; lean_object* v_extThms_909_; lean_object* v_numExtInstances_910_; lean_object* v_ematch_911_; lean_object* v_inj_912_; lean_object* v_split_913_; lean_object* v_sstates_914_; lean_object* v_goalStack_915_; uint64_t v_introBase_916_; lean_object* v_numIntros_917_; lean_object* v_relevance_918_; lean_object* v___x_920_; uint8_t v_isShared_921_; uint8_t v_isSharedCheck_941_; 
v_nextDeclIdx_896_ = lean_ctor_get(v_toGoalState_890_, 0);
v_enodeMap_897_ = lean_ctor_get(v_toGoalState_890_, 1);
v_exprs_898_ = lean_ctor_get(v_toGoalState_890_, 2);
v_parents_899_ = lean_ctor_get(v_toGoalState_890_, 3);
v_congrTable_900_ = lean_ctor_get(v_toGoalState_890_, 4);
v_appMap_901_ = lean_ctor_get(v_toGoalState_890_, 5);
v_indicesFound_902_ = lean_ctor_get(v_toGoalState_890_, 6);
v_toProcess_903_ = lean_ctor_get(v_toGoalState_890_, 7);
v_internalizing_904_ = lean_ctor_get(v_toGoalState_890_, 8);
v_inconsistent_905_ = lean_ctor_get_uint8(v_toGoalState_890_, sizeof(void*)*22 + 8);
v_nextIdx_906_ = lean_ctor_get(v_toGoalState_890_, 9);
v_newRawFacts_907_ = lean_ctor_get(v_toGoalState_890_, 10);
v_facts_908_ = lean_ctor_get(v_toGoalState_890_, 11);
v_extThms_909_ = lean_ctor_get(v_toGoalState_890_, 12);
v_numExtInstances_910_ = lean_ctor_get(v_toGoalState_890_, 13);
v_ematch_911_ = lean_ctor_get(v_toGoalState_890_, 14);
v_inj_912_ = lean_ctor_get(v_toGoalState_890_, 15);
v_split_913_ = lean_ctor_get(v_toGoalState_890_, 16);
v_sstates_914_ = lean_ctor_get(v_toGoalState_890_, 18);
v_goalStack_915_ = lean_ctor_get(v_toGoalState_890_, 19);
v_introBase_916_ = lean_ctor_get_uint64(v_toGoalState_890_, sizeof(void*)*22);
v_numIntros_917_ = lean_ctor_get(v_toGoalState_890_, 20);
v_relevance_918_ = lean_ctor_get(v_toGoalState_890_, 21);
v_isSharedCheck_941_ = !lean_is_exclusive(v_toGoalState_890_);
if (v_isSharedCheck_941_ == 0)
{
lean_object* v_unused_942_; 
v_unused_942_ = lean_ctor_get(v_toGoalState_890_, 17);
lean_dec(v_unused_942_);
v___x_920_ = v_toGoalState_890_;
v_isShared_921_ = v_isSharedCheck_941_;
goto v_resetjp_919_;
}
else
{
lean_inc(v_relevance_918_);
lean_inc(v_numIntros_917_);
lean_inc(v_goalStack_915_);
lean_inc(v_sstates_914_);
lean_inc(v_split_913_);
lean_inc(v_inj_912_);
lean_inc(v_ematch_911_);
lean_inc(v_numExtInstances_910_);
lean_inc(v_extThms_909_);
lean_inc(v_facts_908_);
lean_inc(v_newRawFacts_907_);
lean_inc(v_nextIdx_906_);
lean_inc(v_internalizing_904_);
lean_inc(v_toProcess_903_);
lean_inc(v_indicesFound_902_);
lean_inc(v_appMap_901_);
lean_inc(v_congrTable_900_);
lean_inc(v_parents_899_);
lean_inc(v_exprs_898_);
lean_inc(v_enodeMap_897_);
lean_inc(v_nextDeclIdx_896_);
lean_dec(v_toGoalState_890_);
v___x_920_ = lean_box(0);
v_isShared_921_ = v_isSharedCheck_941_;
goto v_resetjp_919_;
}
v_resetjp_919_:
{
lean_object* v_used_922_; lean_object* v_next_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_940_; 
v_used_922_ = lean_ctor_get(v_clean_891_, 0);
v_next_923_ = lean_ctor_get(v_clean_891_, 1);
v_isSharedCheck_940_ = !lean_is_exclusive(v_clean_891_);
if (v_isSharedCheck_940_ == 0)
{
v___x_925_ = v_clean_891_;
v_isShared_926_ = v_isSharedCheck_940_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_next_923_);
lean_inc(v_used_922_);
lean_dec(v_clean_891_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_940_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_927_; lean_object* v___x_928_; lean_object* v___x_930_; 
v___x_927_ = lean_box(0);
lean_inc(v_name_887_);
v___x_928_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0___redArg(v_used_922_, v_name_887_, v___x_927_);
if (v_isShared_926_ == 0)
{
lean_ctor_set(v___x_925_, 0, v___x_928_);
v___x_930_ = v___x_925_;
goto v_reusejp_929_;
}
else
{
lean_object* v_reuseFailAlloc_939_; 
v_reuseFailAlloc_939_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_939_, 0, v___x_928_);
lean_ctor_set(v_reuseFailAlloc_939_, 1, v_next_923_);
v___x_930_ = v_reuseFailAlloc_939_;
goto v_reusejp_929_;
}
v_reusejp_929_:
{
lean_object* v___x_932_; 
if (v_isShared_921_ == 0)
{
lean_ctor_set(v___x_920_, 17, v___x_930_);
v___x_932_ = v___x_920_;
goto v_reusejp_931_;
}
else
{
lean_object* v_reuseFailAlloc_938_; 
v_reuseFailAlloc_938_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_938_, 0, v_nextDeclIdx_896_);
lean_ctor_set(v_reuseFailAlloc_938_, 1, v_enodeMap_897_);
lean_ctor_set(v_reuseFailAlloc_938_, 2, v_exprs_898_);
lean_ctor_set(v_reuseFailAlloc_938_, 3, v_parents_899_);
lean_ctor_set(v_reuseFailAlloc_938_, 4, v_congrTable_900_);
lean_ctor_set(v_reuseFailAlloc_938_, 5, v_appMap_901_);
lean_ctor_set(v_reuseFailAlloc_938_, 6, v_indicesFound_902_);
lean_ctor_set(v_reuseFailAlloc_938_, 7, v_toProcess_903_);
lean_ctor_set(v_reuseFailAlloc_938_, 8, v_internalizing_904_);
lean_ctor_set(v_reuseFailAlloc_938_, 9, v_nextIdx_906_);
lean_ctor_set(v_reuseFailAlloc_938_, 10, v_newRawFacts_907_);
lean_ctor_set(v_reuseFailAlloc_938_, 11, v_facts_908_);
lean_ctor_set(v_reuseFailAlloc_938_, 12, v_extThms_909_);
lean_ctor_set(v_reuseFailAlloc_938_, 13, v_numExtInstances_910_);
lean_ctor_set(v_reuseFailAlloc_938_, 14, v_ematch_911_);
lean_ctor_set(v_reuseFailAlloc_938_, 15, v_inj_912_);
lean_ctor_set(v_reuseFailAlloc_938_, 16, v_split_913_);
lean_ctor_set(v_reuseFailAlloc_938_, 17, v___x_930_);
lean_ctor_set(v_reuseFailAlloc_938_, 18, v_sstates_914_);
lean_ctor_set(v_reuseFailAlloc_938_, 19, v_goalStack_915_);
lean_ctor_set(v_reuseFailAlloc_938_, 20, v_numIntros_917_);
lean_ctor_set(v_reuseFailAlloc_938_, 21, v_relevance_918_);
lean_ctor_set_uint8(v_reuseFailAlloc_938_, sizeof(void*)*22 + 8, v_inconsistent_905_);
lean_ctor_set_uint64(v_reuseFailAlloc_938_, sizeof(void*)*22, v_introBase_916_);
v___x_932_ = v_reuseFailAlloc_938_;
goto v_reusejp_931_;
}
v_reusejp_931_:
{
lean_object* v___x_934_; 
if (v_isShared_895_ == 0)
{
lean_ctor_set(v___x_894_, 0, v___x_932_);
v___x_934_ = v___x_894_;
goto v_reusejp_933_;
}
else
{
lean_object* v_reuseFailAlloc_937_; 
v_reuseFailAlloc_937_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_937_, 0, v___x_932_);
lean_ctor_set(v_reuseFailAlloc_937_, 1, v_mvarId_892_);
v___x_934_ = v_reuseFailAlloc_937_;
goto v_reusejp_933_;
}
v_reusejp_933_:
{
lean_object* v___x_935_; uint8_t v_tag_936_; 
v___x_935_ = lean_st_ref_put(v___y_888_, v___x_934_);
v_tag_936_ = 0;
struct lean_results_1 _res = {v_name_887_, v_tag_936_};
return _res;
}
}
}
}
}
}
}
v___jp_945_:
{
lean_object* v___x_959_; lean_object* v___y_960_; uint8_t v___y_961_; 
v___x_959_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_959_, 0, v___y_948_);
lean_ctor_set(v___x_959_, 1, v___y_958_);
lean_inc(v___y_950_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___redArg(v___y_950_, v___x_959_, v___y_955_);
v___y_960_ = _res.v0;
v___y_961_ = _res.v1;
}
if (v___y_961_ == 0)
{
lean_object* v_fst_962_; lean_object* v_snd_963_; lean_object* v___x_964_; lean_object* v_toGoalState_965_; lean_object* v_clean_966_; lean_object* v_mvarId_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_1016_; 
v_fst_962_ = lean_ctor_get(v___y_960_, 0);
lean_inc(v_fst_962_);
v_snd_963_ = lean_ctor_get(v___y_960_, 1);
lean_inc(v_snd_963_);
lean_dec(v___y_960_);
v___x_964_ = lean_st_ref_take(v___y_955_);
v_toGoalState_965_ = lean_ctor_get(v___x_964_, 0);
lean_inc_ref(v_toGoalState_965_);
v_clean_966_ = lean_ctor_get(v_toGoalState_965_, 17);
lean_inc_ref(v_clean_966_);
v_mvarId_967_ = lean_ctor_get(v___x_964_, 1);
v_isSharedCheck_1016_ = !lean_is_exclusive(v___x_964_);
if (v_isSharedCheck_1016_ == 0)
{
lean_object* v_unused_1017_; 
v_unused_1017_ = lean_ctor_get(v___x_964_, 0);
lean_dec(v_unused_1017_);
v___x_969_ = v___x_964_;
v_isShared_970_ = v_isSharedCheck_1016_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_mvarId_967_);
lean_dec(v___x_964_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_1016_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v_nextDeclIdx_971_; lean_object* v_enodeMap_972_; lean_object* v_exprs_973_; lean_object* v_parents_974_; lean_object* v_congrTable_975_; lean_object* v_appMap_976_; lean_object* v_indicesFound_977_; lean_object* v_toProcess_978_; lean_object* v_internalizing_979_; uint8_t v_inconsistent_980_; lean_object* v_nextIdx_981_; lean_object* v_newRawFacts_982_; lean_object* v_facts_983_; lean_object* v_extThms_984_; lean_object* v_numExtInstances_985_; lean_object* v_ematch_986_; lean_object* v_inj_987_; lean_object* v_split_988_; lean_object* v_sstates_989_; lean_object* v_goalStack_990_; uint64_t v_introBase_991_; lean_object* v_numIntros_992_; lean_object* v_relevance_993_; lean_object* v___x_995_; uint8_t v_isShared_996_; uint8_t v_isSharedCheck_1014_; 
v_nextDeclIdx_971_ = lean_ctor_get(v_toGoalState_965_, 0);
v_enodeMap_972_ = lean_ctor_get(v_toGoalState_965_, 1);
v_exprs_973_ = lean_ctor_get(v_toGoalState_965_, 2);
v_parents_974_ = lean_ctor_get(v_toGoalState_965_, 3);
v_congrTable_975_ = lean_ctor_get(v_toGoalState_965_, 4);
v_appMap_976_ = lean_ctor_get(v_toGoalState_965_, 5);
v_indicesFound_977_ = lean_ctor_get(v_toGoalState_965_, 6);
v_toProcess_978_ = lean_ctor_get(v_toGoalState_965_, 7);
v_internalizing_979_ = lean_ctor_get(v_toGoalState_965_, 8);
v_inconsistent_980_ = lean_ctor_get_uint8(v_toGoalState_965_, sizeof(void*)*22 + 8);
v_nextIdx_981_ = lean_ctor_get(v_toGoalState_965_, 9);
v_newRawFacts_982_ = lean_ctor_get(v_toGoalState_965_, 10);
v_facts_983_ = lean_ctor_get(v_toGoalState_965_, 11);
v_extThms_984_ = lean_ctor_get(v_toGoalState_965_, 12);
v_numExtInstances_985_ = lean_ctor_get(v_toGoalState_965_, 13);
v_ematch_986_ = lean_ctor_get(v_toGoalState_965_, 14);
v_inj_987_ = lean_ctor_get(v_toGoalState_965_, 15);
v_split_988_ = lean_ctor_get(v_toGoalState_965_, 16);
v_sstates_989_ = lean_ctor_get(v_toGoalState_965_, 18);
v_goalStack_990_ = lean_ctor_get(v_toGoalState_965_, 19);
v_introBase_991_ = lean_ctor_get_uint64(v_toGoalState_965_, sizeof(void*)*22);
v_numIntros_992_ = lean_ctor_get(v_toGoalState_965_, 20);
v_relevance_993_ = lean_ctor_get(v_toGoalState_965_, 21);
v_isSharedCheck_1014_ = !lean_is_exclusive(v_toGoalState_965_);
if (v_isSharedCheck_1014_ == 0)
{
lean_object* v_unused_1015_; 
v_unused_1015_ = lean_ctor_get(v_toGoalState_965_, 17);
lean_dec(v_unused_1015_);
v___x_995_ = v_toGoalState_965_;
v_isShared_996_ = v_isSharedCheck_1014_;
goto v_resetjp_994_;
}
else
{
lean_inc(v_relevance_993_);
lean_inc(v_numIntros_992_);
lean_inc(v_goalStack_990_);
lean_inc(v_sstates_989_);
lean_inc(v_split_988_);
lean_inc(v_inj_987_);
lean_inc(v_ematch_986_);
lean_inc(v_numExtInstances_985_);
lean_inc(v_extThms_984_);
lean_inc(v_facts_983_);
lean_inc(v_newRawFacts_982_);
lean_inc(v_nextIdx_981_);
lean_inc(v_internalizing_979_);
lean_inc(v_toProcess_978_);
lean_inc(v_indicesFound_977_);
lean_inc(v_appMap_976_);
lean_inc(v_congrTable_975_);
lean_inc(v_parents_974_);
lean_inc(v_exprs_973_);
lean_inc(v_enodeMap_972_);
lean_inc(v_nextDeclIdx_971_);
lean_dec(v_toGoalState_965_);
v___x_995_ = lean_box(0);
v_isShared_996_ = v_isSharedCheck_1014_;
goto v_resetjp_994_;
}
v_resetjp_994_:
{
lean_object* v_used_997_; lean_object* v_next_998_; lean_object* v___x_1000_; uint8_t v_isShared_1001_; uint8_t v_isSharedCheck_1013_; 
v_used_997_ = lean_ctor_get(v_clean_966_, 0);
v_next_998_ = lean_ctor_get(v_clean_966_, 1);
v_isSharedCheck_1013_ = !lean_is_exclusive(v_clean_966_);
if (v_isSharedCheck_1013_ == 0)
{
v___x_1000_ = v_clean_966_;
v_isShared_1001_ = v_isSharedCheck_1013_;
goto v_resetjp_999_;
}
else
{
lean_inc(v_next_998_);
lean_inc(v_used_997_);
lean_dec(v_clean_966_);
v___x_1000_ = lean_box(0);
v_isShared_1001_ = v_isSharedCheck_1013_;
goto v_resetjp_999_;
}
v_resetjp_999_:
{
lean_object* v___x_1002_; lean_object* v___x_1004_; 
v___x_1002_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0___redArg(v_next_998_, v___y_950_, v_snd_963_);
if (v_isShared_1001_ == 0)
{
lean_ctor_set(v___x_1000_, 1, v___x_1002_);
v___x_1004_ = v___x_1000_;
goto v_reusejp_1003_;
}
else
{
lean_object* v_reuseFailAlloc_1012_; 
v_reuseFailAlloc_1012_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1012_, 0, v_used_997_);
lean_ctor_set(v_reuseFailAlloc_1012_, 1, v___x_1002_);
v___x_1004_ = v_reuseFailAlloc_1012_;
goto v_reusejp_1003_;
}
v_reusejp_1003_:
{
lean_object* v___x_1006_; 
if (v_isShared_996_ == 0)
{
lean_ctor_set(v___x_995_, 17, v___x_1004_);
v___x_1006_ = v___x_995_;
goto v_reusejp_1005_;
}
else
{
lean_object* v_reuseFailAlloc_1011_; 
v_reuseFailAlloc_1011_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_1011_, 0, v_nextDeclIdx_971_);
lean_ctor_set(v_reuseFailAlloc_1011_, 1, v_enodeMap_972_);
lean_ctor_set(v_reuseFailAlloc_1011_, 2, v_exprs_973_);
lean_ctor_set(v_reuseFailAlloc_1011_, 3, v_parents_974_);
lean_ctor_set(v_reuseFailAlloc_1011_, 4, v_congrTable_975_);
lean_ctor_set(v_reuseFailAlloc_1011_, 5, v_appMap_976_);
lean_ctor_set(v_reuseFailAlloc_1011_, 6, v_indicesFound_977_);
lean_ctor_set(v_reuseFailAlloc_1011_, 7, v_toProcess_978_);
lean_ctor_set(v_reuseFailAlloc_1011_, 8, v_internalizing_979_);
lean_ctor_set(v_reuseFailAlloc_1011_, 9, v_nextIdx_981_);
lean_ctor_set(v_reuseFailAlloc_1011_, 10, v_newRawFacts_982_);
lean_ctor_set(v_reuseFailAlloc_1011_, 11, v_facts_983_);
lean_ctor_set(v_reuseFailAlloc_1011_, 12, v_extThms_984_);
lean_ctor_set(v_reuseFailAlloc_1011_, 13, v_numExtInstances_985_);
lean_ctor_set(v_reuseFailAlloc_1011_, 14, v_ematch_986_);
lean_ctor_set(v_reuseFailAlloc_1011_, 15, v_inj_987_);
lean_ctor_set(v_reuseFailAlloc_1011_, 16, v_split_988_);
lean_ctor_set(v_reuseFailAlloc_1011_, 17, v___x_1004_);
lean_ctor_set(v_reuseFailAlloc_1011_, 18, v_sstates_989_);
lean_ctor_set(v_reuseFailAlloc_1011_, 19, v_goalStack_990_);
lean_ctor_set(v_reuseFailAlloc_1011_, 20, v_numIntros_992_);
lean_ctor_set(v_reuseFailAlloc_1011_, 21, v_relevance_993_);
lean_ctor_set_uint8(v_reuseFailAlloc_1011_, sizeof(void*)*22 + 8, v_inconsistent_980_);
lean_ctor_set_uint64(v_reuseFailAlloc_1011_, sizeof(void*)*22, v_introBase_991_);
v___x_1006_ = v_reuseFailAlloc_1011_;
goto v_reusejp_1005_;
}
v_reusejp_1005_:
{
lean_object* v___x_1008_; 
if (v_isShared_970_ == 0)
{
lean_ctor_set(v___x_969_, 0, v___x_1006_);
v___x_1008_ = v___x_969_;
goto v_reusejp_1007_;
}
else
{
lean_object* v_reuseFailAlloc_1010_; 
v_reuseFailAlloc_1010_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1010_, 0, v___x_1006_);
lean_ctor_set(v_reuseFailAlloc_1010_, 1, v_mvarId_967_);
v___x_1008_ = v_reuseFailAlloc_1010_;
goto v_reusejp_1007_;
}
v_reusejp_1007_:
{
lean_object* v___x_1009_; 
v___x_1009_ = lean_st_ref_put(v___y_955_, v___x_1008_);
v_name_887_ = v_fst_962_;
v___y_888_ = v___y_955_;
goto v___jp_886_;
}
}
}
}
}
}
}
else
{
uint8_t v_tag_1018_; 
lean_dec(v___y_950_);
v_tag_1018_ = 1;
struct lean_results_1 _res = {v___y_960_, v_tag_1018_};
return _res;
}
}
v___jp_1019_:
{
lean_object* v___x_1031_; lean_object* v_toGoalState_1032_; lean_object* v_clean_1033_; lean_object* v_used_1034_; uint8_t v___x_1035_; 
v___x_1031_ = lean_st_ref_get(v___y_1021_);
v_toGoalState_1032_ = lean_ctor_get(v___x_1031_, 0);
lean_inc_ref(v_toGoalState_1032_);
lean_dec(v___x_1031_);
v_clean_1033_ = lean_ctor_get(v_toGoalState_1032_, 17);
lean_inc_ref(v_clean_1033_);
lean_dec_ref(v_toGoalState_1032_);
v_used_1034_ = lean_ctor_get(v_clean_1033_, 0);
lean_inc_ref(v_used_1034_);
lean_dec_ref(v_clean_1033_);
v___x_1035_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___redArg(v_used_1034_, v_name_1020_);
lean_dec_ref(v_used_1034_);
if (v___x_1035_ == 0)
{
lean_dec_ref(v_type_874_);
v_name_887_ = v_name_1020_;
v___y_888_ = v___y_1021_;
goto v___jp_886_;
}
else
{
lean_object* v___y_1036_; uint8_t v___y_1037_; 
lean_inc(v_name_1020_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName(v_name_1020_, v_type_874_, v___y_1027_, v___y_1028_, v___y_1029_, v___y_1030_);
v___y_1036_ = _res.v0;
v___y_1037_ = _res.v1;
}
if (v___y_1037_ == 0)
{
lean_object* v___x_1038_; lean_object* v_toGoalState_1039_; lean_object* v_clean_1040_; lean_object* v_next_1041_; lean_object* v___x_1042_; 
v___x_1038_ = lean_st_ref_get(v___y_1021_);
v_toGoalState_1039_ = lean_ctor_get(v___x_1038_, 0);
lean_inc_ref(v_toGoalState_1039_);
lean_dec(v___x_1038_);
v_clean_1040_ = lean_ctor_get(v_toGoalState_1039_, 17);
lean_inc_ref(v_clean_1040_);
lean_dec_ref(v_toGoalState_1039_);
v_next_1041_ = lean_ctor_get(v_clean_1040_, 1);
lean_inc_ref(v_next_1041_);
lean_dec_ref(v_clean_1040_);
v___x_1042_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___redArg(v_next_1041_, v___y_1036_);
lean_dec_ref(v_next_1041_);
if (lean_obj_tag(v___x_1042_) == 1)
{
lean_object* v_val_1043_; 
v_val_1043_ = lean_ctor_get(v___x_1042_, 0);
lean_inc(v_val_1043_);
lean_dec_ref_known(v___x_1042_, 1);
v___y_946_ = v___y_1030_;
v___y_947_ = v___y_1027_;
v___y_948_ = v_name_1020_;
v___y_949_ = v___y_1025_;
v___y_950_ = v___y_1036_;
v___y_951_ = v___y_1023_;
v___y_952_ = v___y_1026_;
v___y_953_ = v___y_1029_;
v___y_954_ = v___y_1024_;
v___y_955_ = v___y_1021_;
v___y_956_ = v___y_1022_;
v___y_957_ = v___y_1028_;
v___y_958_ = v_val_1043_;
goto v___jp_945_;
}
else
{
lean_object* v___x_1044_; 
lean_dec(v___x_1042_);
v___x_1044_ = lean_unsigned_to_nat(1u);
v___y_946_ = v___y_1030_;
v___y_947_ = v___y_1027_;
v___y_948_ = v_name_1020_;
v___y_949_ = v___y_1025_;
v___y_950_ = v___y_1036_;
v___y_951_ = v___y_1023_;
v___y_952_ = v___y_1026_;
v___y_953_ = v___y_1029_;
v___y_954_ = v___y_1024_;
v___y_955_ = v___y_1021_;
v___y_956_ = v___y_1022_;
v___y_957_ = v___y_1028_;
v___y_958_ = v___x_1044_;
goto v___jp_945_;
}
}
else
{
lean_dec(v_name_1020_);
struct lean_results_1 _res = {v___y_1036_, v___y_1037_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName___boxed(lean_object* v_name_1082_, lean_object* v_type_1083_, lean_object* v_a_1084_, lean_object* v_a_1085_, lean_object* v_a_1086_, lean_object* v_a_1087_, lean_object* v_a_1088_, lean_object* v_a_1089_, lean_object* v_a_1090_, lean_object* v_a_1091_, lean_object* v_a_1092_, lean_object* v_a_1093_, lean_object* v_a_1094_){
_start:
{
lean_object* v_res_1095_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName(v_name_1082_, v_type_1083_, v_a_1084_, v_a_1085_, v_a_1086_, v_a_1087_, v_a_1088_, v_a_1089_, v_a_1090_, v_a_1091_, v_a_1092_, v_a_1093_);
v_res_1095_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1095_, 0, _res.v0);
}
lean_dec(v_a_1093_);
lean_dec_ref(v_a_1092_);
lean_dec(v_a_1091_);
lean_dec_ref(v_a_1090_);
lean_dec(v_a_1089_);
lean_dec_ref(v_a_1088_);
lean_dec(v_a_1087_);
lean_dec_ref(v_a_1086_);
lean_dec(v_a_1085_);
lean_dec(v_a_1084_);
return v_res_1095_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0(lean_object* v_00_u03b2_1096_, lean_object* v_x_1097_, lean_object* v_x_1098_, lean_object* v_x_1099_){
_start:
{
lean_object* v___x_1100_; 
v___x_1100_ = l_Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0___redArg(v_x_1097_, v_x_1098_, v_x_1099_);
return v___x_1100_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1(lean_object* v_00_u03b2_1101_, lean_object* v_x_1102_, lean_object* v_x_1103_){
_start:
{
uint8_t v___x_1104_; 
v___x_1104_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___redArg(v_x_1102_, v_x_1103_);
return v___x_1104_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1___boxed(lean_object* v_00_u03b2_1105_, lean_object* v_x_1106_, lean_object* v_x_1107_){
_start:
{
uint8_t v_res_1108_; lean_object* v_r_1109_; 
v_res_1108_ = l_Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1(v_00_u03b2_1105_, v_x_1106_, v_x_1107_);
lean_dec(v_x_1107_);
lean_dec_ref(v_x_1106_);
v_r_1109_ = lean_box(v_res_1108_);
return v_r_1109_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2(lean_object* v_a_1110_, lean_object* v_inst_1111_, lean_object* v_a_1112_, lean_object* v___y_1113_, lean_object* v___y_1114_, lean_object* v___y_1115_, lean_object* v___y_1116_, lean_object* v___y_1117_, lean_object* v___y_1118_, lean_object* v___y_1119_, lean_object* v___y_1120_, lean_object* v___y_1121_, lean_object* v___y_1122_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___redArg(v_a_1110_, v_a_1112_, v___y_1113_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2___boxed(lean_object* v_a_1126_, lean_object* v_inst_1127_, lean_object* v_a_1128_, lean_object* v___y_1129_, lean_object* v___y_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_){
_start:
{
lean_object* v_res_1140_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__2(v_a_1126_, v_inst_1127_, v_a_1128_, v___y_1129_, v___y_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_);
v_res_1140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1140_, 0, _res.v0);
}
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec_ref(v___y_1131_);
lean_dec(v___y_1130_);
lean_dec(v___y_1129_);
return v_res_1140_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3(lean_object* v_00_u03b2_1141_, lean_object* v_x_1142_, lean_object* v_x_1143_){
_start:
{
lean_object* v___x_1144_; 
v___x_1144_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___redArg(v_x_1142_, v_x_1143_);
return v___x_1144_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3___boxed(lean_object* v_00_u03b2_1145_, lean_object* v_x_1146_, lean_object* v_x_1147_){
_start:
{
lean_object* v_res_1148_; 
v_res_1148_ = l_Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3(v_00_u03b2_1145_, v_x_1146_, v_x_1147_);
lean_dec(v_x_1147_);
lean_dec_ref(v_x_1146_);
return v_res_1148_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0(lean_object* v_00_u03b2_1149_, lean_object* v_x_1150_, size_t v_x_1151_, size_t v_x_1152_, lean_object* v_x_1153_, lean_object* v_x_1154_){
_start:
{
lean_object* v___x_1155_; 
v___x_1155_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg(v_x_1150_, v_x_1151_, v_x_1152_, v_x_1153_, v_x_1154_);
return v___x_1155_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___boxed(lean_object* v_00_u03b2_1156_, lean_object* v_x_1157_, lean_object* v_x_1158_, lean_object* v_x_1159_, lean_object* v_x_1160_, lean_object* v_x_1161_){
_start:
{
size_t v_x_32683__boxed_1162_; size_t v_x_32684__boxed_1163_; lean_object* v_res_1164_; 
v_x_32683__boxed_1162_ = lean_unbox_usize(v_x_1158_);
lean_dec(v_x_1158_);
v_x_32684__boxed_1163_ = lean_unbox_usize(v_x_1159_);
lean_dec(v_x_1159_);
v_res_1164_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0(v_00_u03b2_1156_, v_x_1157_, v_x_32683__boxed_1162_, v_x_32684__boxed_1163_, v_x_1160_, v_x_1161_);
return v_res_1164_;
}
}
LEAN_EXPORT uint8_t l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2(lean_object* v_00_u03b2_1165_, lean_object* v_x_1166_, size_t v_x_1167_, lean_object* v_x_1168_){
_start:
{
uint8_t v___x_1169_; 
v___x_1169_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___redArg(v_x_1166_, v_x_1167_, v_x_1168_);
return v___x_1169_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2___boxed(lean_object* v_00_u03b2_1170_, lean_object* v_x_1171_, lean_object* v_x_1172_, lean_object* v_x_1173_){
_start:
{
size_t v_x_32700__boxed_1174_; uint8_t v_res_1175_; lean_object* v_r_1176_; 
v_x_32700__boxed_1174_ = lean_unbox_usize(v_x_1172_);
lean_dec(v_x_1172_);
v_res_1175_ = l_Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2(v_00_u03b2_1170_, v_x_1171_, v_x_32700__boxed_1174_, v_x_1173_);
lean_dec(v_x_1173_);
lean_dec_ref(v_x_1171_);
v_r_1176_ = lean_box(v_res_1175_);
return v_r_1176_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5(lean_object* v_00_u03b2_1177_, lean_object* v_x_1178_, size_t v_x_1179_, lean_object* v_x_1180_){
_start:
{
lean_object* v___x_1181_; 
v___x_1181_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___redArg(v_x_1178_, v_x_1179_, v_x_1180_);
return v___x_1181_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5___boxed(lean_object* v_00_u03b2_1182_, lean_object* v_x_1183_, lean_object* v_x_1184_, lean_object* v_x_1185_){
_start:
{
size_t v_x_32711__boxed_1186_; lean_object* v_res_1187_; 
v_x_32711__boxed_1186_ = lean_unbox_usize(v_x_1184_);
lean_dec(v_x_1184_);
v_res_1187_ = l_Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5(v_00_u03b2_1182_, v_x_1183_, v_x_32711__boxed_1186_, v_x_1185_);
lean_dec(v_x_1185_);
lean_dec_ref(v_x_1183_);
return v_res_1187_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1(lean_object* v_00_u03b2_1188_, lean_object* v_n_1189_, lean_object* v_k_1190_, lean_object* v_v_1191_){
_start:
{
lean_object* v___x_1192_; 
v___x_1192_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1___redArg(v_n_1189_, v_k_1190_, v_v_1191_);
return v___x_1192_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2(lean_object* v_00_u03b2_1193_, size_t v_depth_1194_, lean_object* v_keys_1195_, lean_object* v_vals_1196_, lean_object* v_heq_1197_, lean_object* v_i_1198_, lean_object* v_entries_1199_){
_start:
{
lean_object* v___x_1200_; 
v___x_1200_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___redArg(v_depth_1194_, v_keys_1195_, v_vals_1196_, v_i_1198_, v_entries_1199_);
return v___x_1200_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b2_1201_, lean_object* v_depth_1202_, lean_object* v_keys_1203_, lean_object* v_vals_1204_, lean_object* v_heq_1205_, lean_object* v_i_1206_, lean_object* v_entries_1207_){
_start:
{
size_t v_depth_boxed_1208_; lean_object* v_res_1209_; 
v_depth_boxed_1208_ = lean_unbox_usize(v_depth_1202_);
lean_dec(v_depth_1202_);
v_res_1209_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__2(v_00_u03b2_1201_, v_depth_boxed_1208_, v_keys_1203_, v_vals_1204_, v_heq_1205_, v_i_1206_, v_entries_1207_);
lean_dec_ref(v_vals_1204_);
lean_dec_ref(v_keys_1203_);
return v_res_1209_;
}
}
LEAN_EXPORT uint8_t l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5(lean_object* v_00_u03b2_1210_, lean_object* v_keys_1211_, lean_object* v_vals_1212_, lean_object* v_heq_1213_, lean_object* v_k_1214_, uint8_t v_miss_1215_, size_t v_i_1216_){
_start:
{
uint8_t v___x_1217_; 
v___x_1217_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___redArg(v_keys_1211_, v_k_1214_, v_miss_1215_, v_i_1216_);
return v___x_1217_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5___boxed(lean_object* v_00_u03b2_1218_, lean_object* v_keys_1219_, lean_object* v_vals_1220_, lean_object* v_heq_1221_, lean_object* v_k_1222_, lean_object* v_miss_1223_, lean_object* v_i_1224_){
_start:
{
uint8_t v_miss_boxed_1225_; size_t v_i_boxed_1226_; uint8_t v_res_1227_; lean_object* v_r_1228_; 
v_miss_boxed_1225_ = lean_unbox(v_miss_1223_);
v_i_boxed_1226_ = lean_unbox_usize(v_i_1224_);
lean_dec(v_i_1224_);
v_res_1227_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_containsAux___at___00Lean_PersistentHashMap_contains___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__1_spec__2_spec__5(v_00_u03b2_1218_, v_keys_1219_, v_vals_1220_, v_heq_1221_, v_k_1222_, v_miss_boxed_1225_, v_i_boxed_1226_);
lean_dec(v_k_1222_);
lean_dec_ref(v_vals_1220_);
lean_dec_ref(v_keys_1219_);
v_r_1228_ = lean_box(v_res_1227_);
return v_r_1228_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9(lean_object* v_00_u03b2_1229_, lean_object* v_keys_1230_, lean_object* v_vals_1231_, lean_object* v_heq_1232_, lean_object* v_k_1233_, lean_object* v_miss_1234_, size_t v_i_1235_){
_start:
{
lean_object* v___x_1236_; 
v___x_1236_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___redArg(v_keys_1230_, v_vals_1231_, v_k_1233_, v_miss_1234_, v_i_1235_);
return v___x_1236_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9___boxed(lean_object* v_00_u03b2_1237_, lean_object* v_keys_1238_, lean_object* v_vals_1239_, lean_object* v_heq_1240_, lean_object* v_k_1241_, lean_object* v_miss_1242_, lean_object* v_i_1243_){
_start:
{
size_t v_i_boxed_1244_; lean_object* v_res_1245_; 
v_i_boxed_1244_ = lean_unbox_usize(v_i_1243_);
lean_dec(v_i_1243_);
v_res_1245_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_lookupCollision_go___at___00Lean_PersistentHashMap_findAux___at___00Lean_PersistentHashMap_find_x3f___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__3_spec__5_spec__9(v_00_u03b2_1237_, v_keys_1238_, v_vals_1239_, v_heq_1240_, v_k_1241_, v_miss_1242_, v_i_boxed_1244_);
lean_dec(v_miss_1242_);
lean_dec(v_k_1241_);
lean_dec_ref(v_vals_1239_);
lean_dec_ref(v_keys_1238_);
return v_res_1245_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1_spec__5(lean_object* v_00_u03b2_1246_, lean_object* v_x_1247_, lean_object* v_x_1248_, lean_object* v_x_1249_, lean_object* v_x_1250_){
_start:
{
lean_object* v___x_1251_; 
v___x_1251_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0_spec__1_spec__5___redArg(v_x_1247_, v_x_1248_, v_x_1249_, v_x_1250_);
return v___x_1251_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0_spec__0(lean_object* v_msgData_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
lean_object* v___x_1258_; lean_object* v_env_1259_; uint8_t v___x_1260_; lean_object* v_env_1261_; lean_object* v___x_1262_; lean_object* v_toCold_1263_; lean_object* v_mctx_1264_; lean_object* v_lctx_1265_; lean_object* v_options_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; uint8_t v_tag_1269_; 
v___x_1258_ = lean_st_ref_get(v___y_1256_);
v_env_1259_ = lean_ctor_get(v___x_1258_, 0);
lean_inc_ref(v_env_1259_);
lean_dec(v___x_1258_);
v___x_1260_ = 0;
v_env_1261_ = l_Lean_Environment_setRecordingDeps(v_env_1259_, v___x_1260_);
v___x_1262_ = lean_st_ref_get(v___y_1254_);
v_toCold_1263_ = lean_ctor_get(v___y_1255_, 0);
v_mctx_1264_ = lean_ctor_get(v___x_1262_, 0);
lean_inc_ref(v_mctx_1264_);
lean_dec(v___x_1262_);
v_lctx_1265_ = lean_ctor_get(v___y_1253_, 2);
v_options_1266_ = lean_ctor_get(v_toCold_1263_, 2);
lean_inc_ref(v_options_1266_);
lean_inc_ref(v_lctx_1265_);
v___x_1267_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1267_, 0, v_env_1261_);
lean_ctor_set(v___x_1267_, 1, v_mctx_1264_);
lean_ctor_set(v___x_1267_, 2, v_lctx_1265_);
lean_ctor_set(v___x_1267_, 3, v_options_1266_);
v___x_1268_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_1268_, 0, v___x_1267_);
lean_ctor_set(v___x_1268_, 1, v_msgData_1252_);
v_tag_1269_ = 0;
struct lean_results_1 _res = {v___x_1268_, v_tag_1269_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0_spec__0___boxed(lean_object* v_msgData_1270_, lean_object* v___y_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_){
_start:
{
lean_object* v_res_1276_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0_spec__0(v_msgData_1270_, v___y_1271_, v___y_1272_, v___y_1273_, v___y_1274_);
v_res_1276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1276_, 0, _res.v0);
}
lean_dec(v___y_1274_);
lean_dec_ref(v___y_1273_);
lean_dec(v___y_1272_);
lean_dec_ref(v___y_1271_);
return v_res_1276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___redArg(lean_object* v_msg_1277_, lean_object* v___y_1278_, lean_object* v___y_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_){
_start:
{
lean_object* v_ref_1283_; lean_object* v___y_1284_; uint8_t v___y_1285_; lean_object* v___x_1286_; uint8_t v_tag_1287_; 
v_ref_1283_ = lean_ctor_get(v___y_1280_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0_spec__0(v_msg_1277_, v___y_1278_, v___y_1279_, v___y_1280_, v___y_1281_);
v___y_1284_ = _res.v0;
v___y_1285_ = _res.v1;
}
lean_inc(v_ref_1283_);
v___x_1286_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1286_, 0, v_ref_1283_);
lean_ctor_set(v___x_1286_, 1, v___y_1284_);
v_tag_1287_ = 1;
struct lean_results_1 _res = {v___x_1286_, v_tag_1287_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___redArg___boxed(lean_object* v_msg_1288_, lean_object* v___y_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_){
_start:
{
lean_object* v_res_1294_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___redArg(v_msg_1288_, v___y_1289_, v___y_1290_, v___y_1291_, v___y_1292_);
v_res_1294_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1294_, 0, _res.v0);
}
lean_dec(v___y_1292_);
lean_dec_ref(v___y_1291_);
lean_dec(v___y_1290_);
lean_dec_ref(v___y_1289_);
return v_res_1294_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__1(void){
_start:
{
lean_object* v___x_1296_; lean_object* v___x_1297_; 
v___x_1296_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__0));
v___x_1297_ = l_Lean_stringToMessageData(v___x_1296_);
return v___x_1297_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1(lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_, lean_object* v_a_1302_, lean_object* v_a_1303_, lean_object* v_a_1304_, lean_object* v_a_1305_, lean_object* v_a_1306_, lean_object* v_a_1307_){
_start:
{
lean_object* v_fst_1310_; lean_object* v_snd_1311_; lean_object* v___y_1312_; lean_object* v___y_1313_; lean_object* v___y_1314_; lean_object* v___y_1315_; lean_object* v___y_1316_; lean_object* v___y_1317_; lean_object* v___y_1318_; lean_object* v___y_1319_; lean_object* v___y_1320_; lean_object* v___y_1321_; lean_object* v___x_1347_; lean_object* v_mvarId_1348_; lean_object* v___y_1349_; uint8_t v___y_1350_; 
v___x_1347_ = lean_st_ref_get(v_a_1298_);
v_mvarId_1348_ = lean_ctor_get(v___x_1347_, 1);
lean_inc(v_mvarId_1348_);
lean_dec(v___x_1347_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_1348_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_);
v___y_1349_ = _res.v0;
v___y_1350_ = _res.v1;
}
if (v___y_1350_ == 0)
{
switch(lean_obj_tag(v___y_1349_))
{
case 7:
{
lean_object* v_binderName_1351_; lean_object* v_binderType_1352_; 
v_binderName_1351_ = lean_ctor_get(v___y_1349_, 0);
lean_inc(v_binderName_1351_);
v_binderType_1352_ = lean_ctor_get(v___y_1349_, 1);
lean_inc_ref(v_binderType_1352_);
lean_dec_ref_known(v___y_1349_, 3);
v_fst_1310_ = v_binderName_1351_;
v_snd_1311_ = v_binderType_1352_;
v___y_1312_ = v_a_1298_;
v___y_1313_ = v_a_1299_;
v___y_1314_ = v_a_1300_;
v___y_1315_ = v_a_1301_;
v___y_1316_ = v_a_1302_;
v___y_1317_ = v_a_1303_;
v___y_1318_ = v_a_1304_;
v___y_1319_ = v_a_1305_;
v___y_1320_ = v_a_1306_;
v___y_1321_ = v_a_1307_;
goto v___jp_1309_;
}
case 8:
{
lean_object* v_declName_1353_; lean_object* v_type_1354_; 
v_declName_1353_ = lean_ctor_get(v___y_1349_, 0);
lean_inc(v_declName_1353_);
v_type_1354_ = lean_ctor_get(v___y_1349_, 1);
lean_inc_ref(v_type_1354_);
lean_dec_ref_known(v___y_1349_, 4);
v_fst_1310_ = v_declName_1353_;
v_snd_1311_ = v_type_1354_;
v___y_1312_ = v_a_1298_;
v___y_1313_ = v_a_1299_;
v___y_1314_ = v_a_1300_;
v___y_1315_ = v_a_1301_;
v___y_1316_ = v_a_1302_;
v___y_1317_ = v_a_1303_;
v___y_1318_ = v_a_1304_;
v___y_1319_ = v_a_1305_;
v___y_1320_ = v_a_1306_;
v___y_1321_ = v_a_1307_;
goto v___jp_1309_;
}
default: 
{
lean_object* v___x_1355_; lean_object* v___y_1356_; uint8_t v___y_1357_; uint8_t v_tag_1358_; 
lean_dec(v___y_1349_);
v___x_1355_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__1, &l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___closed__1);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___redArg(v___x_1355_, v_a_1304_, v_a_1305_, v_a_1306_, v_a_1307_);
v___y_1356_ = _res.v0;
v___y_1357_ = _res.v1;
}
v_tag_1358_ = 1;
struct lean_results_1 _res = {v___y_1356_, v_tag_1358_};
return _res;
}
}
}
else
{
uint8_t v_tag_1359_; 
v_tag_1359_ = 1;
struct lean_results_1 _res = {v___y_1349_, v_tag_1359_};
return _res;
}
v___jp_1309_:
{
lean_object* v___y_1322_; uint8_t v___y_1323_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName(v_fst_1310_, v_snd_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___y_1322_ = _res.v0;
v___y_1323_ = _res.v1;
}
if (v___y_1323_ == 0)
{
lean_object* v___x_1324_; lean_object* v_mvarId_1325_; lean_object* v___y_1326_; uint8_t v___y_1327_; 
v___x_1324_ = lean_st_ref_get(v___y_1312_);
v_mvarId_1325_ = lean_ctor_get(v___x_1324_, 1);
lean_inc(v_mvarId_1325_);
lean_dec(v___x_1324_);
{
struct lean_results_1 _res = l_Lean_MVarId_intro(v_mvarId_1325_, v___y_1322_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_);
v___y_1326_ = _res.v0;
v___y_1327_ = _res.v1;
}
if (v___y_1327_ == 0)
{
lean_object* v_fst_1328_; lean_object* v_snd_1329_; lean_object* v___x_1330_; lean_object* v_toGoalState_1331_; lean_object* v___x_1333_; uint8_t v_isShared_1334_; uint8_t v_isSharedCheck_1343_; 
v_fst_1328_ = lean_ctor_get(v___y_1326_, 0);
lean_inc(v_fst_1328_);
v_snd_1329_ = lean_ctor_get(v___y_1326_, 1);
lean_inc(v_snd_1329_);
lean_dec(v___y_1326_);
v___x_1330_ = lean_st_ref_take(v___y_1312_);
v_toGoalState_1331_ = lean_ctor_get(v___x_1330_, 0);
v_isSharedCheck_1343_ = !lean_is_exclusive(v___x_1330_);
if (v_isSharedCheck_1343_ == 0)
{
lean_object* v_unused_1344_; 
v_unused_1344_ = lean_ctor_get(v___x_1330_, 1);
lean_dec(v_unused_1344_);
v___x_1333_ = v___x_1330_;
v_isShared_1334_ = v_isSharedCheck_1343_;
goto v_resetjp_1332_;
}
else
{
lean_inc(v_toGoalState_1331_);
lean_dec(v___x_1330_);
v___x_1333_ = lean_box(0);
v_isShared_1334_ = v_isSharedCheck_1343_;
goto v_resetjp_1332_;
}
v_resetjp_1332_:
{
lean_object* v___x_1336_; 
if (v_isShared_1334_ == 0)
{
lean_ctor_set(v___x_1333_, 1, v_snd_1329_);
v___x_1336_ = v___x_1333_;
goto v_reusejp_1335_;
}
else
{
lean_object* v_reuseFailAlloc_1342_; 
v_reuseFailAlloc_1342_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1342_, 0, v_toGoalState_1331_);
lean_ctor_set(v_reuseFailAlloc_1342_, 1, v_snd_1329_);
v___x_1336_ = v_reuseFailAlloc_1342_;
goto v_reusejp_1335_;
}
v_reusejp_1335_:
{
lean_object* v___x_1337_; lean_object* v___y_1338_; uint8_t v___y_1339_; 
v___x_1337_ = lean_st_ref_put(v___y_1312_, v___x_1336_);
lean_inc(v_fst_1328_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_registerFVarAnchor___redArg(v_fst_1328_, v___y_1312_, v___y_1314_, v___y_1315_);
v___y_1338_ = _res.v0;
v___y_1339_ = _res.v1;
}
if (v___y_1339_ == 0)
{
uint8_t v_tag_1340_; 
lean_dec(v___y_1338_);
v_tag_1340_ = 0;
struct lean_results_1 _res = {v_fst_1328_, v_tag_1340_};
return _res;
}
else
{
uint8_t v_tag_1341_; 
lean_dec(v_fst_1328_);
v_tag_1341_ = 1;
struct lean_results_1 _res = {v___y_1338_, v_tag_1341_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1345_; 
v_tag_1345_ = 1;
struct lean_results_1 _res = {v___y_1326_, v_tag_1345_};
return _res;
}
}
else
{
uint8_t v_tag_1346_; 
v_tag_1346_ = 1;
struct lean_results_1 _res = {v___y_1322_, v_tag_1346_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1___boxed(lean_object* v_a_1360_, lean_object* v_a_1361_, lean_object* v_a_1362_, lean_object* v_a_1363_, lean_object* v_a_1364_, lean_object* v_a_1365_, lean_object* v_a_1366_, lean_object* v_a_1367_, lean_object* v_a_1368_, lean_object* v_a_1369_, lean_object* v_a_1370_){
_start:
{
lean_object* v_res_1371_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1(v_a_1360_, v_a_1361_, v_a_1362_, v_a_1363_, v_a_1364_, v_a_1365_, v_a_1366_, v_a_1367_, v_a_1368_, v_a_1369_);
v_res_1371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1371_, 0, _res.v0);
}
lean_dec(v_a_1369_);
lean_dec_ref(v_a_1368_);
lean_dec(v_a_1367_);
lean_dec_ref(v_a_1366_);
lean_dec(v_a_1365_);
lean_dec_ref(v_a_1364_);
lean_dec(v_a_1363_);
lean_dec_ref(v_a_1362_);
lean_dec(v_a_1361_);
lean_dec(v_a_1360_);
return v_res_1371_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0(lean_object* v_00_u03b1_1372_, lean_object* v_msg_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___redArg(v_msg_1373_, v___y_1380_, v___y_1381_, v___y_1382_, v___y_1383_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0___boxed(lean_object* v_00_u03b1_1387_, lean_object* v_msg_1388_, lean_object* v___y_1389_, lean_object* v___y_1390_, lean_object* v___y_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_, lean_object* v___y_1396_, lean_object* v___y_1397_, lean_object* v___y_1398_, lean_object* v___y_1399_){
_start:
{
lean_object* v_res_1400_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1_spec__0(v_00_u03b1_1387_, v_msg_1388_, v___y_1389_, v___y_1390_, v___y_1391_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, v___y_1396_, v___y_1397_, v___y_1398_);
v_res_1400_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1400_, 0, _res.v0);
}
lean_dec(v___y_1398_);
lean_dec_ref(v___y_1397_);
lean_dec(v___y_1396_);
lean_dec_ref(v___y_1395_);
lean_dec(v___y_1394_);
lean_dec_ref(v___y_1393_);
lean_dec(v___y_1392_);
lean_dec_ref(v___y_1391_);
lean_dec(v___y_1390_);
lean_dec(v___y_1389_);
return v_res_1400_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg___lam__0(lean_object* v_x_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_){
_start:
{
lean_object* v___x_1413_; 
lean_inc(v___y_1407_);
lean_inc_ref(v___y_1406_);
lean_inc(v___y_1405_);
lean_inc_ref(v___y_1404_);
lean_inc(v___y_1403_);
lean_inc(v___y_1402_);
v___x_1413_ = lean_apply_11(v_x_1401_, v___y_1402_, v___y_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1413_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1413_);
lean_dec_ref(v___x_1413_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg___lam__0___boxed(lean_object* v_x_1414_, lean_object* v___y_1415_, lean_object* v___y_1416_, lean_object* v___y_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_, lean_object* v___y_1423_, lean_object* v___y_1424_, lean_object* v___y_1425_){
_start:
{
lean_object* v_res_1426_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg___lam__0(v_x_1414_, v___y_1415_, v___y_1416_, v___y_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_, v___y_1422_, v___y_1423_, v___y_1424_);
v_res_1426_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1426_, 0, _res.v0);
}
lean_dec(v___y_1420_);
lean_dec_ref(v___y_1419_);
lean_dec(v___y_1418_);
lean_dec_ref(v___y_1417_);
lean_dec(v___y_1416_);
lean_dec(v___y_1415_);
return v_res_1426_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(lean_object* v_mvarId_1427_, lean_object* v_x_1428_, lean_object* v___y_1429_, lean_object* v___y_1430_, lean_object* v___y_1431_, lean_object* v___y_1432_, lean_object* v___y_1433_, lean_object* v___y_1434_, lean_object* v___y_1435_, lean_object* v___y_1436_, lean_object* v___y_1437_, lean_object* v___y_1438_){
_start:
{
lean_object* v___f_1440_; lean_object* v___y_1441_; uint8_t v___y_1442_; 
lean_inc(v___y_1434_);
lean_inc_ref(v___y_1433_);
lean_inc(v___y_1432_);
lean_inc_ref(v___y_1431_);
lean_inc(v___y_1430_);
lean_inc(v___y_1429_);
v___f_1440_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg___lam__0___boxed), 12, 7);
lean_closure_set(v___f_1440_, 0, v_x_1428_);
lean_closure_set(v___f_1440_, 1, v___y_1429_);
lean_closure_set(v___f_1440_, 2, v___y_1430_);
lean_closure_set(v___f_1440_, 3, v___y_1431_);
lean_closure_set(v___f_1440_, 4, v___y_1432_);
lean_closure_set(v___f_1440_, 5, v___y_1433_);
lean_closure_set(v___f_1440_, 6, v___y_1434_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1427_, v___f_1440_, v___y_1435_, v___y_1436_, v___y_1437_, v___y_1438_);
v___y_1441_ = _res.v0;
v___y_1442_ = _res.v1;
}
if (v___y_1442_ == 0)
{
struct lean_results_1 _res = {v___y_1441_, v___y_1442_};
return _res;
}
else
{
uint8_t v_tag_1443_; 
v_tag_1443_ = 1;
struct lean_results_1 _res = {v___y_1441_, v_tag_1443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg___boxed(lean_object* v_mvarId_1444_, lean_object* v_x_1445_, lean_object* v___y_1446_, lean_object* v___y_1447_, lean_object* v___y_1448_, lean_object* v___y_1449_, lean_object* v___y_1450_, lean_object* v___y_1451_, lean_object* v___y_1452_, lean_object* v___y_1453_, lean_object* v___y_1454_, lean_object* v___y_1455_, lean_object* v___y_1456_){
_start:
{
lean_object* v_res_1457_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(v_mvarId_1444_, v_x_1445_, v___y_1446_, v___y_1447_, v___y_1448_, v___y_1449_, v___y_1450_, v___y_1451_, v___y_1452_, v___y_1453_, v___y_1454_, v___y_1455_);
v_res_1457_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1457_, 0, _res.v0);
}
lean_dec(v___y_1455_);
lean_dec_ref(v___y_1454_);
lean_dec(v___y_1453_);
lean_dec_ref(v___y_1452_);
lean_dec(v___y_1451_);
lean_dec_ref(v___y_1450_);
lean_dec(v___y_1449_);
lean_dec_ref(v___y_1448_);
lean_dec(v___y_1447_);
lean_dec(v___y_1446_);
return v_res_1457_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0(lean_object* v_00_u03b1_1458_, lean_object* v_mvarId_1459_, lean_object* v_x_1460_, lean_object* v___y_1461_, lean_object* v___y_1462_, lean_object* v___y_1463_, lean_object* v___y_1464_, lean_object* v___y_1465_, lean_object* v___y_1466_, lean_object* v___y_1467_, lean_object* v___y_1468_, lean_object* v___y_1469_, lean_object* v___y_1470_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(v_mvarId_1459_, v_x_1460_, v___y_1461_, v___y_1462_, v___y_1463_, v___y_1464_, v___y_1465_, v___y_1466_, v___y_1467_, v___y_1468_, v___y_1469_, v___y_1470_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___boxed(lean_object* v_00_u03b1_1474_, lean_object* v_mvarId_1475_, lean_object* v_x_1476_, lean_object* v___y_1477_, lean_object* v___y_1478_, lean_object* v___y_1479_, lean_object* v___y_1480_, lean_object* v___y_1481_, lean_object* v___y_1482_, lean_object* v___y_1483_, lean_object* v___y_1484_, lean_object* v___y_1485_, lean_object* v___y_1486_, lean_object* v___y_1487_){
_start:
{
lean_object* v_res_1488_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0(v_00_u03b1_1474_, v_mvarId_1475_, v_x_1476_, v___y_1477_, v___y_1478_, v___y_1479_, v___y_1480_, v___y_1481_, v___y_1482_, v___y_1483_, v___y_1484_, v___y_1485_, v___y_1486_);
v_res_1488_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1488_, 0, _res.v0);
}
lean_dec(v___y_1486_);
lean_dec_ref(v___y_1485_);
lean_dec(v___y_1484_);
lean_dec_ref(v___y_1483_);
lean_dec(v___y_1482_);
lean_dec_ref(v___y_1481_);
lean_dec(v___y_1480_);
lean_dec_ref(v___y_1479_);
lean_dec(v___y_1478_);
lean_dec(v___y_1477_);
return v_res_1488_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg___lam__0(lean_object* v_x_1489_, lean_object* v___y_1490_, lean_object* v___y_1491_, lean_object* v___y_1492_, lean_object* v___y_1493_, lean_object* v___y_1494_, lean_object* v___y_1495_, lean_object* v___y_1496_, lean_object* v___y_1497_, lean_object* v___y_1498_){
_start:
{
lean_object* v___x_1500_; 
lean_inc(v___y_1494_);
lean_inc_ref(v___y_1493_);
lean_inc(v___y_1492_);
lean_inc_ref(v___y_1491_);
lean_inc(v___y_1490_);
v___x_1500_ = lean_apply_10(v_x_1489_, v___y_1490_, v___y_1491_, v___y_1492_, v___y_1493_, v___y_1494_, v___y_1495_, v___y_1496_, v___y_1497_, v___y_1498_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1500_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1500_);
lean_dec_ref(v___x_1500_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg___lam__0___boxed(lean_object* v_x_1501_, lean_object* v___y_1502_, lean_object* v___y_1503_, lean_object* v___y_1504_, lean_object* v___y_1505_, lean_object* v___y_1506_, lean_object* v___y_1507_, lean_object* v___y_1508_, lean_object* v___y_1509_, lean_object* v___y_1510_, lean_object* v___y_1511_){
_start:
{
lean_object* v_res_1512_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg___lam__0(v_x_1501_, v___y_1502_, v___y_1503_, v___y_1504_, v___y_1505_, v___y_1506_, v___y_1507_, v___y_1508_, v___y_1509_, v___y_1510_);
v_res_1512_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1512_, 0, _res.v0);
}
lean_dec(v___y_1506_);
lean_dec_ref(v___y_1505_);
lean_dec(v___y_1504_);
lean_dec_ref(v___y_1503_);
lean_dec(v___y_1502_);
return v_res_1512_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(lean_object* v_mvarId_1513_, lean_object* v_x_1514_, lean_object* v___y_1515_, lean_object* v___y_1516_, lean_object* v___y_1517_, lean_object* v___y_1518_, lean_object* v___y_1519_, lean_object* v___y_1520_, lean_object* v___y_1521_, lean_object* v___y_1522_, lean_object* v___y_1523_){
_start:
{
lean_object* v___f_1525_; lean_object* v___y_1526_; uint8_t v___y_1527_; 
lean_inc(v___y_1519_);
lean_inc_ref(v___y_1518_);
lean_inc(v___y_1517_);
lean_inc_ref(v___y_1516_);
lean_inc(v___y_1515_);
v___f_1525_ = lean_alloc_closure((void*)(l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg___lam__0___boxed), 11, 6);
lean_closure_set(v___f_1525_, 0, v_x_1514_);
lean_closure_set(v___f_1525_, 1, v___y_1515_);
lean_closure_set(v___f_1525_, 2, v___y_1516_);
lean_closure_set(v___f_1525_, 3, v___y_1517_);
lean_closure_set(v___f_1525_, 4, v___y_1518_);
lean_closure_set(v___f_1525_, 5, v___y_1519_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_1513_, v___f_1525_, v___y_1520_, v___y_1521_, v___y_1522_, v___y_1523_);
v___y_1526_ = _res.v0;
v___y_1527_ = _res.v1;
}
if (v___y_1527_ == 0)
{
struct lean_results_1 _res = {v___y_1526_, v___y_1527_};
return _res;
}
else
{
uint8_t v_tag_1528_; 
v_tag_1528_ = 1;
struct lean_results_1 _res = {v___y_1526_, v_tag_1528_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg___boxed(lean_object* v_mvarId_1529_, lean_object* v_x_1530_, lean_object* v___y_1531_, lean_object* v___y_1532_, lean_object* v___y_1533_, lean_object* v___y_1534_, lean_object* v___y_1535_, lean_object* v___y_1536_, lean_object* v___y_1537_, lean_object* v___y_1538_, lean_object* v___y_1539_, lean_object* v___y_1540_){
_start:
{
lean_object* v_res_1541_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_1529_, v_x_1530_, v___y_1531_, v___y_1532_, v___y_1533_, v___y_1534_, v___y_1535_, v___y_1536_, v___y_1537_, v___y_1538_, v___y_1539_);
v_res_1541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1541_, 0, _res.v0);
}
lean_dec(v___y_1539_);
lean_dec_ref(v___y_1538_);
lean_dec(v___y_1537_);
lean_dec_ref(v___y_1536_);
lean_dec(v___y_1535_);
lean_dec_ref(v___y_1534_);
lean_dec(v___y_1533_);
lean_dec_ref(v___y_1532_);
lean_dec(v___y_1531_);
return v_res_1541_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3(lean_object* v_00_u03b1_1542_, lean_object* v_mvarId_1543_, lean_object* v_x_1544_, lean_object* v___y_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_, lean_object* v___y_1548_, lean_object* v___y_1549_, lean_object* v___y_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_1543_, v_x_1544_, v___y_1545_, v___y_1546_, v___y_1547_, v___y_1548_, v___y_1549_, v___y_1550_, v___y_1551_, v___y_1552_, v___y_1553_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___boxed(lean_object* v_00_u03b1_1557_, lean_object* v_mvarId_1558_, lean_object* v_x_1559_, lean_object* v___y_1560_, lean_object* v___y_1561_, lean_object* v___y_1562_, lean_object* v___y_1563_, lean_object* v___y_1564_, lean_object* v___y_1565_, lean_object* v___y_1566_, lean_object* v___y_1567_, lean_object* v___y_1568_, lean_object* v___y_1569_){
_start:
{
lean_object* v_res_1570_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3(v_00_u03b1_1557_, v_mvarId_1558_, v_x_1559_, v___y_1560_, v___y_1561_, v___y_1562_, v___y_1563_, v___y_1564_, v___y_1565_, v___y_1566_, v___y_1567_, v___y_1568_);
v_res_1570_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1570_, 0, _res.v0);
}
lean_dec(v___y_1568_);
lean_dec_ref(v___y_1567_);
lean_dec(v___y_1566_);
lean_dec_ref(v___y_1565_);
lean_dec(v___y_1564_);
lean_dec_ref(v___y_1563_);
lean_dec(v___y_1562_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1560_);
return v_res_1570_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__0(lean_object* v_a_1571_, lean_object* v_generation_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_, lean_object* v___y_1580_, lean_object* v___y_1581_, lean_object* v___y_1582_){
_start:
{
lean_object* v___y_1584_; uint8_t v___y_1585_; 
lean_inc(v_a_1571_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_a_1571_, v___y_1579_, v___y_1581_, v___y_1582_);
v___y_1584_ = _res.v0;
v___y_1585_ = _res.v1;
}
if (v___y_1585_ == 0)
{
lean_object* v___x_1586_; lean_object* v___y_1587_; uint8_t v___y_1588_; 
v___x_1586_ = l_Lean_LocalDecl_type(v___y_1584_);
lean_dec(v___y_1584_);
lean_inc_ref(v___x_1586_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_1586_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
v___y_1587_ = _res.v0;
v___y_1588_ = _res.v1;
}
if (v___y_1588_ == 0)
{
uint8_t v___x_1589_; 
v___x_1589_ = lean_unbox(v___y_1587_);
if (v___x_1589_ == 0)
{
lean_object* v___y_1590_; uint8_t v___y_1591_; 
lean_dec_ref(v___x_1586_);
lean_inc(v_a_1571_);
{
struct lean_results_1 _res = l_Lean_FVarId_getDecl___redArg(v_a_1571_, v___y_1579_, v___y_1581_, v___y_1582_);
v___y_1590_ = _res.v0;
v___y_1591_ = _res.v1;
}
if (v___y_1591_ == 0)
{
uint8_t v___x_1592_; lean_object* v___x_1593_; lean_object* v___y_1594_; uint8_t v___y_1595_; 
v___x_1592_ = lean_unbox(v___y_1587_);
lean_dec(v___y_1587_);
v___x_1593_ = l_Lean_LocalDecl_value(v___y_1590_, v___x_1592_);
lean_dec(v___y_1590_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessHypothesis(v___x_1593_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
v___y_1594_ = _res.v0;
v___y_1595_ = _res.v1;
}
if (v___y_1595_ == 0)
{
lean_object* v___x_1596_; lean_object* v___y_1597_; uint8_t v___y_1598_; 
lean_inc(v_a_1571_);
v___x_1596_ = l_Lean_mkFVar(v_a_1571_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_1596_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
v___y_1597_ = _res.v0;
v___y_1598_ = _res.v1;
}
if (v___y_1598_ == 0)
{
lean_object* v___y_1599_; uint8_t v___y_1600_; 
lean_inc(v___y_1594_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v___y_1594_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
v___y_1599_ = _res.v0;
v___y_1600_ = _res.v1;
}
if (v___y_1600_ == 0)
{
lean_object* v_expr_1601_; lean_object* v___y_1602_; uint8_t v___y_1603_; 
v_expr_1601_ = lean_ctor_get(v___y_1594_, 0);
lean_inc_ref(v_expr_1601_);
lean_dec(v___y_1594_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addNewEq(v___y_1597_, v_expr_1601_, v___y_1599_, v_generation_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
v___y_1602_ = _res.v0;
v___y_1603_ = _res.v1;
}
if (v___y_1603_ == 0)
{
lean_object* v___x_1604_; lean_object* v___x_1605_; uint8_t v_tag_1606_; 
lean_dec(v___y_1602_);
v___x_1604_ = lean_st_ref_get(v___y_1573_);
v___x_1605_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v___x_1605_, 0, v_a_1571_);
lean_ctor_set(v___x_1605_, 1, v___x_1604_);
v_tag_1606_ = 0;
struct lean_results_1 _res = {v___x_1605_, v_tag_1606_};
return _res;
}
else
{
uint8_t v_tag_1607_; 
lean_dec(v_a_1571_);
v_tag_1607_ = 1;
struct lean_results_1 _res = {v___y_1602_, v_tag_1607_};
return _res;
}
}
else
{
uint8_t v_tag_1608_; 
lean_dec(v___y_1597_);
lean_dec(v___y_1594_);
lean_dec(v_generation_1572_);
lean_dec(v_a_1571_);
v_tag_1608_ = 1;
struct lean_results_1 _res = {v___y_1599_, v_tag_1608_};
return _res;
}
}
else
{
uint8_t v_tag_1609_; 
lean_dec(v___y_1594_);
lean_dec(v_generation_1572_);
lean_dec(v_a_1571_);
v_tag_1609_ = 1;
struct lean_results_1 _res = {v___y_1597_, v_tag_1609_};
return _res;
}
}
else
{
uint8_t v_tag_1610_; 
lean_dec(v_generation_1572_);
lean_dec(v_a_1571_);
v_tag_1610_ = 1;
struct lean_results_1 _res = {v___y_1594_, v_tag_1610_};
return _res;
}
}
else
{
uint8_t v_tag_1611_; 
lean_dec(v___y_1587_);
lean_dec(v_generation_1572_);
lean_dec(v_a_1571_);
v_tag_1611_ = 1;
struct lean_results_1 _res = {v___y_1590_, v_tag_1611_};
return _res;
}
}
else
{
lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___y_1614_; uint8_t v___y_1615_; 
lean_dec(v___y_1587_);
lean_dec(v_generation_1572_);
v___x_1612_ = lean_st_ref_get(v___y_1573_);
v___x_1613_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__3));
lean_inc_ref(v___x_1586_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName(v___x_1613_, v___x_1586_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
v___y_1614_ = _res.v0;
v___y_1615_ = _res.v1;
}
if (v___y_1615_ == 0)
{
lean_object* v_mvarId_1616_; lean_object* v___x_1617_; lean_object* v___y_1618_; uint8_t v___y_1619_; 
v_mvarId_1616_ = lean_ctor_get(v___x_1612_, 1);
lean_inc(v_mvarId_1616_);
lean_dec(v___x_1612_);
v___x_1617_ = l_Lean_mkFVar(v_a_1571_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_mvarId_1616_, v___y_1614_, v___x_1586_, v___x_1617_, v___y_1579_, v___y_1580_, v___y_1581_, v___y_1582_);
v___y_1618_ = _res.v0;
v___y_1619_ = _res.v1;
}
if (v___y_1619_ == 0)
{
lean_object* v___x_1620_; lean_object* v_toGoalState_1621_; lean_object* v___x_1623_; uint8_t v_isShared_1624_; uint8_t v_isSharedCheck_1630_; 
v___x_1620_ = lean_st_ref_get(v___y_1573_);
v_toGoalState_1621_ = lean_ctor_get(v___x_1620_, 0);
v_isSharedCheck_1630_ = !lean_is_exclusive(v___x_1620_);
if (v_isSharedCheck_1630_ == 0)
{
lean_object* v_unused_1631_; 
v_unused_1631_ = lean_ctor_get(v___x_1620_, 1);
lean_dec(v_unused_1631_);
v___x_1623_ = v___x_1620_;
v_isShared_1624_ = v_isSharedCheck_1630_;
goto v_resetjp_1622_;
}
else
{
lean_inc(v_toGoalState_1621_);
lean_dec(v___x_1620_);
v___x_1623_ = lean_box(0);
v_isShared_1624_ = v_isSharedCheck_1630_;
goto v_resetjp_1622_;
}
v_resetjp_1622_:
{
lean_object* v___x_1626_; 
if (v_isShared_1624_ == 0)
{
lean_ctor_set(v___x_1623_, 1, v___y_1618_);
v___x_1626_ = v___x_1623_;
goto v_reusejp_1625_;
}
else
{
lean_object* v_reuseFailAlloc_1629_; 
v_reuseFailAlloc_1629_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1629_, 0, v_toGoalState_1621_);
lean_ctor_set(v_reuseFailAlloc_1629_, 1, v___y_1618_);
v___x_1626_ = v_reuseFailAlloc_1629_;
goto v_reusejp_1625_;
}
v_reusejp_1625_:
{
lean_object* v___x_1627_; uint8_t v_tag_1628_; 
v___x_1627_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v___x_1627_, 0, v___x_1626_);
v_tag_1628_ = 0;
struct lean_results_1 _res = {v___x_1627_, v_tag_1628_};
return _res;
}
}
}
else
{
uint8_t v_tag_1632_; 
v_tag_1632_ = 1;
struct lean_results_1 _res = {v___y_1618_, v_tag_1632_};
return _res;
}
}
else
{
uint8_t v_tag_1633_; 
lean_dec(v___x_1612_);
lean_dec_ref(v___x_1586_);
lean_dec(v_a_1571_);
v_tag_1633_ = 1;
struct lean_results_1 _res = {v___y_1614_, v_tag_1633_};
return _res;
}
}
}
else
{
uint8_t v_tag_1634_; 
lean_dec_ref(v___x_1586_);
lean_dec(v_generation_1572_);
lean_dec(v_a_1571_);
v_tag_1634_ = 1;
struct lean_results_1 _res = {v___y_1587_, v_tag_1634_};
return _res;
}
}
else
{
uint8_t v_tag_1635_; 
lean_dec(v_generation_1572_);
lean_dec(v_a_1571_);
v_tag_1635_ = 1;
struct lean_results_1 _res = {v___y_1584_, v_tag_1635_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__0___boxed(lean_object* v_a_1636_, lean_object* v_generation_1637_, lean_object* v___y_1638_, lean_object* v___y_1639_, lean_object* v___y_1640_, lean_object* v___y_1641_, lean_object* v___y_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_){
_start:
{
lean_object* v_res_1649_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__0(v_a_1636_, v_generation_1637_, v___y_1638_, v___y_1639_, v___y_1640_, v___y_1641_, v___y_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_);
v_res_1649_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1649_, 0, _res.v0);
}
lean_dec(v___y_1647_);
lean_dec_ref(v___y_1646_);
lean_dec(v___y_1645_);
lean_dec_ref(v___y_1644_);
lean_dec(v___y_1643_);
lean_dec_ref(v___y_1642_);
lean_dec(v___y_1641_);
lean_dec_ref(v___y_1640_);
lean_dec(v___y_1639_);
lean_dec(v___y_1638_);
return v_res_1649_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6_spec__7___redArg(lean_object* v_x_1650_, lean_object* v_x_1651_, lean_object* v_x_1652_, lean_object* v_x_1653_){
_start:
{
lean_object* v_ks_1654_; lean_object* v_vs_1655_; lean_object* v___x_1657_; uint8_t v_isShared_1658_; uint8_t v_isSharedCheck_1679_; 
v_ks_1654_ = lean_ctor_get(v_x_1650_, 0);
v_vs_1655_ = lean_ctor_get(v_x_1650_, 1);
v_isSharedCheck_1679_ = !lean_is_exclusive(v_x_1650_);
if (v_isSharedCheck_1679_ == 0)
{
v___x_1657_ = v_x_1650_;
v_isShared_1658_ = v_isSharedCheck_1679_;
goto v_resetjp_1656_;
}
else
{
lean_inc(v_vs_1655_);
lean_inc(v_ks_1654_);
lean_dec(v_x_1650_);
v___x_1657_ = lean_box(0);
v_isShared_1658_ = v_isSharedCheck_1679_;
goto v_resetjp_1656_;
}
v_resetjp_1656_:
{
lean_object* v___x_1659_; uint8_t v___x_1660_; 
v___x_1659_ = lean_array_get_size(v_ks_1654_);
v___x_1660_ = lean_nat_dec_lt(v_x_1651_, v___x_1659_);
if (v___x_1660_ == 0)
{
lean_object* v___x_1661_; lean_object* v___x_1662_; lean_object* v___x_1664_; 
lean_dec(v_x_1651_);
v___x_1661_ = lean_array_push(v_ks_1654_, v_x_1652_);
v___x_1662_ = lean_array_push(v_vs_1655_, v_x_1653_);
if (v_isShared_1658_ == 0)
{
lean_ctor_set(v___x_1657_, 1, v___x_1662_);
lean_ctor_set(v___x_1657_, 0, v___x_1661_);
v___x_1664_ = v___x_1657_;
goto v_reusejp_1663_;
}
else
{
lean_object* v_reuseFailAlloc_1665_; 
v_reuseFailAlloc_1665_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1665_, 0, v___x_1661_);
lean_ctor_set(v_reuseFailAlloc_1665_, 1, v___x_1662_);
v___x_1664_ = v_reuseFailAlloc_1665_;
goto v_reusejp_1663_;
}
v_reusejp_1663_:
{
return v___x_1664_;
}
}
else
{
lean_object* v_k_x27_1666_; uint8_t v___x_1667_; 
v_k_x27_1666_ = lean_array_fget_borrowed(v_ks_1654_, v_x_1651_);
v___x_1667_ = l_Lean_instBEqMVarId_beq(v_x_1652_, v_k_x27_1666_);
if (v___x_1667_ == 0)
{
lean_object* v___x_1669_; 
if (v_isShared_1658_ == 0)
{
v___x_1669_ = v___x_1657_;
goto v_reusejp_1668_;
}
else
{
lean_object* v_reuseFailAlloc_1673_; 
v_reuseFailAlloc_1673_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1673_, 0, v_ks_1654_);
lean_ctor_set(v_reuseFailAlloc_1673_, 1, v_vs_1655_);
v___x_1669_ = v_reuseFailAlloc_1673_;
goto v_reusejp_1668_;
}
v_reusejp_1668_:
{
lean_object* v___x_1670_; lean_object* v___x_1671_; 
v___x_1670_ = lean_unsigned_to_nat(1u);
v___x_1671_ = lean_nat_add(v_x_1651_, v___x_1670_);
lean_dec(v_x_1651_);
v_x_1650_ = v___x_1669_;
v_x_1651_ = v___x_1671_;
goto _start;
}
}
else
{
lean_object* v___x_1674_; lean_object* v___x_1675_; lean_object* v___x_1677_; 
v___x_1674_ = lean_array_fset(v_ks_1654_, v_x_1651_, v_x_1652_);
v___x_1675_ = lean_array_fset(v_vs_1655_, v_x_1651_, v_x_1653_);
lean_dec(v_x_1651_);
if (v_isShared_1658_ == 0)
{
lean_ctor_set(v___x_1657_, 1, v___x_1675_);
lean_ctor_set(v___x_1657_, 0, v___x_1674_);
v___x_1677_ = v___x_1657_;
goto v_reusejp_1676_;
}
else
{
lean_object* v_reuseFailAlloc_1678_; 
v_reuseFailAlloc_1678_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1678_, 0, v___x_1674_);
lean_ctor_set(v_reuseFailAlloc_1678_, 1, v___x_1675_);
v___x_1677_ = v_reuseFailAlloc_1678_;
goto v_reusejp_1676_;
}
v_reusejp_1676_:
{
return v___x_1677_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6___redArg(lean_object* v_n_1680_, lean_object* v_k_1681_, lean_object* v_v_1682_){
_start:
{
lean_object* v___x_1683_; lean_object* v___x_1684_; 
v___x_1683_ = lean_unsigned_to_nat(0u);
v___x_1684_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6_spec__7___redArg(v_n_1680_, v___x_1683_, v_k_1681_, v_v_1682_);
return v___x_1684_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg(lean_object* v_x_1685_, size_t v_x_1686_, size_t v_x_1687_, lean_object* v_x_1688_, lean_object* v_x_1689_){
_start:
{
if (lean_ptr_tag(v_x_1685_) == 0)
{
lean_object* v_es_1690_; size_t v___x_1691_; size_t v___x_1692_; lean_object* v_j_1693_; lean_object* v___x_1694_; uint8_t v___x_1695_; 
v_es_1690_ = lean_ctor_get(v_x_1685_, 0);
v___x_1691_ = ((size_t)31ULL);
v___x_1692_ = lean_usize_land(v_x_1686_, v___x_1691_);
v_j_1693_ = lean_usize_to_nat(v___x_1692_);
v___x_1694_ = lean_array_get_size(v_es_1690_);
v___x_1695_ = lean_nat_dec_lt(v_j_1693_, v___x_1694_);
if (v___x_1695_ == 0)
{
lean_dec(v_j_1693_);
lean_dec(v_x_1689_);
lean_dec(v_x_1688_);
return v_x_1685_;
}
else
{
lean_object* v___x_1697_; uint8_t v_isShared_1698_; uint8_t v_isSharedCheck_1735_; 
lean_inc_ref(v_es_1690_);
v_isSharedCheck_1735_ = !lean_is_exclusive(v_x_1685_);
if (v_isSharedCheck_1735_ == 0)
{
lean_object* v_unused_1736_; 
v_unused_1736_ = lean_ctor_get(v_x_1685_, 0);
lean_dec(v_unused_1736_);
v___x_1697_ = v_x_1685_;
v_isShared_1698_ = v_isSharedCheck_1735_;
goto v_resetjp_1696_;
}
else
{
lean_dec(v_x_1685_);
v___x_1697_ = lean_box(0);
v_isShared_1698_ = v_isSharedCheck_1735_;
goto v_resetjp_1696_;
}
v_resetjp_1696_:
{
lean_object* v_xs_1699_; lean_object* v_v_1700_; lean_object* v___x_1701_; lean_object* v_xs_x27_1702_; lean_object* v___y_1704_; 
v_xs_1699_ = lean_ensure_exclusive_array(v_es_1690_);
v_v_1700_ = lean_array_fget_borrowed(v_xs_1699_, v_j_1693_);
v___x_1701_ = lean_box(0);
v_xs_x27_1702_ = lean_array_fset_exclusive_no_dec(v_xs_1699_, v_j_1693_, v___x_1701_);
switch(lean_obj_tag(v_v_1700_))
{
case 0:
{
lean_object* v_key_1709_; lean_object* v_val_1710_; lean_object* v___x_1712_; uint8_t v_isShared_1713_; uint8_t v_isSharedCheck_1720_; 
v_key_1709_ = lean_ctor_get(v_v_1700_, 0);
v_val_1710_ = lean_ctor_get(v_v_1700_, 1);
v_isSharedCheck_1720_ = !lean_is_exclusive(v_v_1700_);
if (v_isSharedCheck_1720_ == 0)
{
v___x_1712_ = v_v_1700_;
v_isShared_1713_ = v_isSharedCheck_1720_;
goto v_resetjp_1711_;
}
else
{
lean_inc(v_val_1710_);
lean_inc(v_key_1709_);
lean_dec(v_v_1700_);
v___x_1712_ = lean_box(0);
v_isShared_1713_ = v_isSharedCheck_1720_;
goto v_resetjp_1711_;
}
v_resetjp_1711_:
{
uint8_t v___x_1714_; 
v___x_1714_ = l_Lean_instBEqMVarId_beq(v_x_1688_, v_key_1709_);
if (v___x_1714_ == 0)
{
lean_object* v___x_1715_; lean_object* v___x_1716_; 
lean_del_object(v___x_1712_);
v___x_1715_ = l_Lean_PersistentHashMap_mkCollisionNode___redArg(v_key_1709_, v_val_1710_, v_x_1688_, v_x_1689_);
v___x_1716_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1716_, 0, v___x_1715_);
v___y_1704_ = v___x_1716_;
goto v___jp_1703_;
}
else
{
lean_object* v___x_1718_; 
lean_dec(v_val_1710_);
lean_dec(v_key_1709_);
if (v_isShared_1713_ == 0)
{
lean_ctor_set(v___x_1712_, 1, v_x_1689_);
lean_ctor_set(v___x_1712_, 0, v_x_1688_);
v___x_1718_ = v___x_1712_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1719_; 
v_reuseFailAlloc_1719_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1719_, 0, v_x_1688_);
lean_ctor_set(v_reuseFailAlloc_1719_, 1, v_x_1689_);
v___x_1718_ = v_reuseFailAlloc_1719_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
v___y_1704_ = v___x_1718_;
goto v___jp_1703_;
}
}
}
}
case 1:
{
lean_object* v_node_1721_; lean_object* v___x_1723_; uint8_t v_isShared_1724_; uint8_t v_isSharedCheck_1733_; 
v_node_1721_ = lean_ctor_get(v_v_1700_, 0);
v_isSharedCheck_1733_ = !lean_is_exclusive(v_v_1700_);
if (v_isSharedCheck_1733_ == 0)
{
v___x_1723_ = v_v_1700_;
v_isShared_1724_ = v_isSharedCheck_1733_;
goto v_resetjp_1722_;
}
else
{
lean_inc(v_node_1721_);
lean_dec(v_v_1700_);
v___x_1723_ = lean_box(0);
v_isShared_1724_ = v_isSharedCheck_1733_;
goto v_resetjp_1722_;
}
v_resetjp_1722_:
{
size_t v___x_1725_; size_t v___x_1726_; size_t v___x_1727_; size_t v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1731_; 
v___x_1725_ = ((size_t)5ULL);
v___x_1726_ = lean_usize_shift_right(v_x_1686_, v___x_1725_);
v___x_1727_ = ((size_t)1ULL);
v___x_1728_ = lean_usize_add(v_x_1687_, v___x_1727_);
v___x_1729_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg(v_node_1721_, v___x_1726_, v___x_1728_, v_x_1688_, v_x_1689_);
if (v_isShared_1724_ == 0)
{
lean_ctor_set(v___x_1723_, 0, v___x_1729_);
v___x_1731_ = v___x_1723_;
goto v_reusejp_1730_;
}
else
{
lean_object* v_reuseFailAlloc_1732_; 
v_reuseFailAlloc_1732_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1732_, 0, v___x_1729_);
v___x_1731_ = v_reuseFailAlloc_1732_;
goto v_reusejp_1730_;
}
v_reusejp_1730_:
{
v___y_1704_ = v___x_1731_;
goto v___jp_1703_;
}
}
}
case 2:
{
lean_object* v___x_1734_; 
v___x_1734_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1734_, 0, v_x_1688_);
lean_ctor_set(v___x_1734_, 1, v_x_1689_);
v___y_1704_ = v___x_1734_;
goto v___jp_1703_;
}
default: LEAN_UNREACHABLE();
}
v___jp_1703_:
{
lean_object* v___x_1705_; lean_object* v___x_1707_; 
v___x_1705_ = lean_array_fset(v_xs_x27_1702_, v_j_1693_, v___y_1704_);
lean_dec(v_j_1693_);
if (v_isShared_1698_ == 0)
{
lean_ctor_set(v___x_1697_, 0, v___x_1705_);
v___x_1707_ = v___x_1697_;
goto v_reusejp_1706_;
}
else
{
lean_object* v_reuseFailAlloc_1708_; 
v_reuseFailAlloc_1708_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1708_, 0, v___x_1705_);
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
else
{
lean_object* v_ks_1737_; lean_object* v_vs_1738_; lean_object* v___x_1740_; uint8_t v_isShared_1741_; uint8_t v_isSharedCheck_1756_; 
v_ks_1737_ = lean_ctor_get(v_x_1685_, 0);
v_vs_1738_ = lean_ctor_get(v_x_1685_, 1);
v_isSharedCheck_1756_ = !lean_is_exclusive(v_x_1685_);
if (v_isSharedCheck_1756_ == 0)
{
v___x_1740_ = v_x_1685_;
v_isShared_1741_ = v_isSharedCheck_1756_;
goto v_resetjp_1739_;
}
else
{
lean_inc(v_vs_1738_);
lean_inc(v_ks_1737_);
lean_dec(v_x_1685_);
v___x_1740_ = lean_box(0);
v_isShared_1741_ = v_isSharedCheck_1756_;
goto v_resetjp_1739_;
}
v_resetjp_1739_:
{
lean_object* v___x_1743_; 
if (v_isShared_1741_ == 0)
{
v___x_1743_ = v___x_1740_;
goto v_reusejp_1742_;
}
else
{
lean_object* v_reuseFailAlloc_1755_; 
v_reuseFailAlloc_1755_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1755_, 0, v_ks_1737_);
lean_ctor_set(v_reuseFailAlloc_1755_, 1, v_vs_1738_);
v___x_1743_ = v_reuseFailAlloc_1755_;
goto v_reusejp_1742_;
}
v_reusejp_1742_:
{
lean_object* v_newNode_1744_; size_t v___x_1745_; uint8_t v___x_1746_; 
v_newNode_1744_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6___redArg(v___x_1743_, v_x_1688_, v_x_1689_);
v___x_1745_ = ((size_t)7ULL);
v___x_1746_ = lean_usize_dec_le(v___x_1745_, v_x_1687_);
if (v___x_1746_ == 0)
{
lean_object* v___x_1747_; lean_object* v___x_1748_; uint8_t v___x_1749_; 
v___x_1747_ = l_Lean_PersistentHashMap_getCollisionNodeSize___redArg(v_newNode_1744_);
v___x_1748_ = lean_unsigned_to_nat(4u);
v___x_1749_ = lean_nat_dec_lt(v___x_1747_, v___x_1748_);
lean_dec(v___x_1747_);
if (v___x_1749_ == 0)
{
lean_object* v_ks_1750_; lean_object* v_vs_1751_; lean_object* v___x_1752_; lean_object* v___x_1753_; lean_object* v___x_1754_; 
v_ks_1750_ = lean_ctor_get(v_newNode_1744_, 0);
lean_inc_ref(v_ks_1750_);
v_vs_1751_ = lean_ctor_get(v_newNode_1744_, 1);
lean_inc_ref(v_vs_1751_);
lean_dec_ref(v_newNode_1744_);
v___x_1752_ = lean_unsigned_to_nat(0u);
v___x_1753_ = lean_obj_once(&l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0, &l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0_once, _init_l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName_spec__0_spec__0___redArg___closed__0);
v___x_1754_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___redArg(v_x_1687_, v_ks_1750_, v_vs_1751_, v___x_1752_, v___x_1753_);
lean_dec_ref(v_vs_1751_);
lean_dec_ref(v_ks_1750_);
return v___x_1754_;
}
else
{
return v_newNode_1744_;
}
}
else
{
return v_newNode_1744_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___redArg(size_t v_depth_1757_, lean_object* v_keys_1758_, lean_object* v_vals_1759_, lean_object* v_i_1760_, lean_object* v_entries_1761_){
_start:
{
lean_object* v___x_1762_; uint8_t v___x_1763_; 
v___x_1762_ = lean_array_get_size(v_keys_1758_);
v___x_1763_ = lean_nat_dec_lt(v_i_1760_, v___x_1762_);
if (v___x_1763_ == 0)
{
lean_dec(v_i_1760_);
return v_entries_1761_;
}
else
{
lean_object* v_k_1764_; lean_object* v_v_1765_; uint64_t v___x_1766_; size_t v_h_1767_; size_t v___x_1768_; lean_object* v___x_1769_; size_t v___x_1770_; size_t v___x_1771_; size_t v___x_1772_; size_t v_h_1773_; lean_object* v___x_1774_; lean_object* v___x_1775_; 
v_k_1764_ = lean_array_fget_borrowed(v_keys_1758_, v_i_1760_);
v_v_1765_ = lean_array_fget_borrowed(v_vals_1759_, v_i_1760_);
v___x_1766_ = l_Lean_instHashableMVarId_hash(v_k_1764_);
v_h_1767_ = lean_uint64_to_usize(v___x_1766_);
v___x_1768_ = ((size_t)5ULL);
v___x_1769_ = lean_unsigned_to_nat(1u);
v___x_1770_ = ((size_t)1ULL);
v___x_1771_ = lean_usize_sub(v_depth_1757_, v___x_1770_);
v___x_1772_ = lean_usize_mul(v___x_1768_, v___x_1771_);
v_h_1773_ = lean_usize_shift_right(v_h_1767_, v___x_1772_);
v___x_1774_ = lean_nat_add(v_i_1760_, v___x_1769_);
lean_dec(v_i_1760_);
lean_inc(v_v_1765_);
lean_inc(v_k_1764_);
v___x_1775_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg(v_entries_1761_, v_h_1773_, v_depth_1757_, v_k_1764_, v_v_1765_);
v_i_1760_ = v___x_1774_;
v_entries_1761_ = v___x_1775_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___redArg___boxed(lean_object* v_depth_1777_, lean_object* v_keys_1778_, lean_object* v_vals_1779_, lean_object* v_i_1780_, lean_object* v_entries_1781_){
_start:
{
size_t v_depth_boxed_1782_; lean_object* v_res_1783_; 
v_depth_boxed_1782_ = lean_unbox_usize(v_depth_1777_);
lean_dec(v_depth_1777_);
v_res_1783_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___redArg(v_depth_boxed_1782_, v_keys_1778_, v_vals_1779_, v_i_1780_, v_entries_1781_);
lean_dec_ref(v_vals_1779_);
lean_dec_ref(v_keys_1778_);
return v_res_1783_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg___boxed(lean_object* v_x_1784_, lean_object* v_x_1785_, lean_object* v_x_1786_, lean_object* v_x_1787_, lean_object* v_x_1788_){
_start:
{
size_t v_x_169863__boxed_1789_; size_t v_x_169864__boxed_1790_; lean_object* v_res_1791_; 
v_x_169863__boxed_1789_ = lean_unbox_usize(v_x_1785_);
lean_dec(v_x_1785_);
v_x_169864__boxed_1790_ = lean_unbox_usize(v_x_1786_);
lean_dec(v_x_1786_);
v_res_1791_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg(v_x_1784_, v_x_169863__boxed_1789_, v_x_169864__boxed_1790_, v_x_1787_, v_x_1788_);
return v_res_1791_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1___redArg(lean_object* v_x_1792_, lean_object* v_x_1793_, lean_object* v_x_1794_){
_start:
{
uint64_t v___x_1795_; size_t v___x_1796_; size_t v___x_1797_; lean_object* v___x_1798_; 
v___x_1795_ = l_Lean_instHashableMVarId_hash(v_x_1793_);
v___x_1796_ = lean_uint64_to_usize(v___x_1795_);
v___x_1797_ = ((size_t)1ULL);
v___x_1798_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg(v_x_1792_, v___x_1796_, v___x_1797_, v_x_1793_, v_x_1794_);
return v___x_1798_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg(lean_object* v_mvarId_1799_, lean_object* v_val_1800_, lean_object* v___y_1801_){
_start:
{
lean_object* v___x_1803_; lean_object* v_mctx_1804_; lean_object* v_cache_1805_; lean_object* v_zetaDeltaFVarIds_1806_; lean_object* v_postponed_1807_; lean_object* v_diag_1808_; lean_object* v___x_1810_; uint8_t v_isShared_1811_; uint8_t v_isSharedCheck_1837_; 
v___x_1803_ = lean_st_ref_take(v___y_1801_);
v_mctx_1804_ = lean_ctor_get(v___x_1803_, 0);
v_cache_1805_ = lean_ctor_get(v___x_1803_, 1);
v_zetaDeltaFVarIds_1806_ = lean_ctor_get(v___x_1803_, 2);
v_postponed_1807_ = lean_ctor_get(v___x_1803_, 3);
v_diag_1808_ = lean_ctor_get(v___x_1803_, 4);
v_isSharedCheck_1837_ = !lean_is_exclusive(v___x_1803_);
if (v_isSharedCheck_1837_ == 0)
{
v___x_1810_ = v___x_1803_;
v_isShared_1811_ = v_isSharedCheck_1837_;
goto v_resetjp_1809_;
}
else
{
lean_inc(v_diag_1808_);
lean_inc(v_postponed_1807_);
lean_inc(v_zetaDeltaFVarIds_1806_);
lean_inc(v_cache_1805_);
lean_inc(v_mctx_1804_);
lean_dec(v___x_1803_);
v___x_1810_ = lean_box(0);
v_isShared_1811_ = v_isSharedCheck_1837_;
goto v_resetjp_1809_;
}
v_resetjp_1809_:
{
lean_object* v_depth_1812_; lean_object* v_levelAssignDepth_1813_; lean_object* v_lmvarCounter_1814_; lean_object* v_mvarCounter_1815_; lean_object* v_lDecls_1816_; lean_object* v_decls_1817_; lean_object* v_userNames_1818_; lean_object* v_lAssignment_1819_; lean_object* v_eAssignment_1820_; lean_object* v_dAssignment_1821_; lean_object* v_instanceTypedMVars_1822_; lean_object* v___x_1824_; uint8_t v_isShared_1825_; uint8_t v_isSharedCheck_1836_; 
v_depth_1812_ = lean_ctor_get(v_mctx_1804_, 0);
v_levelAssignDepth_1813_ = lean_ctor_get(v_mctx_1804_, 1);
v_lmvarCounter_1814_ = lean_ctor_get(v_mctx_1804_, 2);
v_mvarCounter_1815_ = lean_ctor_get(v_mctx_1804_, 3);
v_lDecls_1816_ = lean_ctor_get(v_mctx_1804_, 4);
v_decls_1817_ = lean_ctor_get(v_mctx_1804_, 5);
v_userNames_1818_ = lean_ctor_get(v_mctx_1804_, 6);
v_lAssignment_1819_ = lean_ctor_get(v_mctx_1804_, 7);
v_eAssignment_1820_ = lean_ctor_get(v_mctx_1804_, 8);
v_dAssignment_1821_ = lean_ctor_get(v_mctx_1804_, 9);
v_instanceTypedMVars_1822_ = lean_ctor_get(v_mctx_1804_, 10);
v_isSharedCheck_1836_ = !lean_is_exclusive(v_mctx_1804_);
if (v_isSharedCheck_1836_ == 0)
{
v___x_1824_ = v_mctx_1804_;
v_isShared_1825_ = v_isSharedCheck_1836_;
goto v_resetjp_1823_;
}
else
{
lean_inc(v_instanceTypedMVars_1822_);
lean_inc(v_dAssignment_1821_);
lean_inc(v_eAssignment_1820_);
lean_inc(v_lAssignment_1819_);
lean_inc(v_userNames_1818_);
lean_inc(v_decls_1817_);
lean_inc(v_lDecls_1816_);
lean_inc(v_mvarCounter_1815_);
lean_inc(v_lmvarCounter_1814_);
lean_inc(v_levelAssignDepth_1813_);
lean_inc(v_depth_1812_);
lean_dec(v_mctx_1804_);
v___x_1824_ = lean_box(0);
v_isShared_1825_ = v_isSharedCheck_1836_;
goto v_resetjp_1823_;
}
v_resetjp_1823_:
{
lean_object* v___x_1826_; lean_object* v___x_1827_; lean_object* v___x_1829_; 
v___x_1826_ = lean_box(0);
v___x_1827_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1___redArg(v_eAssignment_1820_, v_mvarId_1799_, v_val_1800_);
if (v_isShared_1825_ == 0)
{
lean_ctor_set(v___x_1824_, 8, v___x_1827_);
v___x_1829_ = v___x_1824_;
goto v_reusejp_1828_;
}
else
{
lean_object* v_reuseFailAlloc_1835_; 
v_reuseFailAlloc_1835_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_1835_, 0, v_depth_1812_);
lean_ctor_set(v_reuseFailAlloc_1835_, 1, v_levelAssignDepth_1813_);
lean_ctor_set(v_reuseFailAlloc_1835_, 2, v_lmvarCounter_1814_);
lean_ctor_set(v_reuseFailAlloc_1835_, 3, v_mvarCounter_1815_);
lean_ctor_set(v_reuseFailAlloc_1835_, 4, v_lDecls_1816_);
lean_ctor_set(v_reuseFailAlloc_1835_, 5, v_decls_1817_);
lean_ctor_set(v_reuseFailAlloc_1835_, 6, v_userNames_1818_);
lean_ctor_set(v_reuseFailAlloc_1835_, 7, v_lAssignment_1819_);
lean_ctor_set(v_reuseFailAlloc_1835_, 8, v___x_1827_);
lean_ctor_set(v_reuseFailAlloc_1835_, 9, v_dAssignment_1821_);
lean_ctor_set(v_reuseFailAlloc_1835_, 10, v_instanceTypedMVars_1822_);
v___x_1829_ = v_reuseFailAlloc_1835_;
goto v_reusejp_1828_;
}
v_reusejp_1828_:
{
lean_object* v___x_1831_; 
if (v_isShared_1811_ == 0)
{
lean_ctor_set(v___x_1810_, 0, v___x_1829_);
v___x_1831_ = v___x_1810_;
goto v_reusejp_1830_;
}
else
{
lean_object* v_reuseFailAlloc_1834_; 
v_reuseFailAlloc_1834_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_1834_, 0, v___x_1829_);
lean_ctor_set(v_reuseFailAlloc_1834_, 1, v_cache_1805_);
lean_ctor_set(v_reuseFailAlloc_1834_, 2, v_zetaDeltaFVarIds_1806_);
lean_ctor_set(v_reuseFailAlloc_1834_, 3, v_postponed_1807_);
lean_ctor_set(v_reuseFailAlloc_1834_, 4, v_diag_1808_);
v___x_1831_ = v_reuseFailAlloc_1834_;
goto v_reusejp_1830_;
}
v_reusejp_1830_:
{
lean_object* v___x_1832_; uint8_t v_tag_1833_; 
v___x_1832_ = lean_st_ref_put(v___y_1801_, v___x_1831_);
v_tag_1833_ = 0;
struct lean_results_1 _res = {v___x_1826_, v_tag_1833_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg___boxed(lean_object* v_mvarId_1838_, lean_object* v_val_1839_, lean_object* v___y_1840_, lean_object* v___y_1841_){
_start:
{
lean_object* v_res_1842_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg(v_mvarId_1838_, v_val_1839_, v___y_1840_);
v_res_1842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1842_, 0, _res.v0);
}
lean_dec(v___y_1840_);
return v_res_1842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___redArg(lean_object* v___y_1843_){
_start:
{
lean_object* v___x_1845_; lean_object* v_ngen_1846_; lean_object* v_namePrefix_1847_; lean_object* v_idx_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1878_; 
v___x_1845_ = lean_st_ref_get(v___y_1843_);
v_ngen_1846_ = lean_ctor_get(v___x_1845_, 2);
lean_inc_ref(v_ngen_1846_);
lean_dec(v___x_1845_);
v_namePrefix_1847_ = lean_ctor_get(v_ngen_1846_, 0);
v_idx_1848_ = lean_ctor_get(v_ngen_1846_, 1);
v_isSharedCheck_1878_ = !lean_is_exclusive(v_ngen_1846_);
if (v_isSharedCheck_1878_ == 0)
{
v___x_1850_ = v_ngen_1846_;
v_isShared_1851_ = v_isSharedCheck_1878_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_idx_1848_);
lean_inc(v_namePrefix_1847_);
lean_dec(v_ngen_1846_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1878_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v_r_1852_; lean_object* v___x_1853_; lean_object* v___x_1854_; lean_object* v___x_1856_; 
lean_inc(v_idx_1848_);
lean_inc(v_namePrefix_1847_);
v_r_1852_ = l_Lean_Name_num___override(v_namePrefix_1847_, v_idx_1848_);
v___x_1853_ = lean_unsigned_to_nat(1u);
v___x_1854_ = lean_nat_add(v_idx_1848_, v___x_1853_);
lean_dec(v_idx_1848_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 1, v___x_1854_);
v___x_1856_ = v___x_1850_;
goto v_reusejp_1855_;
}
else
{
lean_object* v_reuseFailAlloc_1877_; 
v_reuseFailAlloc_1877_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1877_, 0, v_namePrefix_1847_);
lean_ctor_set(v_reuseFailAlloc_1877_, 1, v___x_1854_);
v___x_1856_ = v_reuseFailAlloc_1877_;
goto v_reusejp_1855_;
}
v_reusejp_1855_:
{
lean_object* v___x_1857_; lean_object* v_env_1858_; lean_object* v_nextMacroScope_1859_; lean_object* v_auxDeclNGen_1860_; lean_object* v_traceState_1861_; lean_object* v_cache_1862_; lean_object* v_recordedDeps_1863_; lean_object* v_messages_1864_; lean_object* v_infoState_1865_; lean_object* v_snapshotTasks_1866_; lean_object* v___x_1868_; uint8_t v_isShared_1869_; uint8_t v_isSharedCheck_1875_; 
v___x_1857_ = lean_st_ref_take(v___y_1843_);
v_env_1858_ = lean_ctor_get(v___x_1857_, 0);
v_nextMacroScope_1859_ = lean_ctor_get(v___x_1857_, 1);
v_auxDeclNGen_1860_ = lean_ctor_get(v___x_1857_, 3);
v_traceState_1861_ = lean_ctor_get(v___x_1857_, 4);
v_cache_1862_ = lean_ctor_get(v___x_1857_, 5);
v_recordedDeps_1863_ = lean_ctor_get(v___x_1857_, 6);
v_messages_1864_ = lean_ctor_get(v___x_1857_, 7);
v_infoState_1865_ = lean_ctor_get(v___x_1857_, 8);
v_snapshotTasks_1866_ = lean_ctor_get(v___x_1857_, 9);
v_isSharedCheck_1875_ = !lean_is_exclusive(v___x_1857_);
if (v_isSharedCheck_1875_ == 0)
{
lean_object* v_unused_1876_; 
v_unused_1876_ = lean_ctor_get(v___x_1857_, 2);
lean_dec(v_unused_1876_);
v___x_1868_ = v___x_1857_;
v_isShared_1869_ = v_isSharedCheck_1875_;
goto v_resetjp_1867_;
}
else
{
lean_inc(v_snapshotTasks_1866_);
lean_inc(v_infoState_1865_);
lean_inc(v_messages_1864_);
lean_inc(v_recordedDeps_1863_);
lean_inc(v_cache_1862_);
lean_inc(v_traceState_1861_);
lean_inc(v_auxDeclNGen_1860_);
lean_inc(v_nextMacroScope_1859_);
lean_inc(v_env_1858_);
lean_dec(v___x_1857_);
v___x_1868_ = lean_box(0);
v_isShared_1869_ = v_isSharedCheck_1875_;
goto v_resetjp_1867_;
}
v_resetjp_1867_:
{
lean_object* v___x_1871_; 
if (v_isShared_1869_ == 0)
{
lean_ctor_set(v___x_1868_, 2, v___x_1856_);
v___x_1871_ = v___x_1868_;
goto v_reusejp_1870_;
}
else
{
lean_object* v_reuseFailAlloc_1874_; 
v_reuseFailAlloc_1874_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1874_, 0, v_env_1858_);
lean_ctor_set(v_reuseFailAlloc_1874_, 1, v_nextMacroScope_1859_);
lean_ctor_set(v_reuseFailAlloc_1874_, 2, v___x_1856_);
lean_ctor_set(v_reuseFailAlloc_1874_, 3, v_auxDeclNGen_1860_);
lean_ctor_set(v_reuseFailAlloc_1874_, 4, v_traceState_1861_);
lean_ctor_set(v_reuseFailAlloc_1874_, 5, v_cache_1862_);
lean_ctor_set(v_reuseFailAlloc_1874_, 6, v_recordedDeps_1863_);
lean_ctor_set(v_reuseFailAlloc_1874_, 7, v_messages_1864_);
lean_ctor_set(v_reuseFailAlloc_1874_, 8, v_infoState_1865_);
lean_ctor_set(v_reuseFailAlloc_1874_, 9, v_snapshotTasks_1866_);
v___x_1871_ = v_reuseFailAlloc_1874_;
goto v_reusejp_1870_;
}
v_reusejp_1870_:
{
lean_object* v___x_1872_; uint8_t v_tag_1873_; 
v___x_1872_ = lean_st_ref_put(v___y_1843_, v___x_1871_);
v_tag_1873_ = 0;
struct lean_results_1 _res = {v_r_1852_, v_tag_1873_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___redArg___boxed(lean_object* v___y_1879_, lean_object* v___y_1880_){
_start:
{
lean_object* v_res_1881_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___redArg(v___y_1879_);
v_res_1881_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1881_, 0, _res.v0);
}
lean_dec(v___y_1879_);
return v_res_1881_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2(lean_object* v___y_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_, lean_object* v___y_1890_, lean_object* v___y_1891_){
_start:
{
lean_object* v___y_1893_; uint8_t v___y_1894_; uint8_t v_tag_1895_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___redArg(v___y_1891_);
v___y_1893_ = _res.v0;
v___y_1894_ = _res.v1;
}
v_tag_1895_ = 0;
struct lean_results_1 _res = {v___y_1893_, v_tag_1895_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2___boxed(lean_object* v___y_1896_, lean_object* v___y_1897_, lean_object* v___y_1898_, lean_object* v___y_1899_, lean_object* v___y_1900_, lean_object* v___y_1901_, lean_object* v___y_1902_, lean_object* v___y_1903_, lean_object* v___y_1904_, lean_object* v___y_1905_, lean_object* v___y_1906_){
_start:
{
lean_object* v_res_1907_; 
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2(v___y_1896_, v___y_1897_, v___y_1898_, v___y_1899_, v___y_1900_, v___y_1901_, v___y_1902_, v___y_1903_, v___y_1904_, v___y_1905_);
v_res_1907_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1907_, 0, _res.v0);
}
lean_dec(v___y_1905_);
lean_dec_ref(v___y_1904_);
lean_dec(v___y_1903_);
lean_dec_ref(v___y_1902_);
lean_dec(v___y_1901_);
lean_dec_ref(v___y_1900_);
lean_dec(v___y_1899_);
lean_dec_ref(v___y_1898_);
lean_dec(v___y_1897_);
lean_dec(v___y_1896_);
return v_res_1907_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4(lean_object* v___x_1913_, lean_object* v_a_1914_, uint8_t v___x_1915_, uint8_t v___x_1916_, uint8_t v___x_1917_, lean_object* v_a_1918_, lean_object* v___x_1919_, lean_object* v_expr_1920_, lean_object* v___x_1921_, lean_object* v_val_1922_, lean_object* v_mvarId_1923_, lean_object* v___x_1924_, lean_object* v_a_1925_, lean_object* v___y_1926_, lean_object* v___y_1927_, lean_object* v___y_1928_, lean_object* v___y_1929_, lean_object* v___y_1930_, lean_object* v___y_1931_, lean_object* v___y_1932_, lean_object* v___y_1933_, lean_object* v___y_1934_, lean_object* v___y_1935_){
_start:
{
lean_object* v___y_1937_; uint8_t v___y_1938_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_1913_, v_a_1914_, v___x_1915_, v___x_1916_, v___x_1915_, v___x_1916_, v___x_1917_, v___y_1932_, v___y_1933_, v___y_1934_, v___y_1935_);
v___y_1937_ = _res.v0;
v___y_1938_ = _res.v1;
}
if (v___y_1938_ == 0)
{
lean_object* v___x_1939_; lean_object* v___x_1940_; lean_object* v___x_1941_; lean_object* v___x_1942_; lean_object* v___x_1943_; lean_object* v___x_1944_; lean_object* v___x_1945_; lean_object* v___x_1946_; lean_object* v___x_1947_; lean_object* v___x_1948_; lean_object* v___x_1949_; lean_object* v___x_1950_; lean_object* v___y_1951_; uint8_t v___y_1952_; 
v___x_1939_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___closed__1));
v___x_1940_ = lean_box(0);
v___x_1941_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1941_, 0, v_a_1918_);
lean_ctor_set(v___x_1941_, 1, v___x_1940_);
v___x_1942_ = l_Lean_mkConst(v___x_1939_, v___x_1941_);
v___x_1943_ = lean_unsigned_to_nat(5u);
v___x_1944_ = lean_mk_empty_array_with_capacity(v___x_1943_);
v___x_1945_ = lean_array_push(v___x_1944_, v___x_1919_);
v___x_1946_ = lean_array_push(v___x_1945_, v_expr_1920_);
v___x_1947_ = lean_array_push(v___x_1946_, v___x_1921_);
v___x_1948_ = lean_array_push(v___x_1947_, v_val_1922_);
v___x_1949_ = lean_array_push(v___x_1948_, v___y_1937_);
v___x_1950_ = l_Lean_mkAppN(v___x_1942_, v___x_1949_);
lean_dec_ref(v___x_1949_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg(v_mvarId_1923_, v___x_1950_, v___y_1933_);
v___y_1951_ = _res.v0;
v___y_1952_ = _res.v1;
}
if (v___y_1952_ == 0)
{
lean_object* v___x_1953_; lean_object* v_toGoalState_1954_; lean_object* v___x_1956_; uint8_t v_isShared_1957_; uint8_t v_isSharedCheck_1963_; 
lean_dec(v___y_1951_);
v___x_1953_ = lean_st_ref_get(v___y_1926_);
v_toGoalState_1954_ = lean_ctor_get(v___x_1953_, 0);
v_isSharedCheck_1963_ = !lean_is_exclusive(v___x_1953_);
if (v_isSharedCheck_1963_ == 0)
{
lean_object* v_unused_1964_; 
v_unused_1964_ = lean_ctor_get(v___x_1953_, 1);
lean_dec(v_unused_1964_);
v___x_1956_ = v___x_1953_;
v_isShared_1957_ = v_isSharedCheck_1963_;
goto v_resetjp_1955_;
}
else
{
lean_inc(v_toGoalState_1954_);
lean_dec(v___x_1953_);
v___x_1956_ = lean_box(0);
v_isShared_1957_ = v_isSharedCheck_1963_;
goto v_resetjp_1955_;
}
v_resetjp_1955_:
{
lean_object* v___x_1959_; 
if (v_isShared_1957_ == 0)
{
lean_ctor_set(v___x_1956_, 1, v___x_1924_);
v___x_1959_ = v___x_1956_;
goto v_reusejp_1958_;
}
else
{
lean_object* v_reuseFailAlloc_1962_; 
v_reuseFailAlloc_1962_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1962_, 0, v_toGoalState_1954_);
lean_ctor_set(v_reuseFailAlloc_1962_, 1, v___x_1924_);
v___x_1959_ = v_reuseFailAlloc_1962_;
goto v_reusejp_1958_;
}
v_reusejp_1958_:
{
lean_object* v___x_1960_; uint8_t v_tag_1961_; 
v___x_1960_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1960_, 0, v_a_1925_);
lean_ctor_set(v___x_1960_, 1, v___x_1959_);
v_tag_1961_ = 0;
struct lean_results_1 _res = {v___x_1960_, v_tag_1961_};
return _res;
}
}
}
else
{
uint8_t v_tag_1965_; 
lean_dec(v_a_1925_);
lean_dec(v___x_1924_);
v_tag_1965_ = 1;
struct lean_results_1 _res = {v___y_1951_, v_tag_1965_};
return _res;
}
}
else
{
uint8_t v_tag_1966_; 
lean_dec(v_a_1925_);
lean_dec(v___x_1924_);
lean_dec(v_mvarId_1923_);
lean_dec_ref(v_val_1922_);
lean_dec_ref(v___x_1921_);
lean_dec_ref(v_expr_1920_);
lean_dec_ref(v___x_1919_);
lean_dec(v_a_1918_);
v_tag_1966_ = 1;
struct lean_results_1 _res = {v___y_1937_, v_tag_1966_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___boxed(lean_object** _args){
lean_object* v___x_1967_ = _args[0];
lean_object* v_a_1968_ = _args[1];
lean_object* v___x_1969_ = _args[2];
lean_object* v___x_1970_ = _args[3];
lean_object* v___x_1971_ = _args[4];
lean_object* v_a_1972_ = _args[5];
lean_object* v___x_1973_ = _args[6];
lean_object* v_expr_1974_ = _args[7];
lean_object* v___x_1975_ = _args[8];
lean_object* v_val_1976_ = _args[9];
lean_object* v_mvarId_1977_ = _args[10];
lean_object* v___x_1978_ = _args[11];
lean_object* v_a_1979_ = _args[12];
lean_object* v___y_1980_ = _args[13];
lean_object* v___y_1981_ = _args[14];
lean_object* v___y_1982_ = _args[15];
lean_object* v___y_1983_ = _args[16];
lean_object* v___y_1984_ = _args[17];
lean_object* v___y_1985_ = _args[18];
lean_object* v___y_1986_ = _args[19];
lean_object* v___y_1987_ = _args[20];
lean_object* v___y_1988_ = _args[21];
lean_object* v___y_1989_ = _args[22];
lean_object* v___y_1990_ = _args[23];
_start:
{
uint8_t v___x_170186__boxed_1991_; uint8_t v___x_170187__boxed_1992_; uint8_t v___x_170188__boxed_1993_; lean_object* v_res_1994_; 
v___x_170186__boxed_1991_ = lean_unbox(v___x_1969_);
v___x_170187__boxed_1992_ = lean_unbox(v___x_1970_);
v___x_170188__boxed_1993_ = lean_unbox(v___x_1971_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4(v___x_1967_, v_a_1968_, v___x_170186__boxed_1991_, v___x_170187__boxed_1992_, v___x_170188__boxed_1993_, v_a_1972_, v___x_1973_, v_expr_1974_, v___x_1975_, v_val_1976_, v_mvarId_1977_, v___x_1978_, v_a_1979_, v___y_1980_, v___y_1981_, v___y_1982_, v___y_1983_, v___y_1984_, v___y_1985_, v___y_1986_, v___y_1987_, v___y_1988_, v___y_1989_);
v_res_1994_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1994_, 0, _res.v0);
}
lean_dec(v___y_1989_);
lean_dec_ref(v___y_1988_);
lean_dec(v___y_1987_);
lean_dec_ref(v___y_1986_);
lean_dec(v___y_1985_);
lean_dec_ref(v___y_1984_);
lean_dec(v___y_1983_);
lean_dec_ref(v___y_1982_);
lean_dec(v___y_1981_);
lean_dec(v___y_1980_);
lean_dec_ref(v___x_1967_);
return v_res_1994_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3(lean_object* v___x_2000_, lean_object* v_a_2001_, uint8_t v___x_2002_, uint8_t v___x_2003_, uint8_t v___x_2004_, lean_object* v_a_2005_, lean_object* v___x_2006_, lean_object* v___x_2007_, lean_object* v_expr_2008_, lean_object* v___x_2009_, lean_object* v_val_2010_, lean_object* v_mvarId_2011_, lean_object* v___x_2012_, lean_object* v_a_2013_, lean_object* v___y_2014_, lean_object* v___y_2015_, lean_object* v___y_2016_, lean_object* v___y_2017_, lean_object* v___y_2018_, lean_object* v___y_2019_, lean_object* v___y_2020_, lean_object* v___y_2021_, lean_object* v___y_2022_, lean_object* v___y_2023_){
_start:
{
lean_object* v___y_2025_; uint8_t v___y_2026_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2000_, v_a_2001_, v___x_2002_, v___x_2003_, v___x_2002_, v___x_2003_, v___x_2004_, v___y_2020_, v___y_2021_, v___y_2022_, v___y_2023_);
v___y_2025_ = _res.v0;
v___y_2026_ = _res.v1;
}
if (v___y_2026_ == 0)
{
lean_object* v___x_2027_; lean_object* v___x_2028_; lean_object* v___x_2029_; lean_object* v___x_2030_; lean_object* v___x_2031_; lean_object* v___x_2032_; lean_object* v___x_2033_; lean_object* v___x_2034_; lean_object* v___x_2035_; lean_object* v___x_2036_; lean_object* v___x_2037_; lean_object* v___y_2038_; uint8_t v___y_2039_; 
v___x_2027_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___closed__1));
v___x_2028_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2028_, 0, v_a_2005_);
lean_ctor_set(v___x_2028_, 1, v___x_2006_);
v___x_2029_ = l_Lean_mkConst(v___x_2027_, v___x_2028_);
v___x_2030_ = lean_unsigned_to_nat(5u);
v___x_2031_ = lean_mk_empty_array_with_capacity(v___x_2030_);
v___x_2032_ = lean_array_push(v___x_2031_, v___x_2007_);
v___x_2033_ = lean_array_push(v___x_2032_, v_expr_2008_);
v___x_2034_ = lean_array_push(v___x_2033_, v___x_2009_);
v___x_2035_ = lean_array_push(v___x_2034_, v_val_2010_);
v___x_2036_ = lean_array_push(v___x_2035_, v___y_2025_);
v___x_2037_ = l_Lean_mkAppN(v___x_2029_, v___x_2036_);
lean_dec_ref(v___x_2036_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg(v_mvarId_2011_, v___x_2037_, v___y_2021_);
v___y_2038_ = _res.v0;
v___y_2039_ = _res.v1;
}
if (v___y_2039_ == 0)
{
lean_object* v___x_2040_; lean_object* v_toGoalState_2041_; lean_object* v___x_2043_; uint8_t v_isShared_2044_; uint8_t v_isSharedCheck_2050_; 
lean_dec(v___y_2038_);
v___x_2040_ = lean_st_ref_get(v___y_2014_);
v_toGoalState_2041_ = lean_ctor_get(v___x_2040_, 0);
v_isSharedCheck_2050_ = !lean_is_exclusive(v___x_2040_);
if (v_isSharedCheck_2050_ == 0)
{
lean_object* v_unused_2051_; 
v_unused_2051_ = lean_ctor_get(v___x_2040_, 1);
lean_dec(v_unused_2051_);
v___x_2043_ = v___x_2040_;
v_isShared_2044_ = v_isSharedCheck_2050_;
goto v_resetjp_2042_;
}
else
{
lean_inc(v_toGoalState_2041_);
lean_dec(v___x_2040_);
v___x_2043_ = lean_box(0);
v_isShared_2044_ = v_isSharedCheck_2050_;
goto v_resetjp_2042_;
}
v_resetjp_2042_:
{
lean_object* v___x_2046_; 
if (v_isShared_2044_ == 0)
{
lean_ctor_set(v___x_2043_, 1, v___x_2012_);
v___x_2046_ = v___x_2043_;
goto v_reusejp_2045_;
}
else
{
lean_object* v_reuseFailAlloc_2049_; 
v_reuseFailAlloc_2049_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2049_, 0, v_toGoalState_2041_);
lean_ctor_set(v_reuseFailAlloc_2049_, 1, v___x_2012_);
v___x_2046_ = v_reuseFailAlloc_2049_;
goto v_reusejp_2045_;
}
v_reusejp_2045_:
{
lean_object* v___x_2047_; uint8_t v_tag_2048_; 
v___x_2047_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2047_, 0, v_a_2013_);
lean_ctor_set(v___x_2047_, 1, v___x_2046_);
v_tag_2048_ = 0;
struct lean_results_1 _res = {v___x_2047_, v_tag_2048_};
return _res;
}
}
}
else
{
uint8_t v_tag_2052_; 
lean_dec(v_a_2013_);
lean_dec(v___x_2012_);
v_tag_2052_ = 1;
struct lean_results_1 _res = {v___y_2038_, v_tag_2052_};
return _res;
}
}
else
{
uint8_t v_tag_2053_; 
lean_dec(v_a_2013_);
lean_dec(v___x_2012_);
lean_dec(v_mvarId_2011_);
lean_dec_ref(v_val_2010_);
lean_dec_ref(v___x_2009_);
lean_dec_ref(v_expr_2008_);
lean_dec_ref(v___x_2007_);
lean_dec(v___x_2006_);
lean_dec(v_a_2005_);
v_tag_2053_ = 1;
struct lean_results_1 _res = {v___y_2025_, v_tag_2053_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___boxed(lean_object** _args){
lean_object* v___x_2054_ = _args[0];
lean_object* v_a_2055_ = _args[1];
lean_object* v___x_2056_ = _args[2];
lean_object* v___x_2057_ = _args[3];
lean_object* v___x_2058_ = _args[4];
lean_object* v_a_2059_ = _args[5];
lean_object* v___x_2060_ = _args[6];
lean_object* v___x_2061_ = _args[7];
lean_object* v_expr_2062_ = _args[8];
lean_object* v___x_2063_ = _args[9];
lean_object* v_val_2064_ = _args[10];
lean_object* v_mvarId_2065_ = _args[11];
lean_object* v___x_2066_ = _args[12];
lean_object* v_a_2067_ = _args[13];
lean_object* v___y_2068_ = _args[14];
lean_object* v___y_2069_ = _args[15];
lean_object* v___y_2070_ = _args[16];
lean_object* v___y_2071_ = _args[17];
lean_object* v___y_2072_ = _args[18];
lean_object* v___y_2073_ = _args[19];
lean_object* v___y_2074_ = _args[20];
lean_object* v___y_2075_ = _args[21];
lean_object* v___y_2076_ = _args[22];
lean_object* v___y_2077_ = _args[23];
lean_object* v___y_2078_ = _args[24];
_start:
{
uint8_t v___x_170334__boxed_2079_; uint8_t v___x_170335__boxed_2080_; uint8_t v___x_170336__boxed_2081_; lean_object* v_res_2082_; 
v___x_170334__boxed_2079_ = lean_unbox(v___x_2056_);
v___x_170335__boxed_2080_ = lean_unbox(v___x_2057_);
v___x_170336__boxed_2081_ = lean_unbox(v___x_2058_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3(v___x_2054_, v_a_2055_, v___x_170334__boxed_2079_, v___x_170335__boxed_2080_, v___x_170336__boxed_2081_, v_a_2059_, v___x_2060_, v___x_2061_, v_expr_2062_, v___x_2063_, v_val_2064_, v_mvarId_2065_, v___x_2066_, v_a_2067_, v___y_2068_, v___y_2069_, v___y_2070_, v___y_2071_, v___y_2072_, v___y_2073_, v___y_2074_, v___y_2075_, v___y_2076_, v___y_2077_);
v_res_2082_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2082_, 0, _res.v0);
}
lean_dec(v___y_2077_);
lean_dec_ref(v___y_2076_);
lean_dec(v___y_2075_);
lean_dec_ref(v___y_2074_);
lean_dec(v___y_2073_);
lean_dec_ref(v___y_2072_);
lean_dec(v___y_2071_);
lean_dec_ref(v___y_2070_);
lean_dec(v___y_2069_);
lean_dec(v___y_2068_);
lean_dec_ref(v___x_2054_);
return v_res_2082_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__2(lean_object* v___x_2083_, lean_object* v_a_2084_, uint8_t v___x_2085_, uint8_t v___x_2086_, uint8_t v___x_2087_, lean_object* v_mvarId_2088_, lean_object* v___x_2089_, lean_object* v_a_2090_, lean_object* v___y_2091_, lean_object* v___y_2092_, lean_object* v___y_2093_, lean_object* v___y_2094_, lean_object* v___y_2095_, lean_object* v___y_2096_, lean_object* v___y_2097_, lean_object* v___y_2098_, lean_object* v___y_2099_, lean_object* v___y_2100_){
_start:
{
lean_object* v___y_2102_; uint8_t v___y_2103_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v___x_2083_, v_a_2084_, v___x_2085_, v___x_2086_, v___x_2085_, v___x_2086_, v___x_2087_, v___y_2097_, v___y_2098_, v___y_2099_, v___y_2100_);
v___y_2102_ = _res.v0;
v___y_2103_ = _res.v1;
}
if (v___y_2103_ == 0)
{
lean_object* v___y_2104_; uint8_t v___y_2105_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg(v_mvarId_2088_, v___y_2102_, v___y_2098_);
v___y_2104_ = _res.v0;
v___y_2105_ = _res.v1;
}
if (v___y_2105_ == 0)
{
lean_object* v___x_2106_; lean_object* v_toGoalState_2107_; lean_object* v___x_2109_; uint8_t v_isShared_2110_; uint8_t v_isSharedCheck_2116_; 
lean_dec(v___y_2104_);
v___x_2106_ = lean_st_ref_get(v___y_2091_);
v_toGoalState_2107_ = lean_ctor_get(v___x_2106_, 0);
v_isSharedCheck_2116_ = !lean_is_exclusive(v___x_2106_);
if (v_isSharedCheck_2116_ == 0)
{
lean_object* v_unused_2117_; 
v_unused_2117_ = lean_ctor_get(v___x_2106_, 1);
lean_dec(v_unused_2117_);
v___x_2109_ = v___x_2106_;
v_isShared_2110_ = v_isSharedCheck_2116_;
goto v_resetjp_2108_;
}
else
{
lean_inc(v_toGoalState_2107_);
lean_dec(v___x_2106_);
v___x_2109_ = lean_box(0);
v_isShared_2110_ = v_isSharedCheck_2116_;
goto v_resetjp_2108_;
}
v_resetjp_2108_:
{
lean_object* v___x_2112_; 
if (v_isShared_2110_ == 0)
{
lean_ctor_set(v___x_2109_, 1, v___x_2089_);
v___x_2112_ = v___x_2109_;
goto v_reusejp_2111_;
}
else
{
lean_object* v_reuseFailAlloc_2115_; 
v_reuseFailAlloc_2115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2115_, 0, v_toGoalState_2107_);
lean_ctor_set(v_reuseFailAlloc_2115_, 1, v___x_2089_);
v___x_2112_ = v_reuseFailAlloc_2115_;
goto v_reusejp_2111_;
}
v_reusejp_2111_:
{
lean_object* v___x_2113_; uint8_t v_tag_2114_; 
v___x_2113_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_2113_, 0, v_a_2090_);
lean_ctor_set(v___x_2113_, 1, v___x_2112_);
v_tag_2114_ = 0;
struct lean_results_1 _res = {v___x_2113_, v_tag_2114_};
return _res;
}
}
}
else
{
uint8_t v_tag_2118_; 
lean_dec(v_a_2090_);
lean_dec(v___x_2089_);
v_tag_2118_ = 1;
struct lean_results_1 _res = {v___y_2104_, v_tag_2118_};
return _res;
}
}
else
{
uint8_t v_tag_2119_; 
lean_dec(v_a_2090_);
lean_dec(v___x_2089_);
lean_dec(v_mvarId_2088_);
v_tag_2119_ = 1;
struct lean_results_1 _res = {v___y_2102_, v_tag_2119_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__2___boxed(lean_object** _args){
lean_object* v___x_2120_ = _args[0];
lean_object* v_a_2121_ = _args[1];
lean_object* v___x_2122_ = _args[2];
lean_object* v___x_2123_ = _args[3];
lean_object* v___x_2124_ = _args[4];
lean_object* v_mvarId_2125_ = _args[5];
lean_object* v___x_2126_ = _args[6];
lean_object* v_a_2127_ = _args[7];
lean_object* v___y_2128_ = _args[8];
lean_object* v___y_2129_ = _args[9];
lean_object* v___y_2130_ = _args[10];
lean_object* v___y_2131_ = _args[11];
lean_object* v___y_2132_ = _args[12];
lean_object* v___y_2133_ = _args[13];
lean_object* v___y_2134_ = _args[14];
lean_object* v___y_2135_ = _args[15];
lean_object* v___y_2136_ = _args[16];
lean_object* v___y_2137_ = _args[17];
lean_object* v___y_2138_ = _args[18];
_start:
{
uint8_t v___x_170471__boxed_2139_; uint8_t v___x_170472__boxed_2140_; uint8_t v___x_170473__boxed_2141_; lean_object* v_res_2142_; 
v___x_170471__boxed_2139_ = lean_unbox(v___x_2122_);
v___x_170472__boxed_2140_ = lean_unbox(v___x_2123_);
v___x_170473__boxed_2141_ = lean_unbox(v___x_2124_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__2(v___x_2120_, v_a_2121_, v___x_170471__boxed_2139_, v___x_170472__boxed_2140_, v___x_170473__boxed_2141_, v_mvarId_2125_, v___x_2126_, v_a_2127_, v___y_2128_, v___y_2129_, v___y_2130_, v___y_2131_, v___y_2132_, v___y_2133_, v___y_2134_, v___y_2135_, v___y_2136_, v___y_2137_);
v_res_2142_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2142_, 0, _res.v0);
}
lean_dec(v___y_2137_);
lean_dec_ref(v___y_2136_);
lean_dec(v___y_2135_);
lean_dec_ref(v___y_2134_);
lean_dec(v___y_2133_);
lean_dec_ref(v___y_2132_);
lean_dec(v___y_2131_);
lean_dec_ref(v___y_2130_);
lean_dec(v___y_2129_);
lean_dec(v___y_2128_);
lean_dec_ref(v___x_2120_);
return v_res_2142_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__1(lean_object* v_mvarId_2143_, lean_object* v___x_2144_, lean_object* v_generation_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_, lean_object* v___y_2153_, lean_object* v___y_2154_, lean_object* v___y_2155_){
_start:
{
lean_object* v___y_2157_; uint8_t v___y_2158_; 
lean_inc(v_mvarId_2143_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2143_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
v___y_2157_ = _res.v0;
v___y_2158_ = _res.v1;
}
if (v___y_2158_ == 0)
{
lean_object* v___y_2159_; uint8_t v___y_2160_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprSyntheticOpaqueMVar(v___x_2144_, v___y_2157_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
v___y_2159_ = _res.v0;
v___y_2160_ = _res.v1;
}
if (v___y_2160_ == 0)
{
lean_object* v___y_2161_; uint8_t v___y_2162_; 
lean_inc(v___y_2159_);
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg(v_mvarId_2143_, v___y_2159_, v___y_2153_);
v___y_2161_ = _res.v0;
v___y_2162_ = _res.v1;
}
if (v___y_2162_ == 0)
{
lean_object* v___x_2163_; lean_object* v_toGoalState_2164_; lean_object* v___x_2166_; uint8_t v_isShared_2167_; uint8_t v_isSharedCheck_2174_; 
lean_dec(v___y_2161_);
v___x_2163_ = lean_st_ref_get(v___y_2146_);
v_toGoalState_2164_ = lean_ctor_get(v___x_2163_, 0);
v_isSharedCheck_2174_ = !lean_is_exclusive(v___x_2163_);
if (v_isSharedCheck_2174_ == 0)
{
lean_object* v_unused_2175_; 
v_unused_2175_ = lean_ctor_get(v___x_2163_, 1);
lean_dec(v_unused_2175_);
v___x_2166_ = v___x_2163_;
v_isShared_2167_ = v_isSharedCheck_2174_;
goto v_resetjp_2165_;
}
else
{
lean_inc(v_toGoalState_2164_);
lean_dec(v___x_2163_);
v___x_2166_ = lean_box(0);
v_isShared_2167_ = v_isSharedCheck_2174_;
goto v_resetjp_2165_;
}
v_resetjp_2165_:
{
lean_object* v___x_2168_; lean_object* v___x_2170_; 
v___x_2168_ = l_Lean_Expr_mvarId_x21(v___y_2159_);
lean_dec(v___y_2159_);
if (v_isShared_2167_ == 0)
{
lean_ctor_set(v___x_2166_, 1, v___x_2168_);
v___x_2170_ = v___x_2166_;
goto v_reusejp_2169_;
}
else
{
lean_object* v_reuseFailAlloc_2173_; 
v_reuseFailAlloc_2173_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2173_, 0, v_toGoalState_2164_);
lean_ctor_set(v_reuseFailAlloc_2173_, 1, v___x_2168_);
v___x_2170_ = v_reuseFailAlloc_2173_;
goto v_reusejp_2169_;
}
v_reusejp_2169_:
{
return l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext(v___x_2170_, v_generation_2145_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_, v___y_2153_, v___y_2154_, v___y_2155_);
}
}
}
else
{
uint8_t v_tag_2176_; 
lean_dec(v___y_2159_);
lean_dec(v_generation_2145_);
v_tag_2176_ = 1;
struct lean_results_1 _res = {v___y_2161_, v_tag_2176_};
return _res;
}
}
else
{
uint8_t v_tag_2177_; 
lean_dec(v_generation_2145_);
lean_dec(v_mvarId_2143_);
v_tag_2177_ = 1;
struct lean_results_1 _res = {v___y_2159_, v_tag_2177_};
return _res;
}
}
else
{
uint8_t v_tag_2178_; 
lean_dec(v_generation_2145_);
lean_dec_ref(v___x_2144_);
lean_dec(v_mvarId_2143_);
v_tag_2178_ = 1;
struct lean_results_1 _res = {v___y_2157_, v_tag_2178_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__1___boxed(lean_object* v_mvarId_2179_, lean_object* v___x_2180_, lean_object* v_generation_2181_, lean_object* v___y_2182_, lean_object* v___y_2183_, lean_object* v___y_2184_, lean_object* v___y_2185_, lean_object* v___y_2186_, lean_object* v___y_2187_, lean_object* v___y_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_){
_start:
{
lean_object* v_res_2193_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__1(v_mvarId_2179_, v___x_2180_, v_generation_2181_, v___y_2182_, v___y_2183_, v___y_2184_, v___y_2185_, v___y_2186_, v___y_2187_, v___y_2188_, v___y_2189_, v___y_2190_, v___y_2191_);
v_res_2193_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2193_, 0, _res.v0);
}
lean_dec(v___y_2191_);
lean_dec_ref(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec_ref(v___y_2188_);
lean_dec(v___y_2187_);
lean_dec_ref(v___y_2186_);
lean_dec(v___y_2185_);
lean_dec_ref(v___y_2184_);
lean_dec(v___y_2183_);
lean_dec(v___y_2182_);
return v_res_2193_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__2(void){
_start:
{
lean_object* v___x_2198_; lean_object* v___x_2199_; lean_object* v___x_2200_; 
v___x_2198_ = lean_box(0);
v___x_2199_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__1));
v___x_2200_ = l_Lean_mkConst(v___x_2199_, v___x_2198_);
return v___x_2200_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5(lean_object* v_goal_2201_, lean_object* v_generation_2202_, lean_object* v___y_2203_, lean_object* v___y_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_){
_start:
{
lean_object* v___x_2213_; lean_object* v_a_2215_; lean_object* v___y_2220_; lean_object* v___x_2224_; lean_object* v_mvarId_2225_; lean_object* v___x_2227_; uint8_t v_isShared_2228_; uint8_t v_isSharedCheck_2410_; 
lean_inc_ref(v_goal_2201_);
v___x_2213_ = lean_st_mk_ref(v_goal_2201_);
v___x_2224_ = lean_st_ref_get(v___x_2213_);
v_mvarId_2225_ = lean_ctor_get(v___x_2224_, 1);
v_isSharedCheck_2410_ = !lean_is_exclusive(v___x_2224_);
if (v_isSharedCheck_2410_ == 0)
{
lean_object* v_unused_2411_; 
v_unused_2411_ = lean_ctor_get(v___x_2224_, 0);
lean_dec(v_unused_2411_);
v___x_2227_ = v___x_2224_;
v_isShared_2228_ = v_isSharedCheck_2410_;
goto v_resetjp_2226_;
}
else
{
lean_inc(v_mvarId_2225_);
lean_dec(v___x_2224_);
v___x_2227_ = lean_box(0);
v_isShared_2228_ = v_isSharedCheck_2410_;
goto v_resetjp_2226_;
}
v___jp_2214_:
{
lean_object* v___x_2216_; lean_object* v___x_2217_; uint8_t v_tag_2218_; 
v___x_2216_ = lean_st_ref_get(v___x_2213_);
lean_dec(v___x_2213_);
v___x_2217_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2217_, 0, v_a_2215_);
lean_ctor_set(v___x_2217_, 1, v___x_2216_);
v_tag_2218_ = 0;
struct lean_results_1 _res = {v___x_2217_, v_tag_2218_};
return _res;
}
v___jp_2219_:
{
if (lean_ptr_tag(v___y_2220_) == 0)
{
lean_object* v_a_2221_; 
v_a_2221_ = lean_ctor_get(v___y_2220_, 0);
lean_inc(v_a_2221_);
lean_dec_ref_known(v___y_2220_, 1);
v_a_2215_ = v_a_2221_;
goto v___jp_2214_;
}
else
{
lean_object* v_a_2222_; uint8_t v_tag_2223_; 
lean_dec(v___x_2213_);
v_a_2222_ = lean_ctor_get(v___y_2220_, 0);
lean_inc(v_a_2222_);
lean_dec_ref_known(v___y_2220_, 1);
v_tag_2223_ = 1;
struct lean_results_1 _res = {v_a_2222_, v_tag_2223_};
return _res;
}
}
v_resetjp_2226_:
{
lean_object* v___y_2229_; uint8_t v___y_2230_; 
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_2225_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2229_ = _res.v0;
v___y_2230_ = _res.v1;
}
if (v___y_2230_ == 0)
{
uint8_t v___x_2231_; uint8_t v___x_2232_; 
v___x_2231_ = l_Lean_Expr_isForall(v___y_2229_);
v___x_2232_ = 1;
if (v___x_2231_ == 0)
{
uint8_t v___x_2233_; 
lean_del_object(v___x_2227_);
v___x_2233_ = l_Lean_Expr_isLet(v___y_2229_);
if (v___x_2233_ == 0)
{
lean_object* v___x_2234_; 
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2208_);
lean_dec(v_generation_2202_);
v___x_2234_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2234_, 0, v_goal_2201_);
v_a_2215_ = v___x_2234_;
goto v___jp_2214_;
}
else
{
lean_object* v___y_2235_; uint8_t v___y_2236_; 
lean_dec_ref(v_goal_2201_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getConfig___redArg(v___y_2204_);
v___y_2235_ = _res.v0;
v___y_2236_ = _res.v1;
}
if (v___y_2236_ == 0)
{
uint8_t v_zetaDelta_2237_; 
v_zetaDelta_2237_ = lean_ctor_get_uint8(v___y_2235_, sizeof(void*)*19 + 20);
lean_dec(v___y_2235_);
if (v_zetaDelta_2237_ == 0)
{
lean_object* v___y_2238_; uint8_t v___y_2239_; 
lean_dec(v___y_2229_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1(v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2238_ = _res.v0;
v___y_2239_ = _res.v1;
}
if (v___y_2239_ == 0)
{
lean_object* v___f_2240_; lean_object* v___x_2241_; lean_object* v_mvarId_2242_; lean_object* v___x_2243_; 
v___f_2240_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__0___boxed), 13, 2);
lean_closure_set(v___f_2240_, 0, v___y_2238_);
lean_closure_set(v___f_2240_, 1, v_generation_2202_);
v___x_2241_ = lean_st_ref_get(v___x_2213_);
v_mvarId_2242_ = lean_ctor_get(v___x_2241_, 1);
lean_inc(v_mvarId_2242_);
lean_dec(v___x_2241_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(v_mvarId_2242_, v___f_2240_, v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___x_2243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2243_, 0, _res.v0);
}
lean_dec_ref(v___y_2208_);
v___y_2220_ = v___x_2243_;
goto v___jp_2219_;
}
else
{
uint8_t v_tag_2244_; 
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
lean_dec(v_generation_2202_);
v_tag_2244_ = 1;
struct lean_results_1 _res = {v___y_2238_, v_tag_2244_};
return _res;
}
}
else
{
lean_object* v___x_2245_; lean_object* v___x_2246_; lean_object* v___x_2247_; lean_object* v_mvarId_2248_; lean_object* v___f_2249_; lean_object* v___x_2250_; 
v___x_2245_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isPattern___closed__0));
v___x_2246_ = l_Lean_Meta_expandLet(v___y_2229_, v___x_2245_, v___x_2232_);
lean_dec(v___y_2229_);
v___x_2247_ = lean_st_ref_get(v___x_2213_);
v_mvarId_2248_ = lean_ctor_get(v___x_2247_, 1);
lean_inc_n(v_mvarId_2248_, 2);
lean_dec(v___x_2247_);
v___f_2249_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__1___boxed), 14, 3);
lean_closure_set(v___f_2249_, 0, v_mvarId_2248_);
lean_closure_set(v___f_2249_, 1, v___x_2246_);
lean_closure_set(v___f_2249_, 2, v_generation_2202_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(v_mvarId_2248_, v___f_2249_, v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___x_2250_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2250_, 0, _res.v0);
}
lean_dec_ref(v___y_2208_);
v___y_2220_ = v___x_2250_;
goto v___jp_2219_;
}
}
else
{
uint8_t v_tag_2251_; 
lean_dec(v___y_2229_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
lean_dec(v_generation_2202_);
v_tag_2251_ = 1;
struct lean_results_1 _res = {v___y_2235_, v_tag_2251_};
return _res;
}
}
}
else
{
lean_object* v___x_2252_; lean_object* v___y_2253_; uint8_t v___y_2254_; 
lean_dec_ref(v_goal_2201_);
v___x_2252_ = l_Lean_Expr_bindingDomain_x21(v___y_2229_);
lean_inc_ref(v___x_2252_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___x_2252_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2253_ = _res.v0;
v___y_2254_ = _res.v1;
}
if (v___y_2254_ == 0)
{
uint8_t v___x_2255_; 
v___x_2255_ = lean_unbox(v___y_2253_);
lean_dec(v___y_2253_);
if (v___x_2255_ == 0)
{
lean_object* v___y_2256_; uint8_t v___y_2257_; 
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_dec(v_generation_2202_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1(v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2256_ = _res.v0;
v___y_2257_ = _res.v1;
}
lean_dec_ref(v___y_2208_);
if (v___y_2257_ == 0)
{
lean_object* v___x_2258_; lean_object* v___x_2260_; 
v___x_2258_ = lean_st_ref_get(v___x_2213_);
if (v_isShared_2228_ == 0)
{
lean_ctor_set_tag(v___x_2227_, 3);
lean_ctor_set(v___x_2227_, 1, v___x_2258_);
lean_ctor_set(v___x_2227_, 0, v___y_2256_);
v___x_2260_ = v___x_2227_;
goto v_reusejp_2259_;
}
else
{
lean_object* v_reuseFailAlloc_2261_; 
v_reuseFailAlloc_2261_ = lean_alloc_ctor(3, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2261_, 0, v___y_2256_);
lean_ctor_set(v_reuseFailAlloc_2261_, 1, v___x_2258_);
v___x_2260_ = v_reuseFailAlloc_2261_;
goto v_reusejp_2259_;
}
v_reusejp_2259_:
{
v_a_2215_ = v___x_2260_;
goto v___jp_2214_;
}
}
else
{
uint8_t v_tag_2262_; 
lean_del_object(v___x_2227_);
lean_dec(v___x_2213_);
v_tag_2262_ = 1;
struct lean_results_1 _res = {v___y_2256_, v_tag_2262_};
return _res;
}
}
else
{
uint8_t v___x_2263_; lean_object* v___y_2264_; uint8_t v___y_2265_; 
lean_del_object(v___x_2227_);
v___x_2263_ = 0;
lean_inc(v_generation_2202_);
lean_inc_ref(v___x_2252_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkIrrelevant_x3f(v___x_2252_, v_generation_2202_, v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2264_ = _res.v0;
v___y_2265_ = _res.v1;
}
if (v___y_2265_ == 0)
{
if (lean_obj_tag(v___y_2264_) == 1)
{
lean_object* v_val_2266_; lean_object* v___x_2268_; uint8_t v_isShared_2269_; uint8_t v_isSharedCheck_2281_; 
lean_dec(v___y_2229_);
v_val_2266_ = lean_ctor_get(v___y_2264_, 0);
v_isSharedCheck_2281_ = !lean_is_exclusive(v___y_2264_);
if (v_isSharedCheck_2281_ == 0)
{
v___x_2268_ = v___y_2264_;
v_isShared_2269_ = v_isSharedCheck_2281_;
goto v_resetjp_2267_;
}
else
{
lean_inc(v_val_2266_);
lean_dec(v___y_2264_);
v___x_2268_ = lean_box(0);
v_isShared_2269_ = v_isSharedCheck_2281_;
goto v_resetjp_2267_;
}
v_resetjp_2267_:
{
lean_object* v___y_2270_; uint8_t v___y_2271_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_intro1(v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2270_ = _res.v0;
v___y_2271_ = _res.v1;
}
if (v___y_2271_ == 0)
{
lean_object* v___x_2272_; lean_object* v___y_2273_; uint8_t v___y_2274_; 
v___x_2272_ = l_Lean_mkFVar(v___y_2270_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_skipFact___redArg(v___x_2272_, v___x_2252_, v_val_2266_, v_generation_2202_, v___x_2213_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2273_ = _res.v0;
v___y_2274_ = _res.v1;
}
lean_dec_ref(v___y_2208_);
if (v___y_2274_ == 0)
{
lean_object* v___x_2275_; lean_object* v___x_2277_; 
lean_dec(v___y_2273_);
v___x_2275_ = lean_st_ref_get(v___x_2213_);
if (v_isShared_2269_ == 0)
{
lean_ctor_set_tag(v___x_2268_, 2);
lean_ctor_set(v___x_2268_, 0, v___x_2275_);
v___x_2277_ = v___x_2268_;
goto v_reusejp_2276_;
}
else
{
lean_object* v_reuseFailAlloc_2278_; 
v_reuseFailAlloc_2278_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2278_, 0, v___x_2275_);
v___x_2277_ = v_reuseFailAlloc_2278_;
goto v_reusejp_2276_;
}
v_reusejp_2276_:
{
v_a_2215_ = v___x_2277_;
goto v___jp_2214_;
}
}
else
{
uint8_t v_tag_2279_; 
lean_del_object(v___x_2268_);
lean_dec(v___x_2213_);
v_tag_2279_ = 1;
struct lean_results_1 _res = {v___y_2273_, v_tag_2279_};
return _res;
}
}
else
{
uint8_t v_tag_2280_; 
lean_del_object(v___x_2268_);
lean_dec(v_val_2266_);
lean_dec_ref(v___x_2252_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
lean_dec(v_generation_2202_);
v_tag_2280_ = 1;
struct lean_results_1 _res = {v___y_2270_, v_tag_2280_};
return _res;
}
}
}
else
{
lean_object* v___x_2282_; lean_object* v_mvarId_2283_; lean_object* v___x_2285_; uint8_t v_isShared_2286_; uint8_t v_isSharedCheck_2405_; 
lean_dec(v___y_2264_);
lean_dec(v_generation_2202_);
v___x_2282_ = lean_st_ref_get(v___x_2213_);
v_mvarId_2283_ = lean_ctor_get(v___x_2282_, 1);
v_isSharedCheck_2405_ = !lean_is_exclusive(v___x_2282_);
if (v_isSharedCheck_2405_ == 0)
{
lean_object* v_unused_2406_; 
v_unused_2406_ = lean_ctor_get(v___x_2282_, 0);
lean_dec(v_unused_2406_);
v___x_2285_ = v___x_2282_;
v_isShared_2286_ = v_isSharedCheck_2405_;
goto v_resetjp_2284_;
}
else
{
lean_inc(v_mvarId_2283_);
lean_dec(v___x_2282_);
v___x_2285_ = lean_box(0);
v_isShared_2286_ = v_isSharedCheck_2405_;
goto v_resetjp_2284_;
}
v_resetjp_2284_:
{
lean_object* v___y_2287_; uint8_t v___y_2288_; 
lean_inc(v_mvarId_2283_);
{
struct lean_results_1 _res = l_Lean_MVarId_getTag(v_mvarId_2283_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2287_ = _res.v0;
v___y_2288_ = _res.v1;
}
if (v___y_2288_ == 0)
{
lean_object* v___x_2289_; lean_object* v___y_2290_; uint8_t v___y_2291_; 
v___x_2289_ = l_Lean_Expr_bindingBody_x21(v___y_2229_);
{
struct lean_results_1 _res = l_Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2(v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2290_ = _res.v0;
v___y_2291_ = _res.v1;
}
if (v___y_2291_ == 0)
{
lean_object* v___y_2292_; uint8_t v___y_2293_; 
lean_inc(v___y_2290_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_registerFVarAnchor___redArg(v___y_2290_, v___x_2213_, v___y_2204_, v___y_2205_);
v___y_2292_ = _res.v0;
v___y_2293_ = _res.v1;
}
if (v___y_2293_ == 0)
{
lean_object* v___x_2294_; lean_object* v___y_2295_; uint8_t v___y_2296_; 
lean_dec(v___y_2292_);
lean_inc(v___y_2290_);
v___x_2294_ = l_Lean_mkFVar(v___y_2290_);
lean_inc_ref(v___x_2252_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_preprocessHypothesis(v___x_2252_, v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2295_ = _res.v0;
v___y_2296_ = _res.v1;
}
if (v___y_2296_ == 0)
{
lean_object* v_lctx_2297_; lean_object* v_localInstances_2298_; lean_object* v_expr_2299_; lean_object* v_proof_x3f_2300_; lean_object* v___x_2301_; lean_object* v___y_2302_; uint8_t v___y_2303_; 
v_lctx_2297_ = lean_ctor_get(v___y_2208_, 2);
v_localInstances_2298_ = lean_ctor_get(v___y_2208_, 3);
v_expr_2299_ = lean_ctor_get(v___y_2295_, 0);
lean_inc_ref_n(v_expr_2299_, 2);
v_proof_x3f_2300_ = lean_ctor_get(v___y_2295_, 1);
lean_inc(v_proof_x3f_2300_);
lean_dec(v___y_2295_);
v___x_2301_ = l_Lean_Expr_bindingName_x21(v___y_2229_);
lean_inc(v___x_2301_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkCleanName(v___x_2301_, v_expr_2299_, v___x_2213_, v___y_2203_, v___y_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2302_ = _res.v0;
v___y_2303_ = _res.v1;
}
if (v___y_2303_ == 0)
{
uint8_t v___x_2304_; uint8_t v___x_2305_; lean_object* v___x_2306_; lean_object* v___y_2308_; lean_object* v___y_2309_; lean_object* v___y_2310_; lean_object* v___y_2311_; lean_object* v___y_2312_; lean_object* v___y_2313_; lean_object* v___y_2314_; lean_object* v___y_2315_; lean_object* v___y_2316_; lean_object* v___y_2317_; lean_object* v___y_2318_; lean_object* v___y_2319_; lean_object* v_localInsts_2336_; lean_object* v___y_2337_; lean_object* v___y_2338_; lean_object* v___y_2339_; lean_object* v___y_2340_; lean_object* v___y_2341_; lean_object* v___y_2342_; lean_object* v___y_2343_; lean_object* v___y_2344_; lean_object* v___y_2345_; lean_object* v___y_2346_; lean_object* v___y_2392_; uint8_t v___y_2393_; 
v___x_2304_ = l_Lean_Expr_bindingInfo_x21(v___y_2229_);
v___x_2305_ = 0;
lean_inc_ref_n(v_expr_2299_, 2);
lean_inc(v___y_2290_);
lean_inc_ref(v_lctx_2297_);
v___x_2306_ = l_Lean_LocalContext_mkLocalDecl(v_lctx_2297_, v___y_2290_, v___y_2302_, v_expr_2299_, v___x_2304_, v___x_2305_);
{
struct lean_results_1 _res = l_Lean_Meta_isClass_x3f(v_expr_2299_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_);
v___y_2392_ = _res.v0;
v___y_2393_ = _res.v1;
}
if (v___y_2393_ == 0)
{
if (lean_obj_tag(v___y_2392_) == 1)
{
lean_object* v_val_2394_; lean_object* v___x_2396_; 
v_val_2394_ = lean_ctor_get(v___y_2392_, 0);
lean_inc(v_val_2394_);
lean_dec_ref_known(v___y_2392_, 1);
lean_inc_ref(v___x_2294_);
if (v_isShared_2286_ == 0)
{
lean_ctor_set(v___x_2285_, 1, v___x_2294_);
lean_ctor_set(v___x_2285_, 0, v_val_2394_);
v___x_2396_ = v___x_2285_;
goto v_reusejp_2395_;
}
else
{
lean_object* v_reuseFailAlloc_2398_; 
v_reuseFailAlloc_2398_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2398_, 0, v_val_2394_);
lean_ctor_set(v_reuseFailAlloc_2398_, 1, v___x_2294_);
v___x_2396_ = v_reuseFailAlloc_2398_;
goto v_reusejp_2395_;
}
v_reusejp_2395_:
{
lean_object* v___x_2397_; 
lean_inc_ref(v_localInstances_2298_);
v___x_2397_ = lean_array_push(v_localInstances_2298_, v___x_2396_);
lean_inc(v___x_2213_);
v_localInsts_2336_ = v___x_2397_;
v___y_2337_ = v___x_2213_;
v___y_2338_ = v___y_2203_;
v___y_2339_ = v___y_2204_;
v___y_2340_ = v___y_2205_;
v___y_2341_ = v___y_2206_;
v___y_2342_ = v___y_2207_;
v___y_2343_ = v___y_2208_;
v___y_2344_ = v___y_2209_;
v___y_2345_ = v___y_2210_;
v___y_2346_ = v___y_2211_;
goto v___jp_2335_;
}
}
else
{
lean_inc_ref(v_localInstances_2298_);
lean_dec(v___y_2392_);
lean_del_object(v___x_2285_);
lean_inc(v___x_2213_);
v_localInsts_2336_ = v_localInstances_2298_;
v___y_2337_ = v___x_2213_;
v___y_2338_ = v___y_2203_;
v___y_2339_ = v___y_2204_;
v___y_2340_ = v___y_2205_;
v___y_2341_ = v___y_2206_;
v___y_2342_ = v___y_2207_;
v___y_2343_ = v___y_2208_;
v___y_2344_ = v___y_2209_;
v___y_2345_ = v___y_2210_;
v___y_2346_ = v___y_2211_;
goto v___jp_2335_;
}
}
else
{
uint8_t v_tag_2399_; 
lean_dec_ref(v___x_2306_);
lean_dec(v___x_2301_);
lean_dec(v_proof_x3f_2300_);
lean_dec_ref(v_expr_2299_);
lean_dec_ref(v___x_2294_);
lean_dec(v___y_2290_);
lean_dec_ref(v___x_2289_);
lean_dec(v___y_2287_);
lean_del_object(v___x_2285_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
v_tag_2399_ = 1;
struct lean_results_1 _res = {v___y_2392_, v_tag_2399_};
return _res;
}
v___jp_2307_:
{
uint8_t v___x_2320_; lean_object* v___x_2321_; lean_object* v___y_2322_; uint8_t v___y_2323_; 
v___x_2320_ = 2;
v___x_2321_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___x_2306_, v___y_2314_, v___y_2319_, v___x_2320_, v___y_2287_, v___x_2321_, v___y_2313_, v___y_2309_, v___y_2316_, v___y_2308_);
v___y_2322_ = _res.v0;
v___y_2323_ = _res.v1;
}
if (v___y_2323_ == 0)
{
lean_object* v___x_2324_; lean_object* v___x_2325_; lean_object* v___x_2326_; lean_object* v___x_2327_; uint8_t v___x_2328_; lean_object* v___x_2329_; lean_object* v___x_2330_; lean_object* v___x_2331_; lean_object* v___f_2332_; lean_object* v___x_2333_; 
v___x_2324_ = l_Lean_Expr_mvarId_x21(v___y_2322_);
v___x_2325_ = lean_unsigned_to_nat(1u);
v___x_2326_ = lean_mk_empty_array_with_capacity(v___x_2325_);
v___x_2327_ = lean_array_push(v___x_2326_, v___x_2294_);
v___x_2328_ = 1;
v___x_2329_ = lean_box(v___x_2263_);
v___x_2330_ = lean_box(v___x_2232_);
v___x_2331_ = lean_box(v___x_2328_);
lean_inc(v___x_2324_);
v___f_2332_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__2___boxed), 19, 8);
lean_closure_set(v___f_2332_, 0, v___x_2327_);
lean_closure_set(v___f_2332_, 1, v___y_2322_);
lean_closure_set(v___f_2332_, 2, v___x_2329_);
lean_closure_set(v___f_2332_, 3, v___x_2330_);
lean_closure_set(v___f_2332_, 4, v___x_2331_);
lean_closure_set(v___f_2332_, 5, v_mvarId_2283_);
lean_closure_set(v___f_2332_, 6, v___x_2324_);
lean_closure_set(v___f_2332_, 7, v___y_2290_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(v___x_2324_, v___f_2332_, v___y_2312_, v___y_2311_, v___y_2315_, v___y_2318_, v___y_2317_, v___y_2310_, v___y_2313_, v___y_2309_, v___y_2316_, v___y_2308_);
v___x_2333_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2333_, 0, _res.v0);
}
lean_dec_ref(v___y_2313_);
lean_dec(v___y_2312_);
v___y_2220_ = v___x_2333_;
goto v___jp_2219_;
}
else
{
uint8_t v_tag_2334_; 
lean_dec_ref(v___y_2313_);
lean_dec(v___y_2312_);
lean_dec_ref(v___x_2294_);
lean_dec(v___y_2290_);
lean_dec(v_mvarId_2283_);
lean_dec(v___x_2213_);
v_tag_2334_ = 1;
struct lean_results_1 _res = {v___y_2322_, v_tag_2334_};
return _res;
}
}
v___jp_2335_:
{
if (!lean_is_scalar(v_proof_x3f_2300_))
{
lean_object* v_val_2349_; uint8_t v___x_2350_; 
v_val_2349_ = lean_ctor_get(v_proof_x3f_2300_, 0);
lean_inc(v_val_2349_);
lean_dec_ref_known(v_proof_x3f_2300_, 1);
v___x_2350_ = l_Lean_Expr_isArrow(v___y_2229_);
lean_dec(v___y_2229_);
if (v___x_2350_ == 0)
{
lean_object* v___x_2351_; lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v___x_2355_; lean_object* v___y_2356_; uint8_t v___y_2357_; 
lean_inc_ref(v___x_2289_);
lean_inc_ref_n(v___x_2252_, 2);
v___x_2351_ = l_Lean_mkLambda(v___x_2301_, v___x_2304_, v___x_2252_, v___x_2289_);
v___x_2352_ = lean_box(0);
v___x_2353_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__2, &l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__2_once, _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___closed__2);
lean_inc_ref(v___x_2294_);
lean_inc(v_val_2349_);
lean_inc_ref(v_expr_2299_);
v___x_2354_ = l_Lean_mkApp4(v___x_2353_, v___x_2252_, v_expr_2299_, v_val_2349_, v___x_2294_);
v___x_2355_ = lean_expr_instantiate1(v___x_2289_, v___x_2354_);
lean_dec_ref(v___x_2354_);
lean_dec_ref(v___x_2289_);
lean_inc_ref(v___x_2355_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_2355_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_);
v___y_2356_ = _res.v0;
v___y_2357_ = _res.v1;
}
if (v___y_2357_ == 0)
{
uint8_t v___x_2358_; lean_object* v___x_2359_; lean_object* v___y_2360_; uint8_t v___y_2361_; 
v___x_2358_ = 2;
v___x_2359_ = lean_unsigned_to_nat(0u);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___x_2306_, v_localInsts_2336_, v___x_2355_, v___x_2358_, v___y_2287_, v___x_2359_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_);
v___y_2360_ = _res.v0;
v___y_2361_ = _res.v1;
}
if (v___y_2361_ == 0)
{
lean_object* v___x_2362_; lean_object* v___x_2363_; lean_object* v___x_2364_; lean_object* v___x_2365_; uint8_t v___x_2366_; lean_object* v___x_2367_; lean_object* v___x_2368_; lean_object* v___x_2369_; lean_object* v___f_2370_; lean_object* v___x_2371_; 
v___x_2362_ = l_Lean_Expr_mvarId_x21(v___y_2360_);
v___x_2363_ = lean_unsigned_to_nat(1u);
v___x_2364_ = lean_mk_empty_array_with_capacity(v___x_2363_);
v___x_2365_ = lean_array_push(v___x_2364_, v___x_2294_);
v___x_2366_ = 1;
v___x_2367_ = lean_box(v___x_2350_);
v___x_2368_ = lean_box(v___x_2232_);
v___x_2369_ = lean_box(v___x_2366_);
lean_inc(v___x_2362_);
v___f_2370_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__3___boxed), 25, 14);
lean_closure_set(v___f_2370_, 0, v___x_2365_);
lean_closure_set(v___f_2370_, 1, v___y_2360_);
lean_closure_set(v___f_2370_, 2, v___x_2367_);
lean_closure_set(v___f_2370_, 3, v___x_2368_);
lean_closure_set(v___f_2370_, 4, v___x_2369_);
lean_closure_set(v___f_2370_, 5, v___y_2356_);
lean_closure_set(v___f_2370_, 6, v___x_2352_);
lean_closure_set(v___f_2370_, 7, v___x_2252_);
lean_closure_set(v___f_2370_, 8, v_expr_2299_);
lean_closure_set(v___f_2370_, 9, v___x_2351_);
lean_closure_set(v___f_2370_, 10, v_val_2349_);
lean_closure_set(v___f_2370_, 11, v_mvarId_2283_);
lean_closure_set(v___f_2370_, 12, v___x_2362_);
lean_closure_set(v___f_2370_, 13, v___y_2290_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(v___x_2362_, v___f_2370_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_);
v___x_2371_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2371_, 0, _res.v0);
}
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2337_);
v___y_2220_ = v___x_2371_;
goto v___jp_2219_;
}
else
{
uint8_t v_tag_2372_; 
lean_dec(v___y_2356_);
lean_dec_ref(v___x_2351_);
lean_dec(v_val_2349_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2337_);
lean_dec_ref(v_expr_2299_);
lean_dec_ref(v___x_2294_);
lean_dec(v___y_2290_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___x_2213_);
v_tag_2372_ = 1;
struct lean_results_1 _res = {v___y_2360_, v_tag_2372_};
return _res;
}
}
else
{
uint8_t v_tag_2373_; 
lean_dec_ref(v___x_2355_);
lean_dec_ref(v___x_2351_);
lean_dec(v_val_2349_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2337_);
lean_dec_ref(v_localInsts_2336_);
lean_dec_ref(v___x_2306_);
lean_dec_ref(v_expr_2299_);
lean_dec_ref(v___x_2294_);
lean_dec(v___y_2290_);
lean_dec(v___y_2287_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___x_2213_);
v_tag_2373_ = 1;
struct lean_results_1 _res = {v___y_2356_, v_tag_2373_};
return _res;
}
}
else
{
lean_object* v___y_2374_; uint8_t v___y_2375_; 
lean_dec(v___x_2301_);
lean_inc_ref(v___x_2289_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v___x_2289_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_);
v___y_2374_ = _res.v0;
v___y_2375_ = _res.v1;
}
if (v___y_2375_ == 0)
{
uint8_t v___x_2376_; lean_object* v___x_2377_; lean_object* v___y_2378_; uint8_t v___y_2379_; 
v___x_2376_ = 2;
v___x_2377_ = lean_unsigned_to_nat(0u);
lean_inc_ref(v___x_2289_);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVarAt(v___x_2306_, v_localInsts_2336_, v___x_2289_, v___x_2376_, v___y_2287_, v___x_2377_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_);
v___y_2378_ = _res.v0;
v___y_2379_ = _res.v1;
}
if (v___y_2379_ == 0)
{
lean_object* v___x_2380_; lean_object* v___x_2381_; lean_object* v___x_2382_; lean_object* v___x_2383_; uint8_t v___x_2384_; lean_object* v___x_2385_; lean_object* v___x_2386_; lean_object* v___x_2387_; lean_object* v___f_2388_; lean_object* v___x_2389_; 
v___x_2380_ = l_Lean_Expr_mvarId_x21(v___y_2378_);
v___x_2381_ = lean_unsigned_to_nat(1u);
v___x_2382_ = lean_mk_empty_array_with_capacity(v___x_2381_);
v___x_2383_ = lean_array_push(v___x_2382_, v___x_2294_);
v___x_2384_ = 1;
v___x_2385_ = lean_box(v___x_2263_);
v___x_2386_ = lean_box(v___x_2232_);
v___x_2387_ = lean_box(v___x_2384_);
lean_inc(v___x_2380_);
v___f_2388_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__4___boxed), 24, 13);
lean_closure_set(v___f_2388_, 0, v___x_2383_);
lean_closure_set(v___f_2388_, 1, v___y_2378_);
lean_closure_set(v___f_2388_, 2, v___x_2385_);
lean_closure_set(v___f_2388_, 3, v___x_2386_);
lean_closure_set(v___f_2388_, 4, v___x_2387_);
lean_closure_set(v___f_2388_, 5, v___y_2374_);
lean_closure_set(v___f_2388_, 6, v___x_2252_);
lean_closure_set(v___f_2388_, 7, v_expr_2299_);
lean_closure_set(v___f_2388_, 8, v___x_2289_);
lean_closure_set(v___f_2388_, 9, v_val_2349_);
lean_closure_set(v___f_2388_, 10, v_mvarId_2283_);
lean_closure_set(v___f_2388_, 11, v___x_2380_);
lean_closure_set(v___f_2388_, 12, v___y_2290_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__0___redArg(v___x_2380_, v___f_2388_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_, v___y_2343_, v___y_2344_, v___y_2345_, v___y_2346_);
v___x_2389_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_2389_, 0, _res.v0);
}
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2337_);
v___y_2220_ = v___x_2389_;
goto v___jp_2219_;
}
else
{
uint8_t v_tag_2390_; 
lean_dec(v___y_2374_);
lean_dec(v_val_2349_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2337_);
lean_dec_ref(v_expr_2299_);
lean_dec_ref(v___x_2294_);
lean_dec(v___y_2290_);
lean_dec_ref(v___x_2289_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___x_2213_);
v_tag_2390_ = 1;
struct lean_results_1 _res = {v___y_2378_, v_tag_2390_};
return _res;
}
}
else
{
uint8_t v_tag_2391_; 
lean_dec(v_val_2349_);
lean_dec_ref(v___y_2343_);
lean_dec(v___y_2337_);
lean_dec_ref(v_localInsts_2336_);
lean_dec_ref(v___x_2306_);
lean_dec_ref(v_expr_2299_);
lean_dec_ref(v___x_2294_);
lean_dec(v___y_2290_);
lean_dec_ref(v___x_2289_);
lean_dec(v___y_2287_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___x_2213_);
v_tag_2391_ = 1;
struct lean_results_1 _res = {v___y_2374_, v_tag_2391_};
return _res;
}
}
}
else
{
uint8_t v___x_2347_; 
lean_dec(v___x_2301_);
lean_dec_ref(v_expr_2299_);
lean_dec_ref(v___x_2252_);
v___x_2347_ = l_Lean_Expr_isArrow(v___y_2229_);
lean_dec(v___y_2229_);
if (v___x_2347_ == 0)
{
lean_object* v___x_2348_; 
v___x_2348_ = lean_expr_instantiate1(v___x_2289_, v___x_2294_);
lean_dec_ref(v___x_2289_);
v___y_2308_ = v___y_2346_;
v___y_2309_ = v___y_2344_;
v___y_2310_ = v___y_2342_;
v___y_2311_ = v___y_2338_;
v___y_2312_ = v___y_2337_;
v___y_2313_ = v___y_2343_;
v___y_2314_ = v_localInsts_2336_;
v___y_2315_ = v___y_2339_;
v___y_2316_ = v___y_2345_;
v___y_2317_ = v___y_2341_;
v___y_2318_ = v___y_2340_;
v___y_2319_ = v___x_2348_;
goto v___jp_2307_;
}
else
{
v___y_2308_ = v___y_2346_;
v___y_2309_ = v___y_2344_;
v___y_2310_ = v___y_2342_;
v___y_2311_ = v___y_2338_;
v___y_2312_ = v___y_2337_;
v___y_2313_ = v___y_2343_;
v___y_2314_ = v_localInsts_2336_;
v___y_2315_ = v___y_2339_;
v___y_2316_ = v___y_2345_;
v___y_2317_ = v___y_2341_;
v___y_2318_ = v___y_2340_;
v___y_2319_ = v___x_2289_;
goto v___jp_2307_;
}
}
}
}
else
{
uint8_t v_tag_2400_; 
lean_dec(v___x_2301_);
lean_dec(v_proof_x3f_2300_);
lean_dec_ref(v_expr_2299_);
lean_dec_ref(v___x_2294_);
lean_dec(v___y_2290_);
lean_dec_ref(v___x_2289_);
lean_dec(v___y_2287_);
lean_del_object(v___x_2285_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
v_tag_2400_ = 1;
struct lean_results_1 _res = {v___y_2302_, v_tag_2400_};
return _res;
}
}
else
{
uint8_t v_tag_2401_; 
lean_dec_ref(v___x_2294_);
lean_dec(v___y_2290_);
lean_dec_ref(v___x_2289_);
lean_dec(v___y_2287_);
lean_del_object(v___x_2285_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
v_tag_2401_ = 1;
struct lean_results_1 _res = {v___y_2295_, v_tag_2401_};
return _res;
}
}
else
{
uint8_t v_tag_2402_; 
lean_dec(v___y_2290_);
lean_dec_ref(v___x_2289_);
lean_dec(v___y_2287_);
lean_del_object(v___x_2285_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
v_tag_2402_ = 1;
struct lean_results_1 _res = {v___y_2292_, v_tag_2402_};
return _res;
}
}
else
{
uint8_t v_tag_2403_; 
lean_dec_ref(v___x_2289_);
lean_dec(v___y_2287_);
lean_del_object(v___x_2285_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
v_tag_2403_ = 1;
struct lean_results_1 _res = {v___y_2290_, v_tag_2403_};
return _res;
}
}
else
{
uint8_t v_tag_2404_; 
lean_del_object(v___x_2285_);
lean_dec(v_mvarId_2283_);
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
v_tag_2404_ = 1;
struct lean_results_1 _res = {v___y_2287_, v_tag_2404_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2407_; 
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
lean_dec(v_generation_2202_);
v_tag_2407_ = 1;
struct lean_results_1 _res = {v___y_2264_, v_tag_2407_};
return _res;
}
}
}
else
{
uint8_t v_tag_2408_; 
lean_dec_ref(v___x_2252_);
lean_dec(v___y_2229_);
lean_del_object(v___x_2227_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
lean_dec(v_generation_2202_);
v_tag_2408_ = 1;
struct lean_results_1 _res = {v___y_2253_, v_tag_2408_};
return _res;
}
}
}
else
{
uint8_t v_tag_2409_; 
lean_del_object(v___x_2227_);
lean_dec(v___x_2213_);
lean_dec_ref(v___y_2208_);
lean_dec(v_generation_2202_);
lean_dec_ref(v_goal_2201_);
v_tag_2409_ = 1;
struct lean_results_1 _res = {v___y_2229_, v_tag_2409_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___boxed(lean_object* v_goal_2412_, lean_object* v_generation_2413_, lean_object* v___y_2414_, lean_object* v___y_2415_, lean_object* v___y_2416_, lean_object* v___y_2417_, lean_object* v___y_2418_, lean_object* v___y_2419_, lean_object* v___y_2420_, lean_object* v___y_2421_, lean_object* v___y_2422_, lean_object* v___y_2423_){
_start:
{
lean_object* v_res_2424_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5(v_goal_2412_, v_generation_2413_, v___y_2414_, v___y_2415_, v___y_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_, v___y_2422_);
v_res_2424_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2424_, 0, _res.v0);
}
lean_dec(v___y_2422_);
lean_dec_ref(v___y_2421_);
lean_dec(v___y_2420_);
lean_dec(v___y_2418_);
lean_dec_ref(v___y_2417_);
lean_dec(v___y_2416_);
lean_dec_ref(v___y_2415_);
lean_dec(v___y_2414_);
return v_res_2424_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext(lean_object* v_goal_2425_, lean_object* v_generation_2426_, lean_object* v_a_2427_, lean_object* v_a_2428_, lean_object* v_a_2429_, lean_object* v_a_2430_, lean_object* v_a_2431_, lean_object* v_a_2432_, lean_object* v_a_2433_, lean_object* v_a_2434_, lean_object* v_a_2435_){
_start:
{
lean_object* v_mvarId_2437_; lean_object* v___f_2438_; lean_object* v___y_2439_; uint8_t v___y_2440_; 
v_mvarId_2437_ = lean_ctor_get(v_goal_2425_, 1);
lean_inc(v_mvarId_2437_);
v___f_2438_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___lam__5___boxed), 12, 2);
lean_closure_set(v___f_2438_, 0, v_goal_2425_);
lean_closure_set(v___f_2438_, 1, v_generation_2426_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_2437_, v___f_2438_, v_a_2427_, v_a_2428_, v_a_2429_, v_a_2430_, v_a_2431_, v_a_2432_, v_a_2433_, v_a_2434_, v_a_2435_);
v___y_2439_ = _res.v0;
v___y_2440_ = _res.v1;
}
if (v___y_2440_ == 0)
{
lean_object* v_fst_2441_; uint8_t v_tag_2442_; 
v_fst_2441_ = lean_ctor_get(v___y_2439_, 0);
lean_inc(v_fst_2441_);
lean_dec(v___y_2439_);
v_tag_2442_ = 0;
struct lean_results_1 _res = {v_fst_2441_, v_tag_2442_};
return _res;
}
else
{
uint8_t v_tag_2443_; 
v_tag_2443_ = 1;
struct lean_results_1 _res = {v___y_2439_, v_tag_2443_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext___boxed(lean_object* v_goal_2444_, lean_object* v_generation_2445_, lean_object* v_a_2446_, lean_object* v_a_2447_, lean_object* v_a_2448_, lean_object* v_a_2449_, lean_object* v_a_2450_, lean_object* v_a_2451_, lean_object* v_a_2452_, lean_object* v_a_2453_, lean_object* v_a_2454_, lean_object* v_a_2455_){
_start:
{
lean_object* v_res_2456_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext(v_goal_2444_, v_generation_2445_, v_a_2446_, v_a_2447_, v_a_2448_, v_a_2449_, v_a_2450_, v_a_2451_, v_a_2452_, v_a_2453_, v_a_2454_);
v_res_2456_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2456_, 0, _res.v0);
}
lean_dec(v_a_2454_);
lean_dec_ref(v_a_2453_);
lean_dec(v_a_2452_);
lean_dec_ref(v_a_2451_);
lean_dec(v_a_2450_);
lean_dec_ref(v_a_2449_);
lean_dec(v_a_2448_);
lean_dec_ref(v_a_2447_);
lean_dec(v_a_2446_);
return v_res_2456_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1(lean_object* v_mvarId_2457_, lean_object* v_val_2458_, lean_object* v___y_2459_, lean_object* v___y_2460_, lean_object* v___y_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_){
_start:
{
return l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___redArg(v_mvarId_2457_, v_val_2458_, v___y_2466_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1___boxed(lean_object* v_mvarId_2472_, lean_object* v_val_2473_, lean_object* v___y_2474_, lean_object* v___y_2475_, lean_object* v___y_2476_, lean_object* v___y_2477_, lean_object* v___y_2478_, lean_object* v___y_2479_, lean_object* v___y_2480_, lean_object* v___y_2481_, lean_object* v___y_2482_, lean_object* v___y_2483_, lean_object* v___y_2484_){
_start:
{
lean_object* v_res_2485_; 
{
struct lean_results_1 _res = l_Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1(v_mvarId_2472_, v_val_2473_, v___y_2474_, v___y_2475_, v___y_2476_, v___y_2477_, v___y_2478_, v___y_2479_, v___y_2480_, v___y_2481_, v___y_2482_, v___y_2483_);
v_res_2485_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2485_, 0, _res.v0);
}
lean_dec(v___y_2483_);
lean_dec_ref(v___y_2482_);
lean_dec(v___y_2481_);
lean_dec_ref(v___y_2480_);
lean_dec(v___y_2479_);
lean_dec_ref(v___y_2478_);
lean_dec(v___y_2477_);
lean_dec_ref(v___y_2476_);
lean_dec(v___y_2475_);
lean_dec(v___y_2474_);
return v_res_2485_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3(lean_object* v___y_2486_, lean_object* v___y_2487_, lean_object* v___y_2488_, lean_object* v___y_2489_, lean_object* v___y_2490_, lean_object* v___y_2491_, lean_object* v___y_2492_, lean_object* v___y_2493_, lean_object* v___y_2494_, lean_object* v___y_2495_){
_start:
{
return l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___redArg(v___y_2495_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3___boxed(lean_object* v___y_2499_, lean_object* v___y_2500_, lean_object* v___y_2501_, lean_object* v___y_2502_, lean_object* v___y_2503_, lean_object* v___y_2504_, lean_object* v___y_2505_, lean_object* v___y_2506_, lean_object* v___y_2507_, lean_object* v___y_2508_, lean_object* v___y_2509_){
_start:
{
lean_object* v_res_2510_; 
{
struct lean_results_1 _res = l_Lean_mkFreshId___at___00Lean_mkFreshFVarId___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__2_spec__3(v___y_2499_, v___y_2500_, v___y_2501_, v___y_2502_, v___y_2503_, v___y_2504_, v___y_2505_, v___y_2506_, v___y_2507_, v___y_2508_);
v_res_2510_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2510_, 0, _res.v0);
}
lean_dec(v___y_2508_);
lean_dec_ref(v___y_2507_);
lean_dec(v___y_2506_);
lean_dec_ref(v___y_2505_);
lean_dec(v___y_2504_);
lean_dec_ref(v___y_2503_);
lean_dec(v___y_2502_);
lean_dec_ref(v___y_2501_);
lean_dec(v___y_2500_);
lean_dec(v___y_2499_);
return v_res_2510_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1(lean_object* v_00_u03b2_2511_, lean_object* v_x_2512_, lean_object* v_x_2513_, lean_object* v_x_2514_){
_start:
{
lean_object* v___x_2515_; 
v___x_2515_ = l_Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1___redArg(v_x_2512_, v_x_2513_, v_x_2514_);
return v___x_2515_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3(lean_object* v_00_u03b2_2516_, lean_object* v_x_2517_, size_t v_x_2518_, size_t v_x_2519_, lean_object* v_x_2520_, lean_object* v_x_2521_){
_start:
{
lean_object* v___x_2522_; 
v___x_2522_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___redArg(v_x_2517_, v_x_2518_, v_x_2519_, v_x_2520_, v_x_2521_);
return v___x_2522_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3___boxed(lean_object* v_00_u03b2_2523_, lean_object* v_x_2524_, lean_object* v_x_2525_, lean_object* v_x_2526_, lean_object* v_x_2527_, lean_object* v_x_2528_){
_start:
{
size_t v_x_171241__boxed_2529_; size_t v_x_171242__boxed_2530_; lean_object* v_res_2531_; 
v_x_171241__boxed_2529_ = lean_unbox_usize(v_x_2525_);
lean_dec(v_x_2525_);
v_x_171242__boxed_2530_ = lean_unbox_usize(v_x_2526_);
lean_dec(v_x_2526_);
v_res_2531_ = l_Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3(v_00_u03b2_2523_, v_x_2524_, v_x_171241__boxed_2529_, v_x_171242__boxed_2530_, v_x_2527_, v_x_2528_);
return v_res_2531_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6(lean_object* v_00_u03b2_2532_, lean_object* v_n_2533_, lean_object* v_k_2534_, lean_object* v_v_2535_){
_start:
{
lean_object* v___x_2536_; 
v___x_2536_ = l_Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6___redArg(v_n_2533_, v_k_2534_, v_v_2535_);
return v___x_2536_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7(lean_object* v_00_u03b2_2537_, size_t v_depth_2538_, lean_object* v_keys_2539_, lean_object* v_vals_2540_, lean_object* v_heq_2541_, lean_object* v_i_2542_, lean_object* v_entries_2543_){
_start:
{
lean_object* v___x_2544_; 
v___x_2544_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___redArg(v_depth_2538_, v_keys_2539_, v_vals_2540_, v_i_2542_, v_entries_2543_);
return v___x_2544_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7___boxed(lean_object* v_00_u03b2_2545_, lean_object* v_depth_2546_, lean_object* v_keys_2547_, lean_object* v_vals_2548_, lean_object* v_heq_2549_, lean_object* v_i_2550_, lean_object* v_entries_2551_){
_start:
{
size_t v_depth_boxed_2552_; lean_object* v_res_2553_; 
v_depth_boxed_2552_ = lean_unbox_usize(v_depth_2546_);
lean_dec(v_depth_2546_);
v_res_2553_ = l___private_Lean_Data_PersistentHashMap_0__Lean_PersistentHashMap_insertAux_traverse___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__7(v_00_u03b2_2545_, v_depth_boxed_2552_, v_keys_2547_, v_vals_2548_, v_heq_2549_, v_i_2550_, v_entries_2551_);
lean_dec_ref(v_vals_2548_);
lean_dec_ref(v_keys_2547_);
return v_res_2553_;
}
}
LEAN_EXPORT lean_object* l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6_spec__7(lean_object* v_00_u03b2_2554_, lean_object* v_x_2555_, lean_object* v_x_2556_, lean_object* v_x_2557_, lean_object* v_x_2558_){
_start:
{
lean_object* v___x_2559_; 
v___x_2559_ = l_Lean_PersistentHashMap_insertAtCollisionNodeAux___at___00Lean_PersistentHashMap_insertAtCollisionNode___at___00Lean_PersistentHashMap_insertAux___at___00Lean_PersistentHashMap_insert___at___00Lean_MVarId_assign___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__1_spec__1_spec__3_spec__6_spec__7___redArg(v_x_2555_, v_x_2556_, v_x_2557_, v_x_2558_);
return v___x_2559_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___redArg(lean_object* v_type_2560_, lean_object* v_a_2561_){
_start:
{
lean_object* v___x_2563_; 
v___x_2563_ = l_Lean_Expr_getAppFn(v_type_2560_);
if (lean_ptr_tag(v___x_2563_) == 4)
{
lean_object* v_declName_2564_; lean_object* v___y_2565_; uint8_t v___y_2566_; 
v_declName_2564_ = lean_ctor_get(v___x_2563_, 0);
lean_inc(v_declName_2564_);
lean_dec_ref_known(v___x_2563_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEagerSplit___redArg(v_declName_2564_, v_a_2561_);
v___y_2565_ = _res.v0;
v___y_2566_ = _res.v1;
}
lean_dec(v_declName_2564_);
struct lean_results_1 _res = {v___y_2565_, v___y_2566_};
return _res;
}
else
{
uint8_t v___x_2567_; uint8_t v_tag_2568_; lean_object* v___x_2569_; 
lean_dec_ref(v___x_2563_);
v___x_2567_ = 0;
v_tag_2568_ = 0;
v___x_2569_ = lean_box(v___x_2567_);
struct lean_results_1 _res = {v___x_2569_, v_tag_2568_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___redArg___boxed(lean_object* v_type_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_){
_start:
{
lean_object* v_res_2573_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___redArg(v_type_2570_, v_a_2571_);
v_res_2573_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2573_, 0, _res.v0);
}
lean_dec_ref(v_a_2571_);
lean_dec_ref(v_type_2570_);
return v_res_2573_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate(lean_object* v_type_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_, lean_object* v_a_2580_, lean_object* v_a_2581_, lean_object* v_a_2582_, lean_object* v_a_2583_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___redArg(v_type_2574_, v_a_2576_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___boxed(lean_object* v_type_2587_, lean_object* v_a_2588_, lean_object* v_a_2589_, lean_object* v_a_2590_, lean_object* v_a_2591_, lean_object* v_a_2592_, lean_object* v_a_2593_, lean_object* v_a_2594_, lean_object* v_a_2595_, lean_object* v_a_2596_, lean_object* v_a_2597_){
_start:
{
lean_object* v_res_2598_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate(v_type_2587_, v_a_2588_, v_a_2589_, v_a_2590_, v_a_2591_, v_a_2592_, v_a_2593_, v_a_2594_, v_a_2595_, v_a_2596_);
v_res_2598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2598_, 0, _res.v0);
}
lean_dec(v_a_2596_);
lean_dec_ref(v_a_2595_);
lean_dec(v_a_2594_);
lean_dec_ref(v_a_2593_);
lean_dec(v_a_2592_);
lean_dec_ref(v_a_2591_);
lean_dec(v_a_2590_);
lean_dec_ref(v_a_2589_);
lean_dec(v_a_2588_);
lean_dec_ref(v_type_2587_);
return v_res_2598_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0(void){
_start:
{
lean_object* v___x_2599_; 
v___x_2599_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_2599_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_2600_; lean_object* v___x_2601_; 
v___x_2600_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__0);
v___x_2601_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2601_, 0, v___x_2600_);
return v___x_2601_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2(void){
_start:
{
lean_object* v___x_2602_; lean_object* v___x_2603_; lean_object* v___x_2604_; 
v___x_2602_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1);
v___x_2603_ = lean_unsigned_to_nat(0u);
v___x_2604_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_2604_, 0, v___x_2603_);
lean_ctor_set(v___x_2604_, 1, v___x_2603_);
lean_ctor_set(v___x_2604_, 2, v___x_2603_);
lean_ctor_set(v___x_2604_, 3, v___x_2603_);
lean_ctor_set(v___x_2604_, 4, v___x_2602_);
lean_ctor_set(v___x_2604_, 5, v___x_2602_);
lean_ctor_set(v___x_2604_, 6, v___x_2602_);
lean_ctor_set(v___x_2604_, 7, v___x_2602_);
lean_ctor_set(v___x_2604_, 8, v___x_2602_);
lean_ctor_set(v___x_2604_, 9, v___x_2602_);
lean_ctor_set(v___x_2604_, 10, v___x_2602_);
return v___x_2604_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_2605_; lean_object* v___x_2606_; lean_object* v___x_2607_; 
v___x_2605_ = lean_unsigned_to_nat(32u);
v___x_2606_ = lean_mk_empty_array_with_capacity(v___x_2605_);
v___x_2607_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_2607_, 0, v___x_2606_);
return v___x_2607_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4(void){
_start:
{
size_t v___x_2608_; lean_object* v___x_2609_; lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___x_2612_; lean_object* v___x_2613_; 
v___x_2608_ = ((size_t)5ULL);
v___x_2609_ = lean_unsigned_to_nat(0u);
v___x_2610_ = lean_unsigned_to_nat(32u);
v___x_2611_ = lean_mk_empty_array_with_capacity(v___x_2610_);
v___x_2612_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__3);
v___x_2613_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_2613_, 0, v___x_2612_);
lean_ctor_set(v___x_2613_, 1, v___x_2611_);
lean_ctor_set(v___x_2613_, 2, v___x_2609_);
lean_ctor_set(v___x_2613_, 3, v___x_2609_);
lean_ctor_set_usize(v___x_2613_, 4, v___x_2608_);
return v___x_2613_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5(void){
_start:
{
lean_object* v___x_2614_; lean_object* v___x_2615_; lean_object* v___x_2616_; lean_object* v___x_2617_; 
v___x_2614_ = lean_box(1);
v___x_2615_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__4);
v___x_2616_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__1);
v___x_2617_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_2617_, 0, v___x_2616_);
lean_ctor_set(v___x_2617_, 1, v___x_2615_);
lean_ctor_set(v___x_2617_, 2, v___x_2614_);
return v___x_2617_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7(void){
_start:
{
lean_object* v___x_2619_; lean_object* v___x_2620_; 
v___x_2619_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__6));
v___x_2620_ = l_Lean_stringToMessageData(v___x_2619_);
return v___x_2620_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9(void){
_start:
{
lean_object* v___x_2622_; lean_object* v___x_2623_; 
v___x_2622_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__8));
v___x_2623_ = l_Lean_stringToMessageData(v___x_2622_);
return v___x_2623_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11(void){
_start:
{
lean_object* v___x_2625_; lean_object* v___x_2626_; 
v___x_2625_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__10));
v___x_2626_ = l_Lean_stringToMessageData(v___x_2625_);
return v___x_2626_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13(void){
_start:
{
lean_object* v___x_2628_; lean_object* v___x_2629_; 
v___x_2628_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__12));
v___x_2629_ = l_Lean_stringToMessageData(v___x_2628_);
return v___x_2629_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15(void){
_start:
{
lean_object* v___x_2631_; lean_object* v___x_2632_; 
v___x_2631_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__14));
v___x_2632_ = l_Lean_stringToMessageData(v___x_2631_);
return v___x_2632_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17(void){
_start:
{
lean_object* v___x_2634_; lean_object* v___x_2635_; 
v___x_2634_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__16));
v___x_2635_ = l_Lean_stringToMessageData(v___x_2634_);
return v___x_2635_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19(void){
_start:
{
lean_object* v___x_2637_; lean_object* v___x_2638_; 
v___x_2637_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__18));
v___x_2638_ = l_Lean_stringToMessageData(v___x_2637_);
return v___x_2638_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21(void){
_start:
{
lean_object* v___x_2640_; lean_object* v___x_2641_; 
v___x_2640_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__20));
v___x_2641_ = l_Lean_stringToMessageData(v___x_2640_);
return v___x_2641_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23(void){
_start:
{
lean_object* v___x_2643_; lean_object* v___x_2644_; 
v___x_2643_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__22));
v___x_2644_ = l_Lean_stringToMessageData(v___x_2643_);
return v___x_2644_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25(void){
_start:
{
lean_object* v___x_2646_; lean_object* v___x_2647_; 
v___x_2646_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__24));
v___x_2647_ = l_Lean_stringToMessageData(v___x_2646_);
return v___x_2647_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27(void){
_start:
{
lean_object* v___x_2649_; lean_object* v___x_2650_; 
v___x_2649_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__26));
v___x_2650_ = l_Lean_stringToMessageData(v___x_2649_);
return v___x_2650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(lean_object* v_msg_2651_, lean_object* v_declHint_2652_, lean_object* v___y_2653_){
_start:
{
lean_object* v___x_2655_; lean_object* v___x_2656_; lean_object* v_env_2657_; uint8_t v___x_2658_; 
v___x_2655_ = lean_box(0);
v___x_2656_ = lean_st_ref_get(v___y_2653_);
v_env_2657_ = lean_ctor_get(v___x_2656_, 0);
lean_inc_ref(v_env_2657_);
lean_dec(v___x_2656_);
v___x_2658_ = l_Lean_Name_isAnonymous(v_declHint_2652_);
if (v___x_2658_ == 0)
{
uint8_t v_isExporting_2659_; 
v_isExporting_2659_ = lean_ctor_get_uint8(v_env_2657_, sizeof(void*)*13);
if (v_isExporting_2659_ == 0)
{
uint8_t v_tag_2660_; 
lean_dec_ref(v_env_2657_);
lean_dec(v_declHint_2652_);
v_tag_2660_ = 0;
struct lean_results_1 _res = {v_msg_2651_, v_tag_2660_};
return _res;
}
else
{
lean_object* v___x_2661_; uint8_t v___x_2662_; 
lean_inc_ref(v_env_2657_);
v___x_2661_ = l_Lean_Environment_setExporting(v_env_2657_, v___x_2658_);
v___x_2662_ = l_Lean_Environment_contains(v___x_2661_, v_declHint_2652_, v_isExporting_2659_);
if (v___x_2662_ == 0)
{
uint8_t v_tag_2663_; 
lean_dec_ref(v___x_2661_);
lean_dec_ref(v_env_2657_);
lean_dec(v_declHint_2652_);
v_tag_2663_ = 0;
struct lean_results_1 _res = {v_msg_2651_, v_tag_2663_};
return _res;
}
else
{
lean_object* v___x_2664_; lean_object* v___x_2665_; lean_object* v___x_2666_; lean_object* v___x_2667_; lean_object* v___x_2668_; lean_object* v_c_2669_; lean_object* v___x_2670_; 
v___x_2664_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2);
v___x_2665_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5);
v___x_2666_ = l_Lean_Options_empty;
lean_inc_ref(v___x_2661_);
v___x_2667_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2667_, 0, v___x_2661_);
lean_ctor_set(v___x_2667_, 1, v___x_2664_);
lean_ctor_set(v___x_2667_, 2, v___x_2665_);
lean_ctor_set(v___x_2667_, 3, v___x_2666_);
lean_inc(v_declHint_2652_);
v___x_2668_ = l_Lean_MessageData_ofConstName(v_declHint_2652_, v___x_2658_);
v_c_2669_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_2669_, 0, v___x_2667_);
lean_ctor_set(v_c_2669_, 1, v___x_2668_);
v___x_2670_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_2661_, v_declHint_2652_);
lean_dec_ref(v___x_2661_);
if (!lean_is_scalar(v___x_2670_))
{
lean_object* v_val_2678_; lean_object* v___x_2679_; lean_object* v_modules_2680_; lean_object* v_moduleNames_2681_; lean_object* v_mod_2682_; uint8_t v___x_2695_; 
v_val_2678_ = lean_ctor_get(v___x_2670_, 0);
lean_inc(v_val_2678_);
lean_dec_ref_known(v___x_2670_, 1);
v___x_2679_ = l_Lean_Environment_header(v_env_2657_);
lean_dec_ref(v_env_2657_);
v_modules_2680_ = lean_ctor_get(v___x_2679_, 3);
lean_inc_ref(v_modules_2680_);
v_moduleNames_2681_ = lean_ctor_get(v___x_2679_, 4);
lean_inc_ref(v_moduleNames_2681_);
lean_dec_ref(v___x_2679_);
v_mod_2682_ = lean_array_get(v___x_2655_, v_moduleNames_2681_, v_val_2678_);
lean_dec_ref(v_moduleNames_2681_);
v___x_2695_ = l_Lean_isPrivateName(v_declHint_2652_);
lean_dec(v_declHint_2652_);
if (v___x_2695_ == 0)
{
lean_object* v___x_2696_; uint8_t v___x_2697_; 
v___x_2696_ = lean_array_get_size(v_modules_2680_);
v___x_2697_ = lean_nat_dec_lt(v_val_2678_, v___x_2696_);
if (v___x_2697_ == 0)
{
lean_dec_ref(v_modules_2680_);
lean_dec(v_val_2678_);
goto v___jp_2683_;
}
else
{
lean_object* v___x_2698_; lean_object* v_toImport_2699_; uint8_t v_isExported_2700_; 
v___x_2698_ = lean_array_fget(v_modules_2680_, v_val_2678_);
lean_dec(v_val_2678_);
lean_dec_ref(v_modules_2680_);
v_toImport_2699_ = lean_ctor_get(v___x_2698_, 0);
lean_inc_ref(v_toImport_2699_);
lean_dec(v___x_2698_);
v_isExported_2700_ = lean_ctor_get_uint8(v_toImport_2699_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_2699_);
if (v_isExported_2700_ == 0)
{
goto v___jp_2683_;
}
else
{
lean_object* v___x_2701_; lean_object* v___x_2702_; lean_object* v___x_2703_; lean_object* v___x_2704_; lean_object* v___x_2705_; lean_object* v___x_2706_; lean_object* v___x_2707_; lean_object* v___x_2708_; lean_object* v___x_2709_; lean_object* v___x_2710_; lean_object* v___x_2711_; lean_object* v___x_2712_; lean_object* v___x_2713_; uint8_t v_tag_2714_; 
v___x_2701_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__17);
v___x_2702_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2702_, 0, v___x_2701_);
lean_ctor_set(v___x_2702_, 1, v_c_2669_);
v___x_2703_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__19);
v___x_2704_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2704_, 0, v___x_2702_);
lean_ctor_set(v___x_2704_, 1, v___x_2703_);
v___x_2705_ = l_Lean_MessageData_ofName(v_mod_2682_);
lean_inc_ref(v___x_2705_);
v___x_2706_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2706_, 0, v___x_2704_);
lean_ctor_set(v___x_2706_, 1, v___x_2705_);
v___x_2707_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__21);
v___x_2708_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2708_, 0, v___x_2706_);
lean_ctor_set(v___x_2708_, 1, v___x_2707_);
v___x_2709_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2709_, 0, v___x_2708_);
lean_ctor_set(v___x_2709_, 1, v___x_2705_);
v___x_2710_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__23);
v___x_2711_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2711_, 0, v___x_2709_);
lean_ctor_set(v___x_2711_, 1, v___x_2710_);
v___x_2712_ = l_Lean_MessageData_note(v___x_2711_);
v___x_2713_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2713_, 0, v_msg_2651_);
lean_ctor_set(v___x_2713_, 1, v___x_2712_);
v_tag_2714_ = 0;
struct lean_results_1 _res = {v___x_2713_, v_tag_2714_};
return _res;
}
}
}
else
{
lean_object* v___x_2715_; lean_object* v___x_2716_; lean_object* v___x_2717_; lean_object* v___x_2718_; lean_object* v___x_2719_; lean_object* v___x_2720_; lean_object* v___x_2721_; lean_object* v___x_2722_; lean_object* v___x_2723_; lean_object* v___x_2724_; uint8_t v_tag_2725_; 
lean_dec_ref(v_modules_2680_);
lean_dec(v_val_2678_);
v___x_2715_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7);
v___x_2716_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2716_, 0, v___x_2715_);
lean_ctor_set(v___x_2716_, 1, v_c_2669_);
v___x_2717_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__25);
v___x_2718_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2718_, 0, v___x_2716_);
lean_ctor_set(v___x_2718_, 1, v___x_2717_);
v___x_2719_ = l_Lean_MessageData_ofName(v_mod_2682_);
v___x_2720_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2720_, 0, v___x_2718_);
lean_ctor_set(v___x_2720_, 1, v___x_2719_);
v___x_2721_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__27);
v___x_2722_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2722_, 0, v___x_2720_);
lean_ctor_set(v___x_2722_, 1, v___x_2721_);
v___x_2723_ = l_Lean_MessageData_note(v___x_2722_);
v___x_2724_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2724_, 0, v_msg_2651_);
lean_ctor_set(v___x_2724_, 1, v___x_2723_);
v_tag_2725_ = 0;
struct lean_results_1 _res = {v___x_2724_, v_tag_2725_};
return _res;
}
v___jp_2683_:
{
lean_object* v___x_2684_; lean_object* v___x_2685_; lean_object* v___x_2686_; lean_object* v___x_2687_; lean_object* v___x_2688_; lean_object* v___x_2689_; lean_object* v___x_2690_; lean_object* v___x_2691_; lean_object* v___x_2692_; lean_object* v___x_2693_; uint8_t v_tag_2694_; 
v___x_2684_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__11);
v___x_2685_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2685_, 0, v___x_2684_);
lean_ctor_set(v___x_2685_, 1, v_c_2669_);
v___x_2686_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__13);
v___x_2687_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2687_, 0, v___x_2685_);
lean_ctor_set(v___x_2687_, 1, v___x_2686_);
v___x_2688_ = l_Lean_MessageData_ofName(v_mod_2682_);
v___x_2689_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2689_, 0, v___x_2687_);
lean_ctor_set(v___x_2689_, 1, v___x_2688_);
v___x_2690_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__15);
v___x_2691_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2691_, 0, v___x_2689_);
lean_ctor_set(v___x_2691_, 1, v___x_2690_);
v___x_2692_ = l_Lean_MessageData_note(v___x_2691_);
v___x_2693_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2693_, 0, v_msg_2651_);
lean_ctor_set(v___x_2693_, 1, v___x_2692_);
v_tag_2694_ = 0;
struct lean_results_1 _res = {v___x_2693_, v_tag_2694_};
return _res;
}
}
else
{
lean_object* v___x_2671_; lean_object* v___x_2672_; lean_object* v___x_2673_; lean_object* v___x_2674_; lean_object* v___x_2675_; lean_object* v___x_2676_; uint8_t v_tag_2677_; 
lean_dec_ref(v_env_2657_);
lean_dec(v_declHint_2652_);
v___x_2671_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__7);
v___x_2672_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2672_, 0, v___x_2671_);
lean_ctor_set(v___x_2672_, 1, v_c_2669_);
v___x_2673_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__9);
v___x_2674_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2674_, 0, v___x_2672_);
lean_ctor_set(v___x_2674_, 1, v___x_2673_);
v___x_2675_ = l_Lean_MessageData_note(v___x_2674_);
v___x_2676_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2676_, 0, v_msg_2651_);
lean_ctor_set(v___x_2676_, 1, v___x_2675_);
v_tag_2677_ = 0;
struct lean_results_1 _res = {v___x_2676_, v_tag_2677_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_2726_; 
lean_dec_ref(v_env_2657_);
lean_dec(v_declHint_2652_);
v_tag_2726_ = 0;
struct lean_results_1 _res = {v_msg_2651_, v_tag_2726_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___boxed(lean_object* v_msg_2727_, lean_object* v_declHint_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_){
_start:
{
lean_object* v_res_2731_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_2727_, v_declHint_2728_, v___y_2729_);
v_res_2731_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2731_, 0, _res.v0);
}
lean_dec(v___y_2729_);
return v_res_2731_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3(lean_object* v_msg_2732_, lean_object* v_declHint_2733_, lean_object* v___y_2734_, lean_object* v___y_2735_){
_start:
{
lean_object* v___y_2737_; uint8_t v___y_2738_; lean_object* v___x_2739_; lean_object* v___x_2740_; uint8_t v_tag_2741_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_2732_, v_declHint_2733_, v___y_2735_);
v___y_2737_ = _res.v0;
v___y_2738_ = _res.v1;
}
v___x_2739_ = l_Lean_unknownIdentifierMessageTag;
v___x_2740_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_2740_, 0, v___x_2739_);
lean_ctor_set(v___x_2740_, 1, v___y_2737_);
v_tag_2741_ = 0;
struct lean_results_1 _res = {v___x_2740_, v_tag_2741_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3___boxed(lean_object* v_msg_2742_, lean_object* v_declHint_2743_, lean_object* v___y_2744_, lean_object* v___y_2745_, lean_object* v___y_2746_){
_start:
{
lean_object* v_res_2747_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3(v_msg_2742_, v_declHint_2743_, v___y_2744_, v___y_2745_);
v_res_2747_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2747_, 0, _res.v0);
}
lean_dec(v___y_2745_);
lean_dec_ref(v___y_2744_);
return v_res_2747_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__7(lean_object* v_msgData_2748_, lean_object* v___y_2749_, lean_object* v___y_2750_){
_start:
{
lean_object* v___x_2752_; lean_object* v_toCold_2753_; lean_object* v_env_2754_; lean_object* v_options_2755_; uint8_t v___x_2756_; lean_object* v_env_2757_; lean_object* v___x_2758_; lean_object* v___x_2759_; lean_object* v___x_2760_; lean_object* v___x_2761_; lean_object* v___x_2762_; lean_object* v___x_2763_; uint8_t v_tag_2764_; 
v___x_2752_ = lean_st_ref_get(v___y_2750_);
v_toCold_2753_ = lean_ctor_get(v___y_2749_, 0);
v_env_2754_ = lean_ctor_get(v___x_2752_, 0);
lean_inc_ref(v_env_2754_);
lean_dec(v___x_2752_);
v_options_2755_ = lean_ctor_get(v_toCold_2753_, 2);
v___x_2756_ = 0;
v_env_2757_ = l_Lean_Environment_setRecordingDeps(v_env_2754_, v___x_2756_);
v___x_2758_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__2);
v___x_2759_ = lean_unsigned_to_nat(32u);
v___x_2760_ = lean_mk_empty_array_with_capacity(v___x_2759_);
lean_dec_ref(v___x_2760_);
v___x_2761_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg___closed__5);
lean_inc_ref(v_options_2755_);
v___x_2762_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_2762_, 0, v_env_2757_);
lean_ctor_set(v___x_2762_, 1, v___x_2758_);
lean_ctor_set(v___x_2762_, 2, v___x_2761_);
lean_ctor_set(v___x_2762_, 3, v_options_2755_);
v___x_2763_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_2763_, 0, v___x_2762_);
lean_ctor_set(v___x_2763_, 1, v_msgData_2748_);
v_tag_2764_ = 0;
struct lean_results_1 _res = {v___x_2763_, v_tag_2764_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__7___boxed(lean_object* v_msgData_2765_, lean_object* v___y_2766_, lean_object* v___y_2767_, lean_object* v___y_2768_){
_start:
{
lean_object* v_res_2769_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__7(v_msgData_2765_, v___y_2766_, v___y_2767_);
v_res_2769_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2769_, 0, _res.v0);
}
lean_dec(v___y_2767_);
lean_dec_ref(v___y_2766_);
return v_res_2769_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(lean_object* v_msg_2770_, lean_object* v___y_2771_, lean_object* v___y_2772_){
_start:
{
lean_object* v_ref_2774_; lean_object* v___y_2775_; uint8_t v___y_2776_; lean_object* v___x_2777_; uint8_t v_tag_2778_; 
v_ref_2774_ = lean_ctor_get(v___y_2771_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextPartial___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6_spec__7(v_msg_2770_, v___y_2771_, v___y_2772_);
v___y_2775_ = _res.v0;
v___y_2776_ = _res.v1;
}
lean_inc(v_ref_2774_);
v___x_2777_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2777_, 0, v_ref_2774_);
lean_ctor_set(v___x_2777_, 1, v___y_2775_);
v_tag_2778_ = 1;
struct lean_results_1 _res = {v___x_2777_, v_tag_2778_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg___boxed(lean_object* v_msg_2779_, lean_object* v___y_2780_, lean_object* v___y_2781_, lean_object* v___y_2782_){
_start:
{
lean_object* v_res_2783_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_msg_2779_, v___y_2780_, v___y_2781_);
v_res_2783_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2783_, 0, _res.v0);
}
lean_dec(v___y_2781_);
lean_dec_ref(v___y_2780_);
return v_res_2783_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(lean_object* v_ref_2784_, lean_object* v_msg_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_){
_start:
{
lean_object* v_toCold_2789_; lean_object* v_currRecDepth_2790_; lean_object* v_ref_2791_; uint16_t v_optionFlags_2792_; uint8_t v_suppressElabErrors_2793_; uint8_t v_checkDeprecated_2794_; uint8_t v_isRecordingDeps_2795_; lean_object* v_ref_2796_; lean_object* v___x_2797_; lean_object* v___y_2798_; uint8_t v___y_2799_; 
v_toCold_2789_ = lean_ctor_get(v___y_2786_, 0);
v_currRecDepth_2790_ = lean_ctor_get(v___y_2786_, 1);
v_ref_2791_ = lean_ctor_get(v___y_2786_, 2);
v_optionFlags_2792_ = lean_ctor_get_uint16(v___y_2786_, sizeof(void*)*3);
v_suppressElabErrors_2793_ = lean_ctor_get_uint8(v___y_2786_, sizeof(void*)*3 + 2);
v_checkDeprecated_2794_ = lean_ctor_get_uint8(v___y_2786_, sizeof(void*)*3 + 3);
v_isRecordingDeps_2795_ = lean_ctor_get_uint8(v___y_2786_, sizeof(void*)*3 + 4);
v_ref_2796_ = l_Lean_replaceRef(v_ref_2784_, v_ref_2791_);
lean_inc(v_currRecDepth_2790_);
lean_inc_ref(v_toCold_2789_);
v___x_2797_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_2797_, 0, v_toCold_2789_);
lean_ctor_set(v___x_2797_, 1, v_currRecDepth_2790_);
lean_ctor_set(v___x_2797_, 2, v_ref_2796_);
lean_ctor_set_uint16(v___x_2797_, sizeof(void*)*3, v_optionFlags_2792_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*3 + 2, v_suppressElabErrors_2793_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*3 + 3, v_checkDeprecated_2794_);
lean_ctor_set_uint8(v___x_2797_, sizeof(void*)*3 + 4, v_isRecordingDeps_2795_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_msg_2785_, v___x_2797_, v___y_2787_);
v___y_2798_ = _res.v0;
v___y_2799_ = _res.v1;
}
lean_dec_ref_known(v___x_2797_, 3);
struct lean_results_1 _res = {v___y_2798_, v___y_2799_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___redArg___boxed(lean_object* v_ref_2800_, lean_object* v_msg_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_){
_start:
{
lean_object* v_res_2805_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_2800_, v_msg_2801_, v___y_2802_, v___y_2803_);
v_res_2805_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2805_, 0, _res.v0);
}
lean_dec(v___y_2803_);
lean_dec_ref(v___y_2802_);
lean_dec(v_ref_2800_);
return v_res_2805_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___redArg(lean_object* v_ref_2806_, lean_object* v_msg_2807_, lean_object* v_declHint_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_){
_start:
{
lean_object* v___y_2812_; uint8_t v___y_2813_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3(v_msg_2807_, v_declHint_2808_, v___y_2809_, v___y_2810_);
v___y_2812_ = _res.v0;
v___y_2813_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_2806_, v___y_2812_, v___y_2809_, v___y_2810_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___redArg___boxed(lean_object* v_ref_2816_, lean_object* v_msg_2817_, lean_object* v_declHint_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_){
_start:
{
lean_object* v_res_2822_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_2816_, v_msg_2817_, v_declHint_2818_, v___y_2819_, v___y_2820_);
v_res_2822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2822_, 0, _res.v0);
}
lean_dec(v___y_2820_);
lean_dec_ref(v___y_2819_);
lean_dec(v_ref_2816_);
return v_res_2822_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__1(void){
_start:
{
lean_object* v___x_2824_; lean_object* v___x_2825_; 
v___x_2824_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__0));
v___x_2825_ = l_Lean_stringToMessageData(v___x_2824_);
return v___x_2825_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__3(void){
_start:
{
lean_object* v___x_2827_; lean_object* v___x_2828_; 
v___x_2827_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__2));
v___x_2828_ = l_Lean_stringToMessageData(v___x_2827_);
return v___x_2828_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg(lean_object* v_ref_2829_, lean_object* v_constName_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_){
_start:
{
lean_object* v___x_2834_; uint8_t v___x_2835_; lean_object* v___x_2836_; lean_object* v___x_2837_; lean_object* v___x_2838_; lean_object* v___x_2839_; 
v___x_2834_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__1);
v___x_2835_ = 0;
lean_inc(v_constName_2830_);
v___x_2836_ = l_Lean_MessageData_ofConstName(v_constName_2830_, v___x_2835_);
v___x_2837_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2837_, 0, v___x_2834_);
lean_ctor_set(v___x_2837_, 1, v___x_2836_);
v___x_2838_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___closed__3);
v___x_2839_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2839_, 0, v___x_2837_);
lean_ctor_set(v___x_2839_, 1, v___x_2838_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_2829_, v___x_2839_, v_constName_2830_, v___y_2831_, v___y_2832_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg___boxed(lean_object* v_ref_2842_, lean_object* v_constName_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_){
_start:
{
lean_object* v_res_2847_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg(v_ref_2842_, v_constName_2843_, v___y_2844_, v___y_2845_);
v_res_2847_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2847_, 0, _res.v0);
}
lean_dec(v___y_2845_);
lean_dec_ref(v___y_2844_);
lean_dec(v_ref_2842_);
return v_res_2847_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___redArg(lean_object* v_constName_2848_, lean_object* v___y_2849_, lean_object* v___y_2850_){
_start:
{
lean_object* v_ref_2852_; 
v_ref_2852_ = lean_ctor_get(v___y_2849_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg(v_ref_2852_, v_constName_2848_, v___y_2849_, v___y_2850_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___redArg___boxed(lean_object* v_constName_2855_, lean_object* v___y_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_){
_start:
{
lean_object* v_res_2859_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___redArg(v_constName_2855_, v___y_2856_, v___y_2857_);
v_res_2859_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2859_, 0, _res.v0);
}
lean_dec(v___y_2857_);
lean_dec_ref(v___y_2856_);
return v_res_2859_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0(lean_object* v_constName_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_){
_start:
{
lean_object* v___x_2864_; lean_object* v_env_2865_; uint8_t v___x_2866_; lean_object* v___x_2867_; 
v___x_2864_ = lean_st_ref_get(v___y_2862_);
v_env_2865_ = lean_ctor_get(v___x_2864_, 0);
lean_inc_ref(v_env_2865_);
lean_dec(v___x_2864_);
v___x_2866_ = 0;
v___x_2867_ = l_Lean_Environment_find_x3f(v_env_2865_, v_constName_2860_, v___x_2866_);
lean_dec_ref(v_env_2865_);
if (!lean_is_scalar(v___x_2867_))
{
lean_object* v_val_2870_; uint8_t v_tag_2871_; 
lean_dec(v_constName_2860_);
v_val_2870_ = lean_ctor_get(v___x_2867_, 0);
lean_inc(v_val_2870_);
lean_dec_ref_known(v___x_2867_, 1);
v_tag_2871_ = 0;
struct lean_results_1 _res = {v_val_2870_, v_tag_2871_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___redArg(v_constName_2860_, v___y_2861_, v___y_2862_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0___boxed(lean_object* v_constName_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_){
_start:
{
lean_object* v_res_2876_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0(v_constName_2872_, v___y_2873_, v___y_2874_);
v_res_2876_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2876_, 0, _res.v0);
}
lean_dec(v___y_2874_);
lean_dec_ref(v___y_2873_);
return v_res_2876_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive(lean_object* v_type_2877_, lean_object* v_a_2878_, lean_object* v_a_2879_){
_start:
{
lean_object* v___x_2881_; 
v___x_2881_ = l_Lean_Expr_getAppFn(v_type_2877_);
if (lean_ptr_tag(v___x_2881_) == 4)
{
lean_object* v_declName_2882_; lean_object* v___y_2883_; uint8_t v___y_2884_; 
v_declName_2882_ = lean_ctor_get(v___x_2881_, 0);
lean_inc(v_declName_2882_);
lean_dec_ref_known(v___x_2881_, 2);
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0(v_declName_2882_, v_a_2878_, v_a_2879_);
v___y_2883_ = _res.v0;
v___y_2884_ = _res.v1;
}
if (v___y_2884_ == 0)
{
if (lean_obj_tag(v___y_2883_) == 5)
{
lean_object* v_val_2885_; lean_object* v___x_2886_; lean_object* v___x_2887_; uint8_t v___x_2888_; uint8_t v_tag_2889_; lean_object* v___x_2890_; 
v_val_2885_ = lean_ctor_get(v___y_2883_, 0);
lean_inc_ref(v_val_2885_);
lean_dec_ref_known(v___y_2883_, 1);
v___x_2886_ = l_Lean_InductiveVal_numCtors(v_val_2885_);
lean_dec_ref(v_val_2885_);
v___x_2887_ = lean_unsigned_to_nat(1u);
v___x_2888_ = lean_nat_dec_le(v___x_2886_, v___x_2887_);
lean_dec(v___x_2886_);
v_tag_2889_ = 0;
v___x_2890_ = lean_box(v___x_2888_);
struct lean_results_1 _res = {v___x_2890_, v_tag_2889_};
return _res;
}
else
{
uint8_t v___x_2891_; uint8_t v_tag_2892_; lean_object* v___x_2893_; 
lean_dec(v___y_2883_);
v___x_2891_ = 0;
v_tag_2892_ = 0;
v___x_2893_ = lean_box(v___x_2891_);
struct lean_results_1 _res = {v___x_2893_, v_tag_2892_};
return _res;
}
}
else
{
uint8_t v_tag_2894_; 
v_tag_2894_ = 1;
struct lean_results_1 _res = {v___y_2883_, v_tag_2894_};
return _res;
}
}
else
{
uint8_t v___x_2895_; uint8_t v_tag_2896_; lean_object* v___x_2897_; 
lean_dec_ref(v___x_2881_);
v___x_2895_ = 0;
v_tag_2896_ = 0;
v___x_2897_ = lean_box(v___x_2895_);
struct lean_results_1 _res = {v___x_2897_, v_tag_2896_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive___boxed(lean_object* v_type_2898_, lean_object* v_a_2899_, lean_object* v_a_2900_, lean_object* v_a_2901_){
_start:
{
lean_object* v_res_2902_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive(v_type_2898_, v_a_2899_, v_a_2900_);
v_res_2902_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2902_, 0, _res.v0);
}
lean_dec(v_a_2900_);
lean_dec_ref(v_a_2899_);
lean_dec_ref(v_type_2898_);
return v_res_2902_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0(lean_object* v_00_u03b1_2903_, lean_object* v_constName_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___redArg(v_constName_2904_, v___y_2905_, v___y_2906_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0___boxed(lean_object* v_00_u03b1_2910_, lean_object* v_constName_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_, lean_object* v___y_2914_){
_start:
{
lean_object* v_res_2915_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0(v_00_u03b1_2910_, v_constName_2911_, v___y_2912_, v___y_2913_);
v_res_2915_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2915_, 0, _res.v0);
}
lean_dec(v___y_2913_);
lean_dec_ref(v___y_2912_);
return v_res_2915_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1(lean_object* v_00_u03b1_2916_, lean_object* v_ref_2917_, lean_object* v_constName_2918_, lean_object* v___y_2919_, lean_object* v___y_2920_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___redArg(v_ref_2917_, v_constName_2918_, v___y_2919_, v___y_2920_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1___boxed(lean_object* v_00_u03b1_2924_, lean_object* v_ref_2925_, lean_object* v_constName_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_){
_start:
{
lean_object* v_res_2930_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1(v_00_u03b1_2924_, v_ref_2925_, v_constName_2926_, v___y_2927_, v___y_2928_);
v_res_2930_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2930_, 0, _res.v0);
}
lean_dec(v___y_2928_);
lean_dec_ref(v___y_2927_);
lean_dec(v_ref_2925_);
return v_res_2930_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2(lean_object* v_00_u03b1_2931_, lean_object* v_ref_2932_, lean_object* v_msg_2933_, lean_object* v_declHint_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___redArg(v_ref_2932_, v_msg_2933_, v_declHint_2934_, v___y_2935_, v___y_2936_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2___boxed(lean_object* v_00_u03b1_2940_, lean_object* v_ref_2941_, lean_object* v_msg_2942_, lean_object* v_declHint_2943_, lean_object* v___y_2944_, lean_object* v___y_2945_, lean_object* v___y_2946_){
_start:
{
lean_object* v_res_2947_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2(v_00_u03b1_2940_, v_ref_2941_, v_msg_2942_, v_declHint_2943_, v___y_2944_, v___y_2945_);
v_res_2947_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2947_, 0, _res.v0);
}
lean_dec(v___y_2945_);
lean_dec_ref(v___y_2944_);
lean_dec(v_ref_2941_);
return v_res_2947_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(lean_object* v_msg_2948_, lean_object* v_declHint_2949_, lean_object* v___y_2950_, lean_object* v___y_2951_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___redArg(v_msg_2948_, v_declHint_2949_, v___y_2951_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4___boxed(lean_object* v_msg_2955_, lean_object* v_declHint_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_){
_start:
{
lean_object* v_res_2960_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__3_spec__4(v_msg_2955_, v_declHint_2956_, v___y_2957_, v___y_2958_);
v_res_2960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2960_, 0, _res.v0);
}
lean_dec(v___y_2958_);
lean_dec_ref(v___y_2957_);
return v_res_2960_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4(lean_object* v_00_u03b1_2961_, lean_object* v_ref_2962_, lean_object* v_msg_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___redArg(v_ref_2962_, v_msg_2963_, v___y_2964_, v___y_2965_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4___boxed(lean_object* v_00_u03b1_2969_, lean_object* v_ref_2970_, lean_object* v_msg_2971_, lean_object* v___y_2972_, lean_object* v___y_2973_, lean_object* v___y_2974_){
_start:
{
lean_object* v_res_2975_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4(v_00_u03b1_2969_, v_ref_2970_, v_msg_2971_, v___y_2972_, v___y_2973_);
v_res_2975_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2975_, 0, _res.v0);
}
lean_dec(v___y_2973_);
lean_dec_ref(v___y_2972_);
lean_dec(v_ref_2970_);
return v_res_2975_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(lean_object* v_00_u03b1_2976_, lean_object* v_msg_2977_, lean_object* v___y_2978_, lean_object* v___y_2979_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___redArg(v_msg_2977_, v___y_2978_, v___y_2979_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6___boxed(lean_object* v_00_u03b1_2983_, lean_object* v_msg_2984_, lean_object* v___y_2985_, lean_object* v___y_2986_, lean_object* v___y_2987_){
_start:
{
lean_object* v_res_2988_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive_spec__0_spec__0_spec__1_spec__2_spec__4_spec__6(v_00_u03b1_2983_, v_msg_2984_, v___y_2985_, v___y_2986_);
v_res_2988_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2988_, 0, _res.v0);
}
lean_dec(v___y_2986_);
lean_dec_ref(v___y_2985_);
return v_res_2988_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_applyInjection_x3f(lean_object* v_goal_2989_, lean_object* v_fvarId_2990_, lean_object* v_a_2991_, lean_object* v_a_2992_, lean_object* v_a_2993_, lean_object* v_a_2994_){
_start:
{
lean_object* v_toGoalState_2996_; lean_object* v_mvarId_2997_; lean_object* v___x_2999_; uint8_t v_isShared_3000_; uint8_t v_isSharedCheck_3018_; 
v_toGoalState_2996_ = lean_ctor_get(v_goal_2989_, 0);
v_mvarId_2997_ = lean_ctor_get(v_goal_2989_, 1);
v_isSharedCheck_3018_ = !lean_is_exclusive(v_goal_2989_);
if (v_isSharedCheck_3018_ == 0)
{
v___x_2999_ = v_goal_2989_;
v_isShared_3000_ = v_isSharedCheck_3018_;
goto v_resetjp_2998_;
}
else
{
lean_inc(v_mvarId_2997_);
lean_inc(v_toGoalState_2996_);
lean_dec(v_goal_2989_);
v___x_2999_ = lean_box(0);
v_isShared_3000_ = v_isSharedCheck_3018_;
goto v_resetjp_2998_;
}
v_resetjp_2998_:
{
lean_object* v___y_3001_; uint8_t v___y_3002_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_injection_x3f(v_mvarId_2997_, v_fvarId_2990_, v_a_2991_, v_a_2992_, v_a_2993_, v_a_2994_);
v___y_3001_ = _res.v0;
v___y_3002_ = _res.v1;
}
if (v___y_3002_ == 0)
{
if (lean_obj_tag(v___y_3001_) == 1)
{
lean_object* v_val_3003_; lean_object* v___x_3005_; uint8_t v_isShared_3006_; uint8_t v_isSharedCheck_3014_; 
v_val_3003_ = lean_ctor_get(v___y_3001_, 0);
v_isSharedCheck_3014_ = !lean_is_exclusive(v___y_3001_);
if (v_isSharedCheck_3014_ == 0)
{
v___x_3005_ = v___y_3001_;
v_isShared_3006_ = v_isSharedCheck_3014_;
goto v_resetjp_3004_;
}
else
{
lean_inc(v_val_3003_);
lean_dec(v___y_3001_);
v___x_3005_ = lean_box(0);
v_isShared_3006_ = v_isSharedCheck_3014_;
goto v_resetjp_3004_;
}
v_resetjp_3004_:
{
lean_object* v___x_3008_; 
if (v_isShared_3000_ == 0)
{
lean_ctor_set(v___x_2999_, 1, v_val_3003_);
v___x_3008_ = v___x_2999_;
goto v_reusejp_3007_;
}
else
{
lean_object* v_reuseFailAlloc_3013_; 
v_reuseFailAlloc_3013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3013_, 0, v_toGoalState_2996_);
lean_ctor_set(v_reuseFailAlloc_3013_, 1, v_val_3003_);
v___x_3008_ = v_reuseFailAlloc_3013_;
goto v_reusejp_3007_;
}
v_reusejp_3007_:
{
lean_object* v___x_3010_; 
if (v_isShared_3006_ == 0)
{
lean_ctor_set(v___x_3005_, 0, v___x_3008_);
v___x_3010_ = v___x_3005_;
goto v_reusejp_3009_;
}
else
{
lean_object* v_reuseFailAlloc_3012_; 
v_reuseFailAlloc_3012_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3012_, 0, v___x_3008_);
v___x_3010_ = v_reuseFailAlloc_3012_;
goto v_reusejp_3009_;
}
v_reusejp_3009_:
{
uint8_t v_tag_3011_; 
v_tag_3011_ = 0;
struct lean_results_1 _res = {v___x_3010_, v_tag_3011_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3015_; uint8_t v_tag_3016_; 
lean_dec(v___y_3001_);
lean_del_object(v___x_2999_);
lean_dec_ref(v_toGoalState_2996_);
v___x_3015_ = lean_box(0);
v_tag_3016_ = 0;
struct lean_results_1 _res = {v___x_3015_, v_tag_3016_};
return _res;
}
}
else
{
uint8_t v_tag_3017_; 
lean_del_object(v___x_2999_);
lean_dec_ref(v_toGoalState_2996_);
v_tag_3017_ = 1;
struct lean_results_1 _res = {v___y_3001_, v_tag_3017_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_applyInjection_x3f___boxed(lean_object* v_goal_3019_, lean_object* v_fvarId_3020_, lean_object* v_a_3021_, lean_object* v_a_3022_, lean_object* v_a_3023_, lean_object* v_a_3024_, lean_object* v_a_3025_){
_start:
{
lean_object* v_res_3026_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_applyInjection_x3f(v_goal_3019_, v_fvarId_3020_, v_a_3021_, v_a_3022_, v_a_3023_, v_a_3024_);
v_res_3026_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3026_, 0, _res.v0);
}
lean_dec(v_a_3024_);
lean_dec_ref(v_a_3023_);
lean_dec(v_a_3022_);
lean_dec_ref(v_a_3021_);
return v_res_3026_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___redArg(lean_object* v_mvarId_3027_, lean_object* v_x_3028_, lean_object* v___y_3029_, lean_object* v___y_3030_, lean_object* v___y_3031_, lean_object* v___y_3032_){
_start:
{
lean_object* v___y_3034_; uint8_t v___y_3035_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_3027_, v_x_3028_, v___y_3029_, v___y_3030_, v___y_3031_, v___y_3032_);
v___y_3034_ = _res.v0;
v___y_3035_ = _res.v1;
}
if (v___y_3035_ == 0)
{
uint8_t v_tag_3036_; 
v_tag_3036_ = 0;
struct lean_results_1 _res = {v___y_3034_, v_tag_3036_};
return _res;
}
else
{
uint8_t v_tag_3037_; 
v_tag_3037_ = 1;
struct lean_results_1 _res = {v___y_3034_, v_tag_3037_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___redArg___boxed(lean_object* v_mvarId_3038_, lean_object* v_x_3039_, lean_object* v___y_3040_, lean_object* v___y_3041_, lean_object* v___y_3042_, lean_object* v___y_3043_, lean_object* v___y_3044_){
_start:
{
lean_object* v_res_3045_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___redArg(v_mvarId_3038_, v_x_3039_, v___y_3040_, v___y_3041_, v___y_3042_, v___y_3043_);
v_res_3045_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3045_, 0, _res.v0);
}
lean_dec(v___y_3043_);
lean_dec_ref(v___y_3042_);
lean_dec(v___y_3041_);
lean_dec_ref(v___y_3040_);
return v_res_3045_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0(lean_object* v_00_u03b1_3046_, lean_object* v_mvarId_3047_, lean_object* v_x_3048_, lean_object* v___y_3049_, lean_object* v___y_3050_, lean_object* v___y_3051_, lean_object* v___y_3052_){
_start:
{
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___redArg(v_mvarId_3047_, v_x_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___boxed(lean_object* v_00_u03b1_3056_, lean_object* v_mvarId_3057_, lean_object* v_x_3058_, lean_object* v___y_3059_, lean_object* v___y_3060_, lean_object* v___y_3061_, lean_object* v___y_3062_, lean_object* v___y_3063_){
_start:
{
lean_object* v_res_3064_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0(v_00_u03b1_3056_, v_mvarId_3057_, v_x_3058_, v___y_3059_, v___y_3060_, v___y_3061_, v___y_3062_);
v_res_3064_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3064_, 0, _res.v0);
}
lean_dec(v___y_3062_);
lean_dec_ref(v___y_3061_);
lean_dec(v___y_3060_);
lean_dec_ref(v___y_3059_);
return v_res_3064_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp___lam__0(lean_object* v_mvarId_3065_, lean_object* v_toGoalState_3066_, lean_object* v_goal_3067_, lean_object* v___y_3068_, lean_object* v___y_3069_, lean_object* v___y_3070_, lean_object* v___y_3071_){
_start:
{
lean_object* v___y_3073_; uint8_t v___y_3074_; 
lean_inc(v_mvarId_3065_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3065_, v___y_3068_, v___y_3069_, v___y_3070_, v___y_3071_);
v___y_3073_ = _res.v0;
v___y_3074_ = _res.v1;
}
if (v___y_3074_ == 0)
{
lean_object* v___y_3075_; uint8_t v___y_3076_; 
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v___y_3073_, v___y_3068_, v___y_3069_, v___y_3070_, v___y_3071_);
v___y_3075_ = _res.v0;
v___y_3076_ = _res.v1;
}
if (v___y_3076_ == 0)
{
uint8_t v___x_3077_; 
v___x_3077_ = lean_unbox(v___y_3075_);
lean_dec(v___y_3075_);
if (v___x_3077_ == 0)
{
lean_object* v___y_3078_; uint8_t v___y_3079_; 
lean_dec_ref(v_goal_3067_);
{
struct lean_results_1 _res = l_Lean_MVarId_exfalso(v_mvarId_3065_, v___y_3068_, v___y_3069_, v___y_3070_, v___y_3071_);
v___y_3078_ = _res.v0;
v___y_3079_ = _res.v1;
}
if (v___y_3079_ == 0)
{
lean_object* v___x_3080_; uint8_t v_tag_3081_; 
v___x_3080_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3080_, 0, v_toGoalState_3066_);
lean_ctor_set(v___x_3080_, 1, v___y_3078_);
v_tag_3081_ = 0;
struct lean_results_1 _res = {v___x_3080_, v_tag_3081_};
return _res;
}
else
{
uint8_t v_tag_3082_; 
lean_dec_ref(v_toGoalState_3066_);
v_tag_3082_ = 1;
struct lean_results_1 _res = {v___y_3078_, v_tag_3082_};
return _res;
}
}
else
{
uint8_t v_tag_3083_; 
lean_dec_ref(v_toGoalState_3066_);
lean_dec(v_mvarId_3065_);
v_tag_3083_ = 0;
struct lean_results_1 _res = {v_goal_3067_, v_tag_3083_};
return _res;
}
}
else
{
uint8_t v_tag_3084_; 
lean_dec_ref(v_goal_3067_);
lean_dec_ref(v_toGoalState_3066_);
lean_dec(v_mvarId_3065_);
v_tag_3084_ = 1;
struct lean_results_1 _res = {v___y_3075_, v_tag_3084_};
return _res;
}
}
else
{
uint8_t v_tag_3085_; 
lean_dec_ref(v_goal_3067_);
lean_dec_ref(v_toGoalState_3066_);
lean_dec(v_mvarId_3065_);
v_tag_3085_ = 1;
struct lean_results_1 _res = {v___y_3073_, v_tag_3085_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp___lam__0___boxed(lean_object* v_mvarId_3086_, lean_object* v_toGoalState_3087_, lean_object* v_goal_3088_, lean_object* v___y_3089_, lean_object* v___y_3090_, lean_object* v___y_3091_, lean_object* v___y_3092_, lean_object* v___y_3093_){
_start:
{
lean_object* v_res_3094_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp___lam__0(v_mvarId_3086_, v_toGoalState_3087_, v_goal_3088_, v___y_3089_, v___y_3090_, v___y_3091_, v___y_3092_);
v_res_3094_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3094_, 0, _res.v0);
}
lean_dec(v___y_3092_);
lean_dec_ref(v___y_3091_);
lean_dec(v___y_3090_);
lean_dec_ref(v___y_3089_);
return v_res_3094_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp(lean_object* v_goal_3095_, lean_object* v_a_3096_, lean_object* v_a_3097_, lean_object* v_a_3098_, lean_object* v_a_3099_){
_start:
{
lean_object* v_toGoalState_3101_; lean_object* v_mvarId_3102_; lean_object* v___f_3103_; 
v_toGoalState_3101_ = lean_ctor_get(v_goal_3095_, 0);
lean_inc_ref(v_toGoalState_3101_);
v_mvarId_3102_ = lean_ctor_get(v_goal_3095_, 1);
lean_inc_n(v_mvarId_3102_, 2);
v___f_3103_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp___lam__0___boxed), 8, 3);
lean_closure_set(v___f_3103_, 0, v_mvarId_3102_);
lean_closure_set(v___f_3103_, 1, v_toGoalState_3101_);
lean_closure_set(v___f_3103_, 2, v_goal_3095_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp_spec__0___redArg(v_mvarId_3102_, v___f_3103_, v_a_3096_, v_a_3097_, v_a_3098_, v_a_3099_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp___boxed(lean_object* v_goal_3106_, lean_object* v_a_3107_, lean_object* v_a_3108_, lean_object* v_a_3109_, lean_object* v_a_3110_, lean_object* v_a_3111_){
_start:
{
lean_object* v_res_3112_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp(v_goal_3106_, v_a_3107_, v_a_3108_, v_a_3109_, v_a_3110_);
v_res_3112_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3112_, 0, _res.v0);
}
lean_dec(v_a_3110_);
lean_dec_ref(v_a_3109_);
lean_dec(v_a_3108_);
lean_dec_ref(v_a_3107_);
return v_res_3112_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget___lam__0(lean_object* v_toGoalState_3113_, lean_object* v_mvarId_3114_, lean_object* v_goal_3115_, lean_object* v___y_3116_, lean_object* v___y_3117_, lean_object* v___y_3118_, lean_object* v___y_3119_, lean_object* v___y_3120_, lean_object* v___y_3121_, lean_object* v___y_3122_, lean_object* v___y_3123_, lean_object* v___y_3124_){
_start:
{
lean_object* v_mvarId_3127_; lean_object* v___y_3130_; uint8_t v___y_3131_; 
lean_inc(v_mvarId_3114_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3114_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3130_ = _res.v0;
v___y_3131_ = _res.v1;
}
if (v___y_3131_ == 0)
{
lean_object* v___y_3132_; uint8_t v___y_3133_; 
lean_inc(v___y_3130_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_simpCore(v___y_3130_, v___y_3116_, v___y_3117_, v___y_3118_, v___y_3119_, v___y_3120_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3132_ = _res.v0;
v___y_3133_ = _res.v1;
}
if (v___y_3133_ == 0)
{
lean_object* v_expr_3134_; lean_object* v_proof_x3f_3135_; uint8_t v___x_3136_; 
v_expr_3134_ = lean_ctor_get(v___y_3132_, 0);
lean_inc_ref(v_expr_3134_);
v_proof_x3f_3135_ = lean_ctor_get(v___y_3132_, 1);
lean_inc(v_proof_x3f_3135_);
lean_dec(v___y_3132_);
v___x_3136_ = lean_expr_eqv(v_expr_3134_, v___y_3130_);
lean_dec(v___y_3130_);
if (v___x_3136_ == 0)
{
lean_dec_ref(v_goal_3115_);
if (!lean_is_scalar(v_proof_x3f_3135_))
{
lean_object* v_val_3140_; lean_object* v___y_3141_; uint8_t v___y_3142_; 
v_val_3140_ = lean_ctor_get(v_proof_x3f_3135_, 0);
lean_inc(v_val_3140_);
lean_dec_ref_known(v_proof_x3f_3135_, 1);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v_mvarId_3114_, v_expr_3134_, v_val_3140_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3141_ = _res.v0;
v___y_3142_ = _res.v1;
}
if (v___y_3142_ == 0)
{
v_mvarId_3127_ = v___y_3141_;
goto v___jp_3126_;
}
else
{
uint8_t v_tag_3143_; 
lean_dec_ref(v_toGoalState_3113_);
v_tag_3143_ = 1;
struct lean_results_1 _res = {v___y_3141_, v_tag_3143_};
return _res;
}
}
else
{
lean_object* v___y_3137_; uint8_t v___y_3138_; 
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetDefEq(v_mvarId_3114_, v_expr_3134_, v___y_3121_, v___y_3122_, v___y_3123_, v___y_3124_);
v___y_3137_ = _res.v0;
v___y_3138_ = _res.v1;
}
if (v___y_3138_ == 0)
{
v_mvarId_3127_ = v___y_3137_;
goto v___jp_3126_;
}
else
{
uint8_t v_tag_3139_; 
lean_dec_ref(v_toGoalState_3113_);
v_tag_3139_ = 1;
struct lean_results_1 _res = {v___y_3137_, v_tag_3139_};
return _res;
}
}
}
else
{
uint8_t v_tag_3144_; 
lean_dec(v_proof_x3f_3135_);
lean_dec_ref(v_expr_3134_);
lean_dec(v_mvarId_3114_);
lean_dec_ref(v_toGoalState_3113_);
v_tag_3144_ = 0;
struct lean_results_1 _res = {v_goal_3115_, v_tag_3144_};
return _res;
}
}
else
{
uint8_t v_tag_3145_; 
lean_dec(v___y_3130_);
lean_dec_ref(v_goal_3115_);
lean_dec(v_mvarId_3114_);
lean_dec_ref(v_toGoalState_3113_);
v_tag_3145_ = 1;
struct lean_results_1 _res = {v___y_3132_, v_tag_3145_};
return _res;
}
}
else
{
uint8_t v_tag_3146_; 
lean_dec_ref(v_goal_3115_);
lean_dec(v_mvarId_3114_);
lean_dec_ref(v_toGoalState_3113_);
v_tag_3146_ = 1;
struct lean_results_1 _res = {v___y_3130_, v_tag_3146_};
return _res;
}
v___jp_3126_:
{
lean_object* v___x_3128_; uint8_t v_tag_3129_; 
v___x_3128_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3128_, 0, v_toGoalState_3113_);
lean_ctor_set(v___x_3128_, 1, v_mvarId_3127_);
v_tag_3129_ = 0;
struct lean_results_1 _res = {v___x_3128_, v_tag_3129_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget___lam__0___boxed(lean_object* v_toGoalState_3147_, lean_object* v_mvarId_3148_, lean_object* v_goal_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_, lean_object* v___y_3155_, lean_object* v___y_3156_, lean_object* v___y_3157_, lean_object* v___y_3158_, lean_object* v___y_3159_){
_start:
{
lean_object* v_res_3160_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget___lam__0(v_toGoalState_3147_, v_mvarId_3148_, v_goal_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_, v___y_3154_, v___y_3155_, v___y_3156_, v___y_3157_, v___y_3158_);
v_res_3160_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3160_, 0, _res.v0);
}
lean_dec(v___y_3158_);
lean_dec_ref(v___y_3157_);
lean_dec(v___y_3156_);
lean_dec_ref(v___y_3155_);
lean_dec(v___y_3154_);
lean_dec_ref(v___y_3153_);
lean_dec(v___y_3152_);
lean_dec_ref(v___y_3151_);
lean_dec(v___y_3150_);
return v_res_3160_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget(lean_object* v_goal_3161_, lean_object* v_a_3162_, lean_object* v_a_3163_, lean_object* v_a_3164_, lean_object* v_a_3165_, lean_object* v_a_3166_, lean_object* v_a_3167_, lean_object* v_a_3168_, lean_object* v_a_3169_, lean_object* v_a_3170_){
_start:
{
lean_object* v_toGoalState_3172_; lean_object* v_mvarId_3173_; lean_object* v___f_3174_; 
v_toGoalState_3172_ = lean_ctor_get(v_goal_3161_, 0);
lean_inc_ref(v_toGoalState_3172_);
v_mvarId_3173_ = lean_ctor_get(v_goal_3161_, 1);
lean_inc_n(v_mvarId_3173_, 2);
v___f_3174_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget___lam__0___boxed), 13, 3);
lean_closure_set(v___f_3174_, 0, v_toGoalState_3172_);
lean_closure_set(v___f_3174_, 1, v_mvarId_3173_);
lean_closure_set(v___f_3174_, 2, v_goal_3161_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_3173_, v___f_3174_, v_a_3162_, v_a_3163_, v_a_3164_, v_a_3165_, v_a_3166_, v_a_3167_, v_a_3168_, v_a_3169_, v_a_3170_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget___boxed(lean_object* v_goal_3177_, lean_object* v_a_3178_, lean_object* v_a_3179_, lean_object* v_a_3180_, lean_object* v_a_3181_, lean_object* v_a_3182_, lean_object* v_a_3183_, lean_object* v_a_3184_, lean_object* v_a_3185_, lean_object* v_a_3186_, lean_object* v_a_3187_){
_start:
{
lean_object* v_res_3188_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget(v_goal_3177_, v_a_3178_, v_a_3179_, v_a_3180_, v_a_3181_, v_a_3182_, v_a_3183_, v_a_3184_, v_a_3185_, v_a_3186_);
v_res_3188_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3188_, 0, _res.v0);
}
lean_dec(v_a_3186_);
lean_dec_ref(v_a_3185_);
lean_dec(v_a_3184_);
lean_dec_ref(v_a_3183_);
lean_dec(v_a_3182_);
lean_dec_ref(v_a_3181_);
lean_dec(v_a_3180_);
lean_dec_ref(v_a_3179_);
lean_dec(v_a_3178_);
return v_res_3188_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Goal_lastDecl_x3f(lean_object* v_goal_3189_, lean_object* v_a_3190_, lean_object* v_a_3191_, lean_object* v_a_3192_, lean_object* v_a_3193_){
_start:
{
lean_object* v_mvarId_3195_; lean_object* v___y_3196_; uint8_t v___y_3197_; 
v_mvarId_3195_ = lean_ctor_get(v_goal_3189_, 1);
lean_inc(v_mvarId_3195_);
lean_dec_ref(v_goal_3189_);
{
struct lean_results_1 _res = l_Lean_MVarId_getDecl(v_mvarId_3195_, v_a_3190_, v_a_3191_, v_a_3192_, v_a_3193_);
v___y_3196_ = _res.v0;
v___y_3197_ = _res.v1;
}
if (v___y_3197_ == 0)
{
lean_object* v_lctx_3198_; lean_object* v___x_3199_; uint8_t v_tag_3200_; 
v_lctx_3198_ = lean_ctor_get(v___y_3196_, 1);
lean_inc_ref(v_lctx_3198_);
lean_dec(v___y_3196_);
v___x_3199_ = l_Lean_LocalContext_lastDecl(v_lctx_3198_);
lean_dec_ref(v_lctx_3198_);
v_tag_3200_ = 0;
struct lean_results_1 _res = {v___x_3199_, v_tag_3200_};
return _res;
}
else
{
uint8_t v_tag_3201_; 
v_tag_3201_ = 1;
struct lean_results_1 _res = {v___y_3196_, v_tag_3201_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Goal_lastDecl_x3f___boxed(lean_object* v_goal_3202_, lean_object* v_a_3203_, lean_object* v_a_3204_, lean_object* v_a_3205_, lean_object* v_a_3206_, lean_object* v_a_3207_){
_start:
{
lean_object* v_res_3208_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Goal_lastDecl_x3f(v_goal_3202_, v_a_3203_, v_a_3204_, v_a_3205_, v_a_3206_);
v_res_3208_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3208_, 0, _res.v0);
}
lean_dec(v_a_3206_);
lean_dec_ref(v_a_3205_);
lean_dec(v_a_3204_);
lean_dec_ref(v_a_3203_);
return v_res_3208_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__0(lean_object* v_goal_3209_, lean_object* v_fvarId_3210_, lean_object* v_generation_3211_, lean_object* v___y_3212_, lean_object* v___y_3213_, lean_object* v___y_3214_, lean_object* v___y_3215_, lean_object* v___y_3216_, lean_object* v___y_3217_, lean_object* v___y_3218_, lean_object* v___y_3219_, lean_object* v___y_3220_){
_start:
{
lean_object* v___x_3222_; lean_object* v___y_3223_; uint8_t v___y_3224_; 
v___x_3222_ = lean_st_mk_ref(v_goal_3209_);
lean_inc(v_fvarId_3210_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addHypothesis(v_fvarId_3210_, v_generation_3211_, v___x_3222_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3223_ = _res.v0;
v___y_3224_ = _res.v1;
}
if (v___y_3224_ == 0)
{
lean_object* v___y_3225_; uint8_t v___y_3226_; 
lean_dec(v___y_3223_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_3210_, v___y_3217_, v___y_3219_, v___y_3220_);
v___y_3225_ = _res.v0;
v___y_3226_ = _res.v1;
}
if (v___y_3226_ == 0)
{
lean_object* v___y_3227_; uint8_t v___y_3228_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_markCaseSplitAsResolved(v___y_3225_, v___x_3222_, v___y_3212_, v___y_3213_, v___y_3214_, v___y_3215_, v___y_3216_, v___y_3217_, v___y_3218_, v___y_3219_, v___y_3220_);
v___y_3227_ = _res.v0;
v___y_3228_ = _res.v1;
}
if (v___y_3228_ == 0)
{
lean_object* v___x_3229_; lean_object* v___x_3230_; uint8_t v_tag_3231_; 
lean_dec(v___y_3227_);
v___x_3229_ = lean_st_ref_get(v___x_3222_);
v___x_3230_ = lean_st_ref_get(v___x_3222_);
lean_dec(v___x_3222_);
lean_dec(v___x_3230_);
v_tag_3231_ = 0;
struct lean_results_1 _res = {v___x_3229_, v_tag_3231_};
return _res;
}
else
{
uint8_t v_tag_3232_; 
lean_dec(v___x_3222_);
v_tag_3232_ = 1;
struct lean_results_1 _res = {v___y_3227_, v_tag_3232_};
return _res;
}
}
else
{
uint8_t v_tag_3233_; 
lean_dec(v___x_3222_);
v_tag_3233_ = 1;
struct lean_results_1 _res = {v___y_3225_, v_tag_3233_};
return _res;
}
}
else
{
uint8_t v_tag_3234_; 
lean_dec(v___x_3222_);
lean_dec(v_fvarId_3210_);
v_tag_3234_ = 1;
struct lean_results_1 _res = {v___y_3223_, v_tag_3234_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__0___boxed(lean_object* v_goal_3235_, lean_object* v_fvarId_3236_, lean_object* v_generation_3237_, lean_object* v___y_3238_, lean_object* v___y_3239_, lean_object* v___y_3240_, lean_object* v___y_3241_, lean_object* v___y_3242_, lean_object* v___y_3243_, lean_object* v___y_3244_, lean_object* v___y_3245_, lean_object* v___y_3246_, lean_object* v___y_3247_){
_start:
{
lean_object* v_res_3248_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__0(v_goal_3235_, v_fvarId_3236_, v_generation_3237_, v___y_3238_, v___y_3239_, v___y_3240_, v___y_3241_, v___y_3242_, v___y_3243_, v___y_3244_, v___y_3245_, v___y_3246_);
v_res_3248_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3248_, 0, _res.v0);
}
lean_dec(v___y_3246_);
lean_dec_ref(v___y_3245_);
lean_dec(v___y_3244_);
lean_dec_ref(v___y_3243_);
lean_dec(v___y_3242_);
lean_dec_ref(v___y_3241_);
lean_dec(v___y_3240_);
lean_dec_ref(v___y_3239_);
lean_dec(v___y_3238_);
return v_res_3248_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___redArg(lean_object* v_kp_3249_, lean_object* v_as_x27_3250_, lean_object* v_b_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_, lean_object* v___y_3259_, lean_object* v___y_3260_){
_start:
{
if (!lean_is_scalar(v_as_x27_3250_))
{
lean_object* v_head_3263_; lean_object* v_tail_3264_; lean_object* v_fst_3265_; lean_object* v_snd_3266_; lean_object* v___x_3268_; uint8_t v_isShared_3269_; uint8_t v_isSharedCheck_3288_; 
v_head_3263_ = lean_ctor_get(v_as_x27_3250_, 0);
v_tail_3264_ = lean_ctor_get(v_as_x27_3250_, 1);
v_fst_3265_ = lean_ctor_get(v_b_3251_, 0);
v_snd_3266_ = lean_ctor_get(v_b_3251_, 1);
v_isSharedCheck_3288_ = !lean_is_exclusive(v_b_3251_);
if (v_isSharedCheck_3288_ == 0)
{
v___x_3268_ = v_b_3251_;
v_isShared_3269_ = v_isSharedCheck_3288_;
goto v_resetjp_3267_;
}
else
{
lean_inc(v_snd_3266_);
lean_inc(v_fst_3265_);
lean_dec(v_b_3251_);
v___x_3268_ = lean_box(0);
v_isShared_3269_ = v_isSharedCheck_3288_;
goto v_resetjp_3267_;
}
v_resetjp_3267_:
{
lean_object* v___x_3270_; 
lean_inc_ref(v_kp_3249_);
lean_inc(v___y_3260_);
lean_inc_ref(v___y_3259_);
lean_inc(v___y_3258_);
lean_inc_ref(v___y_3257_);
lean_inc(v___y_3256_);
lean_inc_ref(v___y_3255_);
lean_inc(v___y_3254_);
lean_inc_ref(v___y_3253_);
lean_inc(v___y_3252_);
lean_inc(v_head_3263_);
v___x_3270_ = lean_apply_11(v_kp_3249_, v_head_3263_, v___y_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_, v___y_3258_, v___y_3259_, v___y_3260_, lean_box(0));
if (lean_ptr_tag(v___x_3270_) == 0)
{
lean_object* v_a_3271_; 
v_a_3271_ = lean_ctor_get(v___x_3270_, 0);
lean_inc(v_a_3271_);
lean_dec_ref_known(v___x_3270_, 1);
if (lean_obj_tag(v_a_3271_) == 0)
{
lean_object* v_seq_3272_; lean_object* v___x_3273_; lean_object* v___x_3275_; 
v_seq_3272_ = lean_ctor_get(v_a_3271_, 0);
lean_inc(v_seq_3272_);
lean_dec_ref_known(v_a_3271_, 1);
v___x_3273_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_fst_3265_, v_seq_3272_);
if (v_isShared_3269_ == 0)
{
lean_ctor_set(v___x_3268_, 0, v___x_3273_);
v___x_3275_ = v___x_3268_;
goto v_reusejp_3274_;
}
else
{
lean_object* v_reuseFailAlloc_3278_; 
v_reuseFailAlloc_3278_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3278_, 0, v___x_3273_);
lean_ctor_set(v_reuseFailAlloc_3278_, 1, v_snd_3266_);
v___x_3275_ = v_reuseFailAlloc_3278_;
goto v_reusejp_3274_;
}
v_reusejp_3274_:
{
v_as_x27_3250_ = v_tail_3264_;
v_b_3251_ = v___x_3275_;
goto _start;
}
}
else
{
lean_object* v_gs_3279_; lean_object* v___x_3280_; lean_object* v___x_3282_; 
v_gs_3279_ = lean_ctor_get(v_a_3271_, 0);
lean_inc(v_gs_3279_);
lean_dec_ref_known(v_a_3271_, 1);
v___x_3280_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_snd_3266_, v_gs_3279_);
if (v_isShared_3269_ == 0)
{
lean_ctor_set(v___x_3268_, 1, v___x_3280_);
v___x_3282_ = v___x_3268_;
goto v_reusejp_3281_;
}
else
{
lean_object* v_reuseFailAlloc_3285_; 
v_reuseFailAlloc_3285_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3285_, 0, v_fst_3265_);
lean_ctor_set(v_reuseFailAlloc_3285_, 1, v___x_3280_);
v___x_3282_ = v_reuseFailAlloc_3285_;
goto v_reusejp_3281_;
}
v_reusejp_3281_:
{
v_as_x27_3250_ = v_tail_3264_;
v_b_3251_ = v___x_3282_;
goto _start;
}
}
}
else
{
lean_object* v_a_3286_; uint8_t v_tag_3287_; 
lean_del_object(v___x_3268_);
lean_dec(v_snd_3266_);
lean_dec(v_fst_3265_);
lean_dec_ref(v_kp_3249_);
v_a_3286_ = lean_ctor_get(v___x_3270_, 0);
lean_inc(v_a_3286_);
lean_dec_ref_known(v___x_3270_, 1);
v_tag_3287_ = 1;
struct lean_results_1 _res = {v_a_3286_, v_tag_3287_};
return _res;
}
}
}
else
{
uint8_t v_tag_3262_; 
lean_dec_ref(v_kp_3249_);
v_tag_3262_ = 0;
struct lean_results_1 _res = {v_b_3251_, v_tag_3262_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___redArg___boxed(lean_object* v_kp_3289_, lean_object* v_as_x27_3290_, lean_object* v_b_3291_, lean_object* v___y_3292_, lean_object* v___y_3293_, lean_object* v___y_3294_, lean_object* v___y_3295_, lean_object* v___y_3296_, lean_object* v___y_3297_, lean_object* v___y_3298_, lean_object* v___y_3299_, lean_object* v___y_3300_, lean_object* v___y_3301_){
_start:
{
lean_object* v_res_3302_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___redArg(v_kp_3289_, v_as_x27_3290_, v_b_3291_, v___y_3292_, v___y_3293_, v___y_3294_, v___y_3295_, v___y_3296_, v___y_3297_, v___y_3298_, v___y_3299_, v___y_3300_);
v_res_3302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3302_, 0, _res.v0);
}
lean_dec(v___y_3300_);
lean_dec_ref(v___y_3299_);
lean_dec(v___y_3298_);
lean_dec_ref(v___y_3297_);
lean_dec(v___y_3296_);
lean_dec_ref(v___y_3295_);
lean_dec(v___y_3294_);
lean_dec_ref(v___y_3293_);
lean_dec(v___y_3292_);
lean_dec(v_as_x27_3290_);
return v_res_3302_;
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__0(lean_object* v___x_3303_, uint8_t v___x_3304_, uint64_t v_a_3305_, lean_object* v_a_3306_, lean_object* v_a_3307_){
_start:
{
if (!lean_is_scalar(v_a_3306_))
{
lean_object* v_ematch_3309_; lean_object* v_head_3310_; lean_object* v_tail_3311_; lean_object* v___x_3313_; uint8_t v_isShared_3314_; uint8_t v_isSharedCheck_3366_; 
v_ematch_3309_ = lean_ctor_get(v___x_3303_, 14);
lean_inc_ref(v_ematch_3309_);
v_head_3310_ = lean_ctor_get(v_a_3306_, 0);
v_tail_3311_ = lean_ctor_get(v_a_3306_, 1);
v_isSharedCheck_3366_ = !lean_is_exclusive(v_a_3306_);
if (v_isSharedCheck_3366_ == 0)
{
v___x_3313_ = v_a_3306_;
v_isShared_3314_ = v_isSharedCheck_3366_;
goto v_resetjp_3312_;
}
else
{
lean_inc(v_tail_3311_);
lean_inc(v_head_3310_);
lean_dec(v_a_3306_);
v___x_3313_ = lean_box(0);
v_isShared_3314_ = v_isSharedCheck_3366_;
goto v_resetjp_3312_;
}
v_resetjp_3312_:
{
lean_object* v_nextDeclIdx_3315_; lean_object* v_enodeMap_3316_; lean_object* v_exprs_3317_; lean_object* v_parents_3318_; lean_object* v_congrTable_3319_; lean_object* v_appMap_3320_; lean_object* v_indicesFound_3321_; lean_object* v_toProcess_3322_; lean_object* v_internalizing_3323_; lean_object* v_nextIdx_3324_; lean_object* v_newRawFacts_3325_; lean_object* v_facts_3326_; lean_object* v_extThms_3327_; lean_object* v_numExtInstances_3328_; lean_object* v_inj_3329_; lean_object* v_split_3330_; lean_object* v_clean_3331_; lean_object* v_sstates_3332_; lean_object* v_goalStack_3333_; uint64_t v_introBase_3334_; lean_object* v_numIntros_3335_; lean_object* v_relevance_3336_; lean_object* v_thmMap_3337_; lean_object* v_gmt_3338_; lean_object* v_thms_3339_; lean_object* v_newThms_3340_; lean_object* v_numInstances_3341_; lean_object* v_numDelayedInstances_3342_; lean_object* v_preInstances_3343_; lean_object* v_nextThmIdx_3344_; lean_object* v_matchEqNames_3345_; lean_object* v_delayedThmInsts_3346_; lean_object* v___x_3348_; uint8_t v_isShared_3349_; uint8_t v_isSharedCheck_3364_; 
v_nextDeclIdx_3315_ = lean_ctor_get(v___x_3303_, 0);
v_enodeMap_3316_ = lean_ctor_get(v___x_3303_, 1);
v_exprs_3317_ = lean_ctor_get(v___x_3303_, 2);
v_parents_3318_ = lean_ctor_get(v___x_3303_, 3);
v_congrTable_3319_ = lean_ctor_get(v___x_3303_, 4);
v_appMap_3320_ = lean_ctor_get(v___x_3303_, 5);
v_indicesFound_3321_ = lean_ctor_get(v___x_3303_, 6);
v_toProcess_3322_ = lean_ctor_get(v___x_3303_, 7);
v_internalizing_3323_ = lean_ctor_get(v___x_3303_, 8);
v_nextIdx_3324_ = lean_ctor_get(v___x_3303_, 9);
v_newRawFacts_3325_ = lean_ctor_get(v___x_3303_, 10);
v_facts_3326_ = lean_ctor_get(v___x_3303_, 11);
v_extThms_3327_ = lean_ctor_get(v___x_3303_, 12);
v_numExtInstances_3328_ = lean_ctor_get(v___x_3303_, 13);
v_inj_3329_ = lean_ctor_get(v___x_3303_, 15);
v_split_3330_ = lean_ctor_get(v___x_3303_, 16);
v_clean_3331_ = lean_ctor_get(v___x_3303_, 17);
v_sstates_3332_ = lean_ctor_get(v___x_3303_, 18);
v_goalStack_3333_ = lean_ctor_get(v___x_3303_, 19);
v_introBase_3334_ = lean_ctor_get_uint64(v___x_3303_, sizeof(void*)*22);
v_numIntros_3335_ = lean_ctor_get(v___x_3303_, 20);
v_relevance_3336_ = lean_ctor_get(v___x_3303_, 21);
v_thmMap_3337_ = lean_ctor_get(v_ematch_3309_, 0);
v_gmt_3338_ = lean_ctor_get(v_ematch_3309_, 1);
v_thms_3339_ = lean_ctor_get(v_ematch_3309_, 2);
v_newThms_3340_ = lean_ctor_get(v_ematch_3309_, 3);
v_numInstances_3341_ = lean_ctor_get(v_ematch_3309_, 4);
v_numDelayedInstances_3342_ = lean_ctor_get(v_ematch_3309_, 5);
v_preInstances_3343_ = lean_ctor_get(v_ematch_3309_, 7);
v_nextThmIdx_3344_ = lean_ctor_get(v_ematch_3309_, 8);
v_matchEqNames_3345_ = lean_ctor_get(v_ematch_3309_, 9);
v_delayedThmInsts_3346_ = lean_ctor_get(v_ematch_3309_, 10);
v_isSharedCheck_3364_ = !lean_is_exclusive(v_ematch_3309_);
if (v_isSharedCheck_3364_ == 0)
{
lean_object* v_unused_3365_; 
v_unused_3365_ = lean_ctor_get(v_ematch_3309_, 6);
lean_dec(v_unused_3365_);
v___x_3348_ = v_ematch_3309_;
v_isShared_3349_ = v_isSharedCheck_3364_;
goto v_resetjp_3347_;
}
else
{
lean_inc(v_delayedThmInsts_3346_);
lean_inc(v_matchEqNames_3345_);
lean_inc(v_nextThmIdx_3344_);
lean_inc(v_preInstances_3343_);
lean_inc(v_numDelayedInstances_3342_);
lean_inc(v_numInstances_3341_);
lean_inc(v_newThms_3340_);
lean_inc(v_thms_3339_);
lean_inc(v_gmt_3338_);
lean_inc(v_thmMap_3337_);
lean_dec(v_ematch_3309_);
v___x_3348_ = lean_box(0);
v_isShared_3349_ = v_isSharedCheck_3364_;
goto v_resetjp_3347_;
}
v_resetjp_3347_:
{
lean_object* v___x_3350_; lean_object* v___x_3351_; lean_object* v___x_3353_; 
v___x_3350_ = lean_array_get_size(v_a_3307_);
v___x_3351_ = lean_unsigned_to_nat(0u);
if (v_isShared_3349_ == 0)
{
lean_ctor_set(v___x_3348_, 6, v___x_3351_);
v___x_3353_ = v___x_3348_;
goto v_reusejp_3352_;
}
else
{
lean_object* v_reuseFailAlloc_3363_; 
v_reuseFailAlloc_3363_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v_reuseFailAlloc_3363_, 0, v_thmMap_3337_);
lean_ctor_set(v_reuseFailAlloc_3363_, 1, v_gmt_3338_);
lean_ctor_set(v_reuseFailAlloc_3363_, 2, v_thms_3339_);
lean_ctor_set(v_reuseFailAlloc_3363_, 3, v_newThms_3340_);
lean_ctor_set(v_reuseFailAlloc_3363_, 4, v_numInstances_3341_);
lean_ctor_set(v_reuseFailAlloc_3363_, 5, v_numDelayedInstances_3342_);
lean_ctor_set(v_reuseFailAlloc_3363_, 6, v___x_3351_);
lean_ctor_set(v_reuseFailAlloc_3363_, 7, v_preInstances_3343_);
lean_ctor_set(v_reuseFailAlloc_3363_, 8, v_nextThmIdx_3344_);
lean_ctor_set(v_reuseFailAlloc_3363_, 9, v_matchEqNames_3345_);
lean_ctor_set(v_reuseFailAlloc_3363_, 10, v_delayedThmInsts_3346_);
v___x_3353_ = v_reuseFailAlloc_3363_;
goto v_reusejp_3352_;
}
v_reusejp_3352_:
{
lean_object* v___x_3354_; lean_object* v___x_3356_; 
lean_inc_ref(v_relevance_3336_);
lean_inc(v_numIntros_3335_);
lean_inc_ref(v_goalStack_3333_);
lean_inc_ref(v_sstates_3332_);
lean_inc_ref(v_clean_3331_);
lean_inc_ref(v_split_3330_);
lean_inc_ref(v_inj_3329_);
lean_inc(v_numExtInstances_3328_);
lean_inc_ref(v_extThms_3327_);
lean_inc_ref(v_facts_3326_);
lean_inc_ref(v_newRawFacts_3325_);
lean_inc(v_nextIdx_3324_);
lean_inc_ref(v_internalizing_3323_);
lean_inc_ref(v_toProcess_3322_);
lean_inc_ref(v_indicesFound_3321_);
lean_inc_ref(v_appMap_3320_);
lean_inc_ref(v_congrTable_3319_);
lean_inc_ref(v_parents_3318_);
lean_inc_ref(v_exprs_3317_);
lean_inc_ref(v_enodeMap_3316_);
lean_inc(v_nextDeclIdx_3315_);
v___x_3354_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v___x_3354_, 0, v_nextDeclIdx_3315_);
lean_ctor_set(v___x_3354_, 1, v_enodeMap_3316_);
lean_ctor_set(v___x_3354_, 2, v_exprs_3317_);
lean_ctor_set(v___x_3354_, 3, v_parents_3318_);
lean_ctor_set(v___x_3354_, 4, v_congrTable_3319_);
lean_ctor_set(v___x_3354_, 5, v_appMap_3320_);
lean_ctor_set(v___x_3354_, 6, v_indicesFound_3321_);
lean_ctor_set(v___x_3354_, 7, v_toProcess_3322_);
lean_ctor_set(v___x_3354_, 8, v_internalizing_3323_);
lean_ctor_set(v___x_3354_, 9, v_nextIdx_3324_);
lean_ctor_set(v___x_3354_, 10, v_newRawFacts_3325_);
lean_ctor_set(v___x_3354_, 11, v_facts_3326_);
lean_ctor_set(v___x_3354_, 12, v_extThms_3327_);
lean_ctor_set(v___x_3354_, 13, v_numExtInstances_3328_);
lean_ctor_set(v___x_3354_, 14, v___x_3353_);
lean_ctor_set(v___x_3354_, 15, v_inj_3329_);
lean_ctor_set(v___x_3354_, 16, v_split_3330_);
lean_ctor_set(v___x_3354_, 17, v_clean_3331_);
lean_ctor_set(v___x_3354_, 18, v_sstates_3332_);
lean_ctor_set(v___x_3354_, 19, v_goalStack_3333_);
lean_ctor_set(v___x_3354_, 20, v_numIntros_3335_);
lean_ctor_set(v___x_3354_, 21, v_relevance_3336_);
lean_ctor_set_uint8(v___x_3354_, sizeof(void*)*22 + 8, v___x_3304_);
lean_ctor_set_uint64(v___x_3354_, sizeof(void*)*22, v_introBase_3334_);
if (v_isShared_3314_ == 0)
{
lean_ctor_set_tag(v___x_3313_, 0);
lean_ctor_set(v___x_3313_, 1, v_head_3310_);
lean_ctor_set(v___x_3313_, 0, v___x_3354_);
v___x_3356_ = v___x_3313_;
goto v_reusejp_3355_;
}
else
{
lean_object* v_reuseFailAlloc_3362_; 
v_reuseFailAlloc_3362_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3362_, 0, v___x_3354_);
lean_ctor_set(v_reuseFailAlloc_3362_, 1, v_head_3310_);
v___x_3356_ = v_reuseFailAlloc_3362_;
goto v_reusejp_3355_;
}
v_reusejp_3355_:
{
uint64_t v___x_3357_; uint64_t v___x_3358_; lean_object* v___x_3359_; lean_object* v___x_3360_; 
v___x_3357_ = lean_uint64_of_nat(v___x_3350_);
v___x_3358_ = lean_uint64_mix_hash(v_a_3305_, v___x_3357_);
v___x_3359_ = l_Lean_Meta_Grind_Goal_setIntroBase(v___x_3356_, v___x_3358_);
v___x_3360_ = lean_array_push(v_a_3307_, v___x_3359_);
v_a_3306_ = v_tail_3311_;
v_a_3307_ = v___x_3360_;
goto _start;
}
}
}
}
}
else
{
lean_object* v___x_3308_; 
lean_dec_ref(v___x_3303_);
v___x_3308_ = lean_array_to_list(v_a_3307_);
return v___x_3308_;
}
}
}
LEAN_EXPORT lean_object* l_List_mapIdx_go___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__0___boxed(lean_object* v___x_3367_, lean_object* v___x_3368_, lean_object* v_a_3369_, lean_object* v_a_3370_, lean_object* v_a_3371_){
_start:
{
uint8_t v___x_43204__boxed_3372_; uint64_t v_a_43205__boxed_3373_; lean_object* v_res_3374_; 
v___x_43204__boxed_3372_ = lean_unbox(v___x_3368_);
v_a_43205__boxed_3373_ = lean_unbox_uint64(v_a_3369_);
lean_dec_ref(v_a_3369_);
v_res_3374_ = l_List_mapIdx_go___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__0(v___x_3367_, v___x_43204__boxed_3372_, v_a_43205__boxed_3373_, v_a_3370_, v_a_3371_);
return v_res_3374_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1(lean_object* v_fvarId_3379_, lean_object* v_kp_3380_, lean_object* v_goal_3381_, lean_object* v_toGoalState_3382_, lean_object* v_mvarId_3383_, lean_object* v___f_3384_, lean_object* v___y_3385_, lean_object* v___y_3386_, lean_object* v___y_3387_, lean_object* v___y_3388_, lean_object* v___y_3389_, lean_object* v___y_3390_, lean_object* v___y_3391_, lean_object* v___y_3392_, lean_object* v___y_3393_){
_start:
{
lean_object* v_goal_3396_; lean_object* v_toGoalState_3397_; lean_object* v_mvarId_3398_; lean_object* v___y_3399_; lean_object* v___y_3400_; lean_object* v___y_3401_; lean_object* v___y_3402_; lean_object* v___y_3403_; lean_object* v___y_3404_; lean_object* v___y_3405_; lean_object* v___y_3406_; lean_object* v___y_3407_; lean_object* v___y_3448_; uint8_t v___y_3449_; 
lean_inc(v_fvarId_3379_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_fvarId_3379_, v___y_3390_, v___y_3392_, v___y_3393_);
v___y_3448_ = _res.v0;
v___y_3449_ = _res.v1;
}
if (v___y_3449_ == 0)
{
lean_object* v___x_3450_; 
v___x_3450_ = lean_whnf(v___y_3448_, v___y_3390_, v___y_3391_, v___y_3392_, v___y_3393_);
if (lean_ptr_tag(v___x_3450_) == 0)
{
lean_object* v_a_3451_; lean_object* v___y_3453_; lean_object* v___y_3454_; lean_object* v___y_3455_; lean_object* v___y_3456_; lean_object* v___y_3457_; lean_object* v___y_3458_; lean_object* v___y_3459_; lean_object* v___y_3460_; lean_object* v___y_3461_; lean_object* v___y_3479_; uint8_t v___y_3480_; 
v_a_3451_ = lean_ctor_get(v___x_3450_, 0);
lean_inc(v_a_3451_);
lean_dec_ref_known(v___x_3450_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___redArg(v_a_3451_, v___y_3386_);
v___y_3479_ = _res.v0;
v___y_3480_ = _res.v1;
}
if (v___y_3480_ == 0)
{
uint8_t v___x_3481_; 
v___x_3481_ = lean_unbox(v___y_3479_);
lean_dec(v___y_3479_);
if (v___x_3481_ == 0)
{
lean_object* v___x_3482_; uint8_t v_tag_3483_; 
lean_dec(v_a_3451_);
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v___x_3482_ = lean_box(0);
v_tag_3483_ = 0;
struct lean_results_1 _res = {v___x_3482_, v_tag_3483_};
return _res;
}
else
{
lean_object* v___y_3484_; uint8_t v___y_3485_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_cheapCasesOnly___redArg(v___y_3386_);
v___y_3484_ = _res.v0;
v___y_3485_ = _res.v1;
}
if (v___y_3485_ == 0)
{
uint8_t v___x_3486_; 
v___x_3486_ = lean_unbox(v___y_3484_);
lean_dec(v___y_3484_);
if (v___x_3486_ == 0)
{
v___y_3453_ = v___y_3385_;
v___y_3454_ = v___y_3386_;
v___y_3455_ = v___y_3387_;
v___y_3456_ = v___y_3388_;
v___y_3457_ = v___y_3389_;
v___y_3458_ = v___y_3390_;
v___y_3459_ = v___y_3391_;
v___y_3460_ = v___y_3392_;
v___y_3461_ = v___y_3393_;
goto v___jp_3452_;
}
else
{
lean_object* v___y_3487_; uint8_t v___y_3488_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isCheapInductive(v_a_3451_, v___y_3392_, v___y_3393_);
v___y_3487_ = _res.v0;
v___y_3488_ = _res.v1;
}
if (v___y_3488_ == 0)
{
uint8_t v___x_3489_; 
v___x_3489_ = lean_unbox(v___y_3487_);
lean_dec(v___y_3487_);
if (v___x_3489_ == 0)
{
lean_object* v___x_3490_; uint8_t v_tag_3491_; 
lean_dec(v_a_3451_);
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v___x_3490_ = lean_box(0);
v_tag_3491_ = 0;
struct lean_results_1 _res = {v___x_3490_, v_tag_3491_};
return _res;
}
else
{
v___y_3453_ = v___y_3385_;
v___y_3454_ = v___y_3386_;
v___y_3455_ = v___y_3387_;
v___y_3456_ = v___y_3388_;
v___y_3457_ = v___y_3389_;
v___y_3458_ = v___y_3390_;
v___y_3459_ = v___y_3391_;
v___y_3460_ = v___y_3392_;
v___y_3461_ = v___y_3393_;
goto v___jp_3452_;
}
}
else
{
uint8_t v_tag_3492_; 
lean_dec(v_a_3451_);
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v_tag_3492_ = 1;
struct lean_results_1 _res = {v___y_3487_, v_tag_3492_};
return _res;
}
}
}
else
{
uint8_t v_tag_3493_; 
lean_dec(v_a_3451_);
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v_tag_3493_ = 1;
struct lean_results_1 _res = {v___y_3484_, v_tag_3493_};
return _res;
}
}
}
else
{
uint8_t v_tag_3494_; 
lean_dec(v_a_3451_);
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v_tag_3494_ = 1;
struct lean_results_1 _res = {v___y_3479_, v_tag_3494_};
return _res;
}
v___jp_3452_:
{
lean_object* v___x_3462_; 
v___x_3462_ = l_Lean_Expr_getAppFn(v_a_3451_);
if (lean_ptr_tag(v___x_3462_) == 4)
{
lean_object* v_declName_3463_; lean_object* v___y_3464_; uint8_t v___y_3465_; 
v_declName_3463_ = lean_ctor_get(v___x_3462_, 0);
lean_inc_n(v_declName_3463_, 2);
lean_dec_ref_known(v___x_3462_, 2);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_saveCases___redArg(v_declName_3463_, v___y_3455_);
v___y_3464_ = _res.v0;
v___y_3465_ = _res.v1;
}
if (v___y_3465_ == 0)
{
lean_object* v___y_3466_; uint8_t v___y_3467_; 
lean_dec(v___y_3464_);
{
struct lean_results_1 _res = l_Lean_Meta_isProp(v_a_3451_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_);
v___y_3466_ = _res.v0;
v___y_3467_ = _res.v1;
}
if (v___y_3467_ == 0)
{
uint8_t v___x_3468_; 
v___x_3468_ = l_Lean_Meta_Grind_isBuiltinEagerCases(v_declName_3463_);
lean_dec(v_declName_3463_);
if (v___x_3468_ == 0)
{
uint8_t v___x_3469_; 
v___x_3469_ = lean_unbox(v___y_3466_);
lean_dec(v___y_3466_);
if (v___x_3469_ == 0)
{
lean_dec_ref(v___f_3384_);
v_goal_3396_ = v_goal_3381_;
v_toGoalState_3397_ = v_toGoalState_3382_;
v_mvarId_3398_ = v_mvarId_3383_;
v___y_3399_ = v___y_3453_;
v___y_3400_ = v___y_3454_;
v___y_3401_ = v___y_3455_;
v___y_3402_ = v___y_3456_;
v___y_3403_ = v___y_3457_;
v___y_3404_ = v___y_3458_;
v___y_3405_ = v___y_3459_;
v___y_3406_ = v___y_3460_;
v___y_3407_ = v___y_3461_;
goto v___jp_3395_;
}
else
{
lean_object* v___y_3470_; uint8_t v___y_3471_; 
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_3383_, v___f_3384_, v___y_3453_, v___y_3454_, v___y_3455_, v___y_3456_, v___y_3457_, v___y_3458_, v___y_3459_, v___y_3460_, v___y_3461_);
v___y_3470_ = _res.v0;
v___y_3471_ = _res.v1;
}
if (v___y_3471_ == 0)
{
lean_object* v_toGoalState_3472_; lean_object* v_mvarId_3473_; 
v_toGoalState_3472_ = lean_ctor_get(v___y_3470_, 0);
lean_inc_ref(v_toGoalState_3472_);
v_mvarId_3473_ = lean_ctor_get(v___y_3470_, 1);
lean_inc(v_mvarId_3473_);
v_goal_3396_ = v___y_3470_;
v_toGoalState_3397_ = v_toGoalState_3472_;
v_mvarId_3398_ = v_mvarId_3473_;
v___y_3399_ = v___y_3453_;
v___y_3400_ = v___y_3454_;
v___y_3401_ = v___y_3455_;
v___y_3402_ = v___y_3456_;
v___y_3403_ = v___y_3457_;
v___y_3404_ = v___y_3458_;
v___y_3405_ = v___y_3459_;
v___y_3406_ = v___y_3460_;
v___y_3407_ = v___y_3461_;
goto v___jp_3395_;
}
else
{
uint8_t v_tag_3474_; 
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v_tag_3474_ = 1;
struct lean_results_1 _res = {v___y_3470_, v_tag_3474_};
return _res;
}
}
}
else
{
lean_dec(v___y_3466_);
lean_dec_ref(v___f_3384_);
v_goal_3396_ = v_goal_3381_;
v_toGoalState_3397_ = v_toGoalState_3382_;
v_mvarId_3398_ = v_mvarId_3383_;
v___y_3399_ = v___y_3453_;
v___y_3400_ = v___y_3454_;
v___y_3401_ = v___y_3455_;
v___y_3402_ = v___y_3456_;
v___y_3403_ = v___y_3457_;
v___y_3404_ = v___y_3458_;
v___y_3405_ = v___y_3459_;
v___y_3406_ = v___y_3460_;
v___y_3407_ = v___y_3461_;
goto v___jp_3395_;
}
}
else
{
uint8_t v_tag_3475_; 
lean_dec(v_declName_3463_);
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v_tag_3475_ = 1;
struct lean_results_1 _res = {v___y_3466_, v_tag_3475_};
return _res;
}
}
else
{
uint8_t v_tag_3476_; 
lean_dec(v_declName_3463_);
lean_dec(v_a_3451_);
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v_tag_3476_ = 1;
struct lean_results_1 _res = {v___y_3464_, v_tag_3476_};
return _res;
}
}
else
{
lean_object* v___x_3477_; uint8_t v_tag_3478_; 
lean_dec_ref(v___x_3462_);
lean_dec(v_a_3451_);
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v___x_3477_ = lean_box(0);
v_tag_3478_ = 0;
struct lean_results_1 _res = {v___x_3477_, v_tag_3478_};
return _res;
}
}
}
else
{
lean_object* v_a_3495_; uint8_t v_tag_3496_; 
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v_a_3495_ = lean_ctor_get(v___x_3450_, 0);
lean_inc(v_a_3495_);
lean_dec_ref_known(v___x_3450_, 1);
v_tag_3496_ = 1;
struct lean_results_1 _res = {v_a_3495_, v_tag_3496_};
return _res;
}
}
else
{
uint8_t v_tag_3497_; 
lean_dec_ref(v___f_3384_);
lean_dec(v_mvarId_3383_);
lean_dec_ref(v_toGoalState_3382_);
lean_dec_ref(v_goal_3381_);
lean_dec_ref(v_kp_3380_);
lean_dec(v_fvarId_3379_);
v_tag_3497_ = 1;
struct lean_results_1 _res = {v___y_3448_, v_tag_3497_};
return _res;
}
v___jp_3395_:
{
uint8_t v_inconsistent_3408_; 
v_inconsistent_3408_ = lean_ctor_get_uint8(v_toGoalState_3397_, sizeof(void*)*22 + 8);
if (v_inconsistent_3408_ == 0)
{
lean_object* v___x_3409_; lean_object* v___y_3410_; uint8_t v___y_3411_; 
lean_dec_ref(v_goal_3396_);
v___x_3409_ = l_Lean_mkFVar(v_fvarId_3379_);
lean_inc_ref(v___x_3409_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_cases(v_mvarId_3398_, v___x_3409_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3410_ = _res.v0;
v___y_3411_ = _res.v1;
}
if (v___y_3411_ == 0)
{
lean_object* v___y_3412_; uint8_t v___y_3413_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getAnchor(v___x_3409_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3412_ = _res.v0;
v___y_3413_ = _res.v1;
}
if (v___y_3413_ == 0)
{
lean_object* v___x_3414_; lean_object* v___x_3415_; uint64_t v___x_3416_; lean_object* v___x_3417_; lean_object* v___x_3418_; lean_object* v___y_3419_; uint8_t v___y_3420_; 
v___x_3414_ = lean_unsigned_to_nat(0u);
v___x_3415_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__0));
v___x_3416_ = lean_unbox_uint64(v___y_3412_);
lean_dec(v___y_3412_);
v___x_3417_ = l_List_mapIdx_go___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__0(v_toGoalState_3397_, v_inconsistent_3408_, v___x_3416_, v___y_3410_, v___x_3415_);
v___x_3418_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___closed__1));
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___redArg(v_kp_3380_, v___x_3417_, v___x_3418_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_);
v___y_3419_ = _res.v0;
v___y_3420_ = _res.v1;
}
lean_dec(v___x_3417_);
if (v___y_3420_ == 0)
{
lean_object* v_fst_3421_; lean_object* v_snd_3422_; lean_object* v___x_3423_; uint8_t v___x_3424_; 
v_fst_3421_ = lean_ctor_get(v___y_3419_, 0);
lean_inc(v_fst_3421_);
v_snd_3422_ = lean_ctor_get(v___y_3419_, 1);
lean_inc(v_snd_3422_);
lean_dec(v___y_3419_);
v___x_3423_ = lean_array_get_size(v_snd_3422_);
v___x_3424_ = lean_nat_dec_eq(v___x_3423_, v___x_3414_);
if (v___x_3424_ == 0)
{
lean_object* v___x_3425_; lean_object* v___x_3426_; lean_object* v___x_3427_; uint8_t v_tag_3428_; 
lean_dec(v_fst_3421_);
v___x_3425_ = lean_array_to_list(v_snd_3422_);
v___x_3426_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3426_, 0, v___x_3425_);
v___x_3427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3427_, 0, v___x_3426_);
v_tag_3428_ = 0;
struct lean_results_1 _res = {v___x_3427_, v_tag_3428_};
return _res;
}
else
{
lean_object* v___x_3429_; lean_object* v___x_3430_; lean_object* v___x_3431_; uint8_t v_tag_3432_; 
lean_dec(v_snd_3422_);
v___x_3429_ = lean_array_to_list(v_fst_3421_);
v___x_3430_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_3430_, 0, v___x_3429_);
v___x_3431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3431_, 0, v___x_3430_);
v_tag_3432_ = 0;
struct lean_results_1 _res = {v___x_3431_, v_tag_3432_};
return _res;
}
}
else
{
uint8_t v_tag_3433_; 
v_tag_3433_ = 1;
struct lean_results_1 _res = {v___y_3419_, v_tag_3433_};
return _res;
}
}
else
{
uint8_t v_tag_3434_; 
lean_dec(v___y_3410_);
lean_dec_ref(v_toGoalState_3397_);
lean_dec_ref(v_kp_3380_);
v_tag_3434_ = 1;
struct lean_results_1 _res = {v___y_3412_, v_tag_3434_};
return _res;
}
}
else
{
uint8_t v_tag_3435_; 
lean_dec_ref(v___x_3409_);
lean_dec_ref(v_toGoalState_3397_);
lean_dec_ref(v_kp_3380_);
v_tag_3435_ = 1;
struct lean_results_1 _res = {v___y_3410_, v_tag_3435_};
return _res;
}
}
else
{
lean_object* v___x_3436_; 
lean_dec(v_mvarId_3398_);
lean_dec_ref(v_toGoalState_3397_);
lean_dec(v_fvarId_3379_);
lean_inc(v___y_3407_);
lean_inc_ref(v___y_3406_);
lean_inc(v___y_3405_);
lean_inc_ref(v___y_3404_);
lean_inc(v___y_3403_);
lean_inc_ref(v___y_3402_);
lean_inc(v___y_3401_);
lean_inc_ref(v___y_3400_);
lean_inc(v___y_3399_);
v___x_3436_ = lean_apply_11(v_kp_3380_, v_goal_3396_, v___y_3399_, v___y_3400_, v___y_3401_, v___y_3402_, v___y_3403_, v___y_3404_, v___y_3405_, v___y_3406_, v___y_3407_, lean_box(0));
if (lean_ptr_tag(v___x_3436_) == 0)
{
lean_object* v_a_3437_; lean_object* v___x_3439_; uint8_t v_isShared_3440_; uint8_t v_isSharedCheck_3445_; 
v_a_3437_ = lean_ctor_get(v___x_3436_, 0);
v_isSharedCheck_3445_ = !lean_is_exclusive(v___x_3436_);
if (v_isSharedCheck_3445_ == 0)
{
v___x_3439_ = v___x_3436_;
v_isShared_3440_ = v_isSharedCheck_3445_;
goto v_resetjp_3438_;
}
else
{
lean_inc(v_a_3437_);
lean_dec(v___x_3436_);
v___x_3439_ = lean_box(0);
v_isShared_3440_ = v_isSharedCheck_3445_;
goto v_resetjp_3438_;
}
v_resetjp_3438_:
{
lean_object* v___x_3442_; 
if (v_isShared_3440_ == 0)
{
lean_ctor_set_tag(v___x_3439_, 1);
v___x_3442_ = v___x_3439_;
goto v_reusejp_3441_;
}
else
{
lean_object* v_reuseFailAlloc_3444_; 
v_reuseFailAlloc_3444_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_3444_, 0, v_a_3437_);
v___x_3442_ = v_reuseFailAlloc_3444_;
goto v_reusejp_3441_;
}
v_reusejp_3441_:
{
uint8_t v_tag_3443_; 
v_tag_3443_ = 0;
struct lean_results_1 _res = {v___x_3442_, v_tag_3443_};
return _res;
}
}
}
else
{
lean_object* v_a_3446_; uint8_t v_tag_3447_; 
v_a_3446_ = lean_ctor_get(v___x_3436_, 0);
lean_inc(v_a_3446_);
lean_dec_ref_known(v___x_3436_, 1);
v_tag_3447_ = 1;
struct lean_results_1 _res = {v_a_3446_, v_tag_3447_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___boxed(lean_object* v_fvarId_3498_, lean_object* v_kp_3499_, lean_object* v_goal_3500_, lean_object* v_toGoalState_3501_, lean_object* v_mvarId_3502_, lean_object* v___f_3503_, lean_object* v___y_3504_, lean_object* v___y_3505_, lean_object* v___y_3506_, lean_object* v___y_3507_, lean_object* v___y_3508_, lean_object* v___y_3509_, lean_object* v___y_3510_, lean_object* v___y_3511_, lean_object* v___y_3512_, lean_object* v___y_3513_){
_start:
{
lean_object* v_res_3514_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1(v_fvarId_3498_, v_kp_3499_, v_goal_3500_, v_toGoalState_3501_, v_mvarId_3502_, v___f_3503_, v___y_3504_, v___y_3505_, v___y_3506_, v___y_3507_, v___y_3508_, v___y_3509_, v___y_3510_, v___y_3511_, v___y_3512_);
v_res_3514_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3514_, 0, _res.v0);
}
lean_dec(v___y_3512_);
lean_dec_ref(v___y_3511_);
lean_dec(v___y_3510_);
lean_dec_ref(v___y_3509_);
lean_dec(v___y_3508_);
lean_dec_ref(v___y_3507_);
lean_dec(v___y_3506_);
lean_dec_ref(v___y_3505_);
lean_dec(v___y_3504_);
return v_res_3514_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f(lean_object* v_goal_3515_, lean_object* v_fvarId_3516_, lean_object* v_generation_3517_, lean_object* v_kp_3518_, lean_object* v_a_3519_, lean_object* v_a_3520_, lean_object* v_a_3521_, lean_object* v_a_3522_, lean_object* v_a_3523_, lean_object* v_a_3524_, lean_object* v_a_3525_, lean_object* v_a_3526_, lean_object* v_a_3527_){
_start:
{
lean_object* v_toGoalState_3529_; lean_object* v_mvarId_3530_; lean_object* v___f_3531_; lean_object* v___f_3532_; 
v_toGoalState_3529_ = lean_ctor_get(v_goal_3515_, 0);
lean_inc_ref(v_toGoalState_3529_);
v_mvarId_3530_ = lean_ctor_get(v_goal_3515_, 1);
lean_inc_n(v_mvarId_3530_, 2);
lean_inc(v_fvarId_3516_);
lean_inc_ref(v_goal_3515_);
v___f_3531_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__0___boxed), 13, 3);
lean_closure_set(v___f_3531_, 0, v_goal_3515_);
lean_closure_set(v___f_3531_, 1, v_fvarId_3516_);
lean_closure_set(v___f_3531_, 2, v_generation_3517_);
v___f_3532_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___lam__1___boxed), 16, 6);
lean_closure_set(v___f_3532_, 0, v_fvarId_3516_);
lean_closure_set(v___f_3532_, 1, v_kp_3518_);
lean_closure_set(v___f_3532_, 2, v_goal_3515_);
lean_closure_set(v___f_3532_, 3, v_toGoalState_3529_);
lean_closure_set(v___f_3532_, 4, v_mvarId_3530_);
lean_closure_set(v___f_3532_, 5, v___f_3531_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_3530_, v___f_3532_, v_a_3519_, v_a_3520_, v_a_3521_, v_a_3522_, v_a_3523_, v_a_3524_, v_a_3525_, v_a_3526_, v_a_3527_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f___boxed(lean_object* v_goal_3535_, lean_object* v_fvarId_3536_, lean_object* v_generation_3537_, lean_object* v_kp_3538_, lean_object* v_a_3539_, lean_object* v_a_3540_, lean_object* v_a_3541_, lean_object* v_a_3542_, lean_object* v_a_3543_, lean_object* v_a_3544_, lean_object* v_a_3545_, lean_object* v_a_3546_, lean_object* v_a_3547_, lean_object* v_a_3548_){
_start:
{
lean_object* v_res_3549_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f(v_goal_3535_, v_fvarId_3536_, v_generation_3537_, v_kp_3538_, v_a_3539_, v_a_3540_, v_a_3541_, v_a_3542_, v_a_3543_, v_a_3544_, v_a_3545_, v_a_3546_, v_a_3547_);
v_res_3549_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3549_, 0, _res.v0);
}
lean_dec(v_a_3547_);
lean_dec_ref(v_a_3546_);
lean_dec(v_a_3545_);
lean_dec_ref(v_a_3544_);
lean_dec(v_a_3543_);
lean_dec_ref(v_a_3542_);
lean_dec(v_a_3541_);
lean_dec_ref(v_a_3540_);
lean_dec(v_a_3539_);
return v_res_3549_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1(lean_object* v_kp_3550_, lean_object* v_as_3551_, lean_object* v_as_x27_3552_, lean_object* v_b_3553_, lean_object* v_a_3554_, lean_object* v___y_3555_, lean_object* v___y_3556_, lean_object* v___y_3557_, lean_object* v___y_3558_, lean_object* v___y_3559_, lean_object* v___y_3560_, lean_object* v___y_3561_, lean_object* v___y_3562_, lean_object* v___y_3563_){
_start:
{
return l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___redArg(v_kp_3550_, v_as_x27_3552_, v_b_3553_, v___y_3555_, v___y_3556_, v___y_3557_, v___y_3558_, v___y_3559_, v___y_3560_, v___y_3561_, v___y_3562_, v___y_3563_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1___boxed(lean_object* v_kp_3567_, lean_object* v_as_3568_, lean_object* v_as_x27_3569_, lean_object* v_b_3570_, lean_object* v_a_3571_, lean_object* v___y_3572_, lean_object* v___y_3573_, lean_object* v___y_3574_, lean_object* v___y_3575_, lean_object* v___y_3576_, lean_object* v___y_3577_, lean_object* v___y_3578_, lean_object* v___y_3579_, lean_object* v___y_3580_, lean_object* v___y_3581_){
_start:
{
lean_object* v_res_3582_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f_spec__1(v_kp_3567_, v_as_3568_, v_as_x27_3569_, v_b_3570_, v_a_3571_, v___y_3572_, v___y_3573_, v___y_3574_, v___y_3575_, v___y_3576_, v___y_3577_, v___y_3578_, v___y_3579_, v___y_3580_);
v_res_3582_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3582_, 0, _res.v0);
}
lean_dec(v___y_3580_);
lean_dec_ref(v___y_3579_);
lean_dec(v___y_3578_);
lean_dec_ref(v___y_3577_);
lean_dec(v___y_3576_);
lean_dec_ref(v___y_3575_);
lean_dec(v___y_3574_);
lean_dec_ref(v___y_3573_);
lean_dec(v___y_3572_);
lean_dec(v_as_x27_3569_);
lean_dec(v_as_3568_);
return v_res_3582_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intro___lam__0(lean_object* v_a_3583_, lean_object* v_a_3584_, lean_object* v___x_3585_, lean_object* v___y_3586_, lean_object* v___y_3587_, lean_object* v___y_3588_, lean_object* v___y_3589_, lean_object* v___y_3590_, lean_object* v___y_3591_, lean_object* v___y_3592_, lean_object* v___y_3593_, lean_object* v___y_3594_){
_start:
{
lean_object* v___x_3596_; lean_object* v___y_3597_; uint8_t v___y_3598_; 
v___x_3596_ = lean_st_mk_ref(v_a_3583_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_checkIrrelevant_x3f(v_a_3584_, v___x_3585_, v___x_3596_, v___y_3586_, v___y_3587_, v___y_3588_, v___y_3589_, v___y_3590_, v___y_3591_, v___y_3592_, v___y_3593_, v___y_3594_);
v___y_3597_ = _res.v0;
v___y_3598_ = _res.v1;
}
if (v___y_3598_ == 0)
{
lean_object* v___x_3599_; lean_object* v___x_3600_; uint8_t v_tag_3601_; 
v___x_3599_ = lean_st_ref_get(v___x_3596_);
lean_dec(v___x_3596_);
v___x_3600_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3600_, 0, v___y_3597_);
lean_ctor_set(v___x_3600_, 1, v___x_3599_);
v_tag_3601_ = 0;
struct lean_results_1 _res = {v___x_3600_, v_tag_3601_};
return _res;
}
else
{
uint8_t v_tag_3602_; 
lean_dec(v___x_3596_);
v_tag_3602_ = 1;
struct lean_results_1 _res = {v___y_3597_, v_tag_3602_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intro___lam__0___boxed(lean_object* v_a_3603_, lean_object* v_a_3604_, lean_object* v___x_3605_, lean_object* v___y_3606_, lean_object* v___y_3607_, lean_object* v___y_3608_, lean_object* v___y_3609_, lean_object* v___y_3610_, lean_object* v___y_3611_, lean_object* v___y_3612_, lean_object* v___y_3613_, lean_object* v___y_3614_, lean_object* v___y_3615_){
_start:
{
lean_object* v_res_3616_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_intro___lam__0(v_a_3603_, v_a_3604_, v___x_3605_, v___y_3606_, v___y_3607_, v___y_3608_, v___y_3609_, v___y_3610_, v___y_3611_, v___y_3612_, v___y_3613_, v___y_3614_);
v_res_3616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3616_, 0, _res.v0);
}
lean_dec(v___y_3614_);
lean_dec_ref(v___y_3613_);
lean_dec(v___y_3612_);
lean_dec_ref(v___y_3611_);
lean_dec(v___y_3610_);
lean_dec_ref(v___y_3609_);
lean_dec(v___y_3608_);
lean_dec_ref(v___y_3607_);
lean_dec(v___y_3606_);
return v_res_3616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intro___lam__1(lean_object* v_goal_3617_, lean_object* v_fvarId_3618_, lean_object* v_generation_3619_, lean_object* v___y_3620_, lean_object* v___y_3621_, lean_object* v___y_3622_, lean_object* v___y_3623_, lean_object* v___y_3624_, lean_object* v___y_3625_, lean_object* v___y_3626_, lean_object* v___y_3627_, lean_object* v___y_3628_){
_start:
{
lean_object* v___x_3630_; lean_object* v___y_3631_; uint8_t v___y_3632_; 
v___x_3630_ = lean_st_mk_ref(v_goal_3617_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_addHypothesis(v_fvarId_3618_, v_generation_3619_, v___x_3630_, v___y_3620_, v___y_3621_, v___y_3622_, v___y_3623_, v___y_3624_, v___y_3625_, v___y_3626_, v___y_3627_, v___y_3628_);
v___y_3631_ = _res.v0;
v___y_3632_ = _res.v1;
}
if (v___y_3632_ == 0)
{
lean_object* v___x_3633_; lean_object* v___x_3634_; uint8_t v_tag_3635_; 
lean_dec(v___y_3631_);
v___x_3633_ = lean_st_ref_get(v___x_3630_);
v___x_3634_ = lean_st_ref_get(v___x_3630_);
lean_dec(v___x_3630_);
lean_dec(v___x_3634_);
v_tag_3635_ = 0;
struct lean_results_1 _res = {v___x_3633_, v_tag_3635_};
return _res;
}
else
{
uint8_t v_tag_3636_; 
lean_dec(v___x_3630_);
v_tag_3636_ = 1;
struct lean_results_1 _res = {v___y_3631_, v_tag_3636_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intro___lam__1___boxed(lean_object* v_goal_3637_, lean_object* v_fvarId_3638_, lean_object* v_generation_3639_, lean_object* v___y_3640_, lean_object* v___y_3641_, lean_object* v___y_3642_, lean_object* v___y_3643_, lean_object* v___y_3644_, lean_object* v___y_3645_, lean_object* v___y_3646_, lean_object* v___y_3647_, lean_object* v___y_3648_, lean_object* v___y_3649_){
_start:
{
lean_object* v_res_3650_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_intro___lam__1(v_goal_3637_, v_fvarId_3638_, v_generation_3639_, v___y_3640_, v___y_3641_, v___y_3642_, v___y_3643_, v___y_3644_, v___y_3645_, v___y_3646_, v___y_3647_, v___y_3648_);
v_res_3650_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3650_, 0, _res.v0);
}
lean_dec(v___y_3648_);
lean_dec_ref(v___y_3647_);
lean_dec(v___y_3646_);
lean_dec_ref(v___y_3645_);
lean_dec(v___y_3644_);
lean_dec_ref(v___y_3643_);
lean_dec(v___y_3642_);
lean_dec_ref(v___y_3641_);
lean_dec(v___y_3640_);
return v_res_3650_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intro(lean_object* v_generation_3653_, lean_object* v_goal_3654_, lean_object* v_kna_3655_, lean_object* v_kp_3656_, lean_object* v_a_3657_, lean_object* v_a_3658_, lean_object* v_a_3659_, lean_object* v_a_3660_, lean_object* v_a_3661_, lean_object* v_a_3662_, lean_object* v_a_3663_, lean_object* v_a_3664_, lean_object* v_a_3665_){
_start:
{
lean_object* v_goal_3668_; lean_object* v___y_3669_; lean_object* v___y_3670_; lean_object* v___y_3671_; lean_object* v___y_3672_; lean_object* v___y_3673_; lean_object* v___y_3674_; lean_object* v___y_3675_; lean_object* v___y_3676_; lean_object* v___y_3677_; lean_object* v_toGoalState_3702_; uint8_t v_inconsistent_3703_; 
v_toGoalState_3702_ = lean_ctor_get(v_goal_3654_, 0);
v_inconsistent_3703_ = lean_ctor_get_uint8(v_toGoalState_3702_, sizeof(void*)*22 + 8);
if (v_inconsistent_3703_ == 0)
{
lean_object* v_mvarId_3704_; lean_object* v___y_3705_; uint8_t v___y_3706_; 
v_mvarId_3704_ = lean_ctor_get(v_goal_3654_, 1);
lean_inc(v_mvarId_3704_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3704_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3705_ = _res.v0;
v___y_3706_ = _res.v1;
}
if (v___y_3706_ == 0)
{
uint8_t v___x_3707_; 
v___x_3707_ = l_Lean_Expr_isFalse(v___y_3705_);
lean_dec(v___y_3705_);
if (v___x_3707_ == 0)
{
lean_object* v___y_3708_; uint8_t v___y_3709_; 
lean_dec_ref(v_kna_3655_);
lean_inc(v_generation_3653_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext(v_goal_3654_, v_generation_3653_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3708_ = _res.v0;
v___y_3709_ = _res.v1;
}
if (v___y_3709_ == 0)
{
switch(lean_obj_tag(v___y_3708_))
{
case 0:
{
lean_object* v_goal_3710_; lean_object* v___y_3711_; uint8_t v___y_3712_; 
lean_dec(v_generation_3653_);
v_goal_3710_ = lean_ctor_get(v___y_3708_, 0);
lean_inc_ref(v_goal_3710_);
lean_dec_ref_known(v___y_3708_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_exfalsoIfNotProp(v_goal_3710_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3711_ = _res.v0;
v___y_3712_ = _res.v1;
}
if (v___y_3712_ == 0)
{
lean_object* v_mvarId_3713_; lean_object* v___y_3714_; uint8_t v___y_3715_; 
v_mvarId_3713_ = lean_ctor_get(v___y_3711_, 1);
lean_inc_n(v_mvarId_3713_, 2);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3713_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3714_ = _res.v0;
v___y_3715_ = _res.v1;
}
if (v___y_3715_ == 0)
{
lean_object* v___x_3716_; lean_object* v___f_3717_; lean_object* v___y_3718_; uint8_t v___y_3719_; 
v___x_3716_ = lean_unsigned_to_nat(0u);
v___f_3717_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_intro___lam__0___boxed), 13, 3);
lean_closure_set(v___f_3717_, 0, v___y_3711_);
lean_closure_set(v___f_3717_, 1, v___y_3714_);
lean_closure_set(v___f_3717_, 2, v___x_3716_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_3713_, v___f_3717_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3718_ = _res.v0;
v___y_3719_ = _res.v1;
}
if (v___y_3719_ == 0)
{
lean_object* v_fst_3720_; 
v_fst_3720_ = lean_ctor_get(v___y_3718_, 0);
if (!lean_is_scalar(v_fst_3720_))
{
lean_object* v_snd_3725_; 
v_snd_3725_ = lean_ctor_get(v___y_3718_, 1);
lean_inc(v_snd_3725_);
lean_dec(v___y_3718_);
v_goal_3668_ = v_snd_3725_;
v___y_3669_ = v_a_3657_;
v___y_3670_ = v_a_3658_;
v___y_3671_ = v_a_3659_;
v___y_3672_ = v_a_3660_;
v___y_3673_ = v_a_3661_;
v___y_3674_ = v_a_3662_;
v___y_3675_ = v_a_3663_;
v___y_3676_ = v_a_3664_;
v___y_3677_ = v_a_3665_;
goto v___jp_3667_;
}
else
{
lean_object* v_snd_3721_; lean_object* v___y_3722_; uint8_t v___y_3723_; 
v_snd_3721_ = lean_ctor_get(v___y_3718_, 1);
lean_inc(v_snd_3721_);
lean_dec(v___y_3718_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_simpTarget(v_snd_3721_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3722_ = _res.v0;
v___y_3723_ = _res.v1;
}
if (v___y_3723_ == 0)
{
v_goal_3668_ = v___y_3722_;
v___y_3669_ = v_a_3657_;
v___y_3670_ = v_a_3658_;
v___y_3671_ = v_a_3659_;
v___y_3672_ = v_a_3660_;
v___y_3673_ = v_a_3661_;
v___y_3674_ = v_a_3662_;
v___y_3675_ = v_a_3663_;
v___y_3676_ = v_a_3664_;
v___y_3677_ = v_a_3665_;
goto v___jp_3667_;
}
else
{
uint8_t v_tag_3724_; 
lean_dec_ref(v_kp_3656_);
v_tag_3724_ = 1;
struct lean_results_1 _res = {v___y_3722_, v_tag_3724_};
return _res;
}
}
}
else
{
uint8_t v_tag_3726_; 
lean_dec_ref(v_kp_3656_);
v_tag_3726_ = 1;
struct lean_results_1 _res = {v___y_3718_, v_tag_3726_};
return _res;
}
}
else
{
uint8_t v_tag_3727_; 
lean_dec(v_mvarId_3713_);
lean_dec(v___y_3711_);
lean_dec_ref(v_kp_3656_);
v_tag_3727_ = 1;
struct lean_results_1 _res = {v___y_3714_, v_tag_3727_};
return _res;
}
}
else
{
uint8_t v_tag_3728_; 
lean_dec_ref(v_kp_3656_);
v_tag_3728_ = 1;
struct lean_results_1 _res = {v___y_3711_, v_tag_3728_};
return _res;
}
}
case 1:
{
lean_object* v_fvarId_3729_; lean_object* v_goal_3730_; lean_object* v___f_3731_; lean_object* v___y_3732_; uint8_t v___y_3733_; 
v_fvarId_3729_ = lean_ctor_get(v___y_3708_, 0);
lean_inc_n(v_fvarId_3729_, 3);
v_goal_3730_ = lean_ctor_get(v___y_3708_, 1);
lean_inc_ref_n(v_goal_3730_, 3);
lean_dec_ref_known(v___y_3708_, 2);
lean_inc(v_generation_3653_);
v___f_3731_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_intro___lam__1___boxed), 13, 3);
lean_closure_set(v___f_3731_, 0, v_goal_3730_);
lean_closure_set(v___f_3731_, 1, v_fvarId_3729_);
lean_closure_set(v___f_3731_, 2, v_generation_3653_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_applyInjection_x3f(v_goal_3730_, v_fvarId_3729_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3732_ = _res.v0;
v___y_3733_ = _res.v1;
}
if (v___y_3733_ == 0)
{
if (lean_obj_tag(v___y_3732_) == 1)
{
lean_object* v_val_3734_; lean_object* v___x_3735_; 
lean_dec_ref(v___f_3731_);
lean_dec_ref(v_goal_3730_);
lean_dec(v_fvarId_3729_);
lean_dec(v_generation_3653_);
v_val_3734_ = lean_ctor_get(v___y_3732_, 0);
lean_inc(v_val_3734_);
lean_dec_ref_known(v___y_3732_, 1);
lean_inc(v_a_3665_);
lean_inc_ref(v_a_3664_);
lean_inc(v_a_3663_);
lean_inc_ref(v_a_3662_);
lean_inc(v_a_3661_);
lean_inc_ref(v_a_3660_);
lean_inc(v_a_3659_);
lean_inc_ref(v_a_3658_);
lean_inc(v_a_3657_);
v___x_3735_ = lean_apply_11(v_kp_3656_, v_val_3734_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3735_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3735_);
lean_dec_ref(v___x_3735_);
return _res;
}
else
{
lean_object* v___y_3736_; uint8_t v___y_3737_; 
lean_dec(v___y_3732_);
lean_inc_ref(v_kp_3656_);
lean_inc_ref(v_goal_3730_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f(v_goal_3730_, v_fvarId_3729_, v_generation_3653_, v_kp_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3736_ = _res.v0;
v___y_3737_ = _res.v1;
}
if (v___y_3737_ == 0)
{
if (lean_obj_tag(v___y_3736_) == 1)
{
lean_object* v_val_3738_; uint8_t v_tag_3739_; 
lean_dec_ref(v___f_3731_);
lean_dec_ref(v_goal_3730_);
lean_dec_ref(v_kp_3656_);
v_val_3738_ = lean_ctor_get(v___y_3736_, 0);
lean_inc(v_val_3738_);
lean_dec_ref_known(v___y_3736_, 1);
v_tag_3739_ = 0;
struct lean_results_1 _res = {v_val_3738_, v_tag_3739_};
return _res;
}
else
{
lean_object* v_mvarId_3740_; lean_object* v___y_3741_; uint8_t v___y_3742_; 
lean_dec(v___y_3736_);
v_mvarId_3740_ = lean_ctor_get(v_goal_3730_, 1);
lean_inc(v_mvarId_3740_);
lean_dec_ref(v_goal_3730_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_3740_, v___f_3731_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3741_ = _res.v0;
v___y_3742_ = _res.v1;
}
if (v___y_3742_ == 0)
{
lean_object* v___x_3743_; 
lean_inc(v_a_3665_);
lean_inc_ref(v_a_3664_);
lean_inc(v_a_3663_);
lean_inc_ref(v_a_3662_);
lean_inc(v_a_3661_);
lean_inc_ref(v_a_3660_);
lean_inc(v_a_3659_);
lean_inc_ref(v_a_3658_);
lean_inc(v_a_3657_);
v___x_3743_ = lean_apply_11(v_kp_3656_, v___y_3741_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3743_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3743_);
lean_dec_ref(v___x_3743_);
return _res;
}
else
{
uint8_t v_tag_3744_; 
lean_dec_ref(v_kp_3656_);
v_tag_3744_ = 1;
struct lean_results_1 _res = {v___y_3741_, v_tag_3744_};
return _res;
}
}
}
else
{
uint8_t v_tag_3745_; 
lean_dec_ref(v___f_3731_);
lean_dec_ref(v_goal_3730_);
lean_dec_ref(v_kp_3656_);
v_tag_3745_ = 1;
struct lean_results_1 _res = {v___y_3736_, v_tag_3745_};
return _res;
}
}
}
else
{
uint8_t v_tag_3746_; 
lean_dec_ref(v___f_3731_);
lean_dec_ref(v_goal_3730_);
lean_dec(v_fvarId_3729_);
lean_dec_ref(v_kp_3656_);
lean_dec(v_generation_3653_);
v_tag_3746_ = 1;
struct lean_results_1 _res = {v___y_3732_, v_tag_3746_};
return _res;
}
}
case 2:
{
lean_object* v_goal_3747_; lean_object* v___x_3748_; 
lean_dec(v_generation_3653_);
v_goal_3747_ = lean_ctor_get(v___y_3708_, 0);
lean_inc_ref(v_goal_3747_);
lean_dec_ref_known(v___y_3708_, 1);
lean_inc(v_a_3665_);
lean_inc_ref(v_a_3664_);
lean_inc(v_a_3663_);
lean_inc_ref(v_a_3662_);
lean_inc(v_a_3661_);
lean_inc_ref(v_a_3660_);
lean_inc(v_a_3659_);
lean_inc_ref(v_a_3658_);
lean_inc(v_a_3657_);
v___x_3748_ = lean_apply_11(v_kp_3656_, v_goal_3747_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3748_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3748_);
lean_dec_ref(v___x_3748_);
return _res;
}
case 3:
{
lean_object* v_fvarId_3749_; lean_object* v_goal_3750_; lean_object* v___y_3751_; uint8_t v___y_3752_; 
v_fvarId_3749_ = lean_ctor_get(v___y_3708_, 0);
lean_inc(v_fvarId_3749_);
v_goal_3750_ = lean_ctor_get(v___y_3708_, 1);
lean_inc_ref_n(v_goal_3750_, 2);
lean_dec_ref_known(v___y_3708_, 2);
lean_inc_ref(v_kp_3656_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_applyCases_x3f(v_goal_3750_, v_fvarId_3749_, v_generation_3653_, v_kp_3656_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_);
v___y_3751_ = _res.v0;
v___y_3752_ = _res.v1;
}
if (v___y_3752_ == 0)
{
if (lean_obj_tag(v___y_3751_) == 1)
{
lean_object* v_val_3753_; uint8_t v_tag_3754_; 
lean_dec_ref(v_goal_3750_);
lean_dec_ref(v_kp_3656_);
v_val_3753_ = lean_ctor_get(v___y_3751_, 0);
lean_inc(v_val_3753_);
lean_dec_ref_known(v___y_3751_, 1);
v_tag_3754_ = 0;
struct lean_results_1 _res = {v_val_3753_, v_tag_3754_};
return _res;
}
else
{
lean_object* v___x_3755_; 
lean_dec(v___y_3751_);
lean_inc(v_a_3665_);
lean_inc_ref(v_a_3664_);
lean_inc(v_a_3663_);
lean_inc_ref(v_a_3662_);
lean_inc(v_a_3661_);
lean_inc_ref(v_a_3660_);
lean_inc(v_a_3659_);
lean_inc_ref(v_a_3658_);
lean_inc(v_a_3657_);
v___x_3755_ = lean_apply_11(v_kp_3656_, v_goal_3750_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3755_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3755_);
lean_dec_ref(v___x_3755_);
return _res;
}
}
else
{
uint8_t v_tag_3756_; 
lean_dec_ref(v_goal_3750_);
lean_dec_ref(v_kp_3656_);
v_tag_3756_ = 1;
struct lean_results_1 _res = {v___y_3751_, v_tag_3756_};
return _res;
}
}
default: LEAN_UNREACHABLE();
}
}
else
{
uint8_t v_tag_3757_; 
lean_dec_ref(v_kp_3656_);
lean_dec(v_generation_3653_);
v_tag_3757_ = 1;
struct lean_results_1 _res = {v___y_3708_, v_tag_3757_};
return _res;
}
}
else
{
lean_object* v___x_3758_; 
lean_dec_ref(v_kp_3656_);
lean_dec(v_generation_3653_);
lean_inc(v_a_3665_);
lean_inc_ref(v_a_3664_);
lean_inc(v_a_3663_);
lean_inc_ref(v_a_3662_);
lean_inc(v_a_3661_);
lean_inc_ref(v_a_3660_);
lean_inc(v_a_3659_);
lean_inc_ref(v_a_3658_);
lean_inc(v_a_3657_);
v___x_3758_ = lean_apply_11(v_kna_3655_, v_goal_3654_, v_a_3657_, v_a_3658_, v_a_3659_, v_a_3660_, v_a_3661_, v_a_3662_, v_a_3663_, v_a_3664_, v_a_3665_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3758_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3758_);
lean_dec_ref(v___x_3758_);
return _res;
}
}
else
{
uint8_t v_tag_3759_; 
lean_dec_ref(v_kp_3656_);
lean_dec_ref(v_kna_3655_);
lean_dec_ref(v_goal_3654_);
lean_dec(v_generation_3653_);
v_tag_3759_ = 1;
struct lean_results_1 _res = {v___y_3705_, v_tag_3759_};
return _res;
}
}
else
{
lean_object* v___x_3760_; uint8_t v_tag_3761_; 
lean_dec_ref(v_kp_3656_);
lean_dec_ref(v_kna_3655_);
lean_dec_ref(v_goal_3654_);
lean_dec(v_generation_3653_);
v___x_3760_ = ((lean_object*)(l_Lean_Meta_Grind_Action_intro___closed__0));
v_tag_3761_ = 0;
struct lean_results_1 _res = {v___x_3760_, v_tag_3761_};
return _res;
}
v___jp_3667_:
{
lean_object* v_toGoalState_3678_; lean_object* v_mvarId_3679_; lean_object* v___y_3680_; uint8_t v___y_3681_; 
v_toGoalState_3678_ = lean_ctor_get(v_goal_3668_, 0);
v_mvarId_3679_ = lean_ctor_get(v_goal_3668_, 1);
lean_inc(v_mvarId_3679_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_mvarId_3679_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_);
v___y_3680_ = _res.v0;
v___y_3681_ = _res.v1;
}
if (v___y_3681_ == 0)
{
uint8_t v___x_3682_; 
v___x_3682_ = l_Lean_Expr_isForall(v___y_3680_);
if (v___x_3682_ == 0)
{
uint8_t v___x_3683_; 
v___x_3683_ = l_Lean_Expr_isLet(v___y_3680_);
lean_dec(v___y_3680_);
if (v___x_3683_ == 0)
{
lean_object* v___y_3684_; uint8_t v___y_3685_; 
lean_inc(v_mvarId_3679_);
{
struct lean_results_1 _res = l_Lean_MVarId_byContra_x3f(v_mvarId_3679_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_);
v___y_3684_ = _res.v0;
v___y_3685_ = _res.v1;
}
if (v___y_3685_ == 0)
{
if (lean_obj_tag(v___y_3684_) == 1)
{
lean_object* v___x_3687_; uint8_t v_isShared_3688_; uint8_t v_isSharedCheck_3694_; 
lean_inc_ref(v_toGoalState_3678_);
v_isSharedCheck_3694_ = !lean_is_exclusive(v_goal_3668_);
if (v_isSharedCheck_3694_ == 0)
{
lean_object* v_unused_3695_; lean_object* v_unused_3696_; 
v_unused_3695_ = lean_ctor_get(v_goal_3668_, 1);
lean_dec(v_unused_3695_);
v_unused_3696_ = lean_ctor_get(v_goal_3668_, 0);
lean_dec(v_unused_3696_);
v___x_3687_ = v_goal_3668_;
v_isShared_3688_ = v_isSharedCheck_3694_;
goto v_resetjp_3686_;
}
else
{
lean_dec(v_goal_3668_);
v___x_3687_ = lean_box(0);
v_isShared_3688_ = v_isSharedCheck_3694_;
goto v_resetjp_3686_;
}
v_resetjp_3686_:
{
lean_object* v_val_3689_; lean_object* v___x_3691_; 
v_val_3689_ = lean_ctor_get(v___y_3684_, 0);
lean_inc(v_val_3689_);
lean_dec_ref_known(v___y_3684_, 1);
if (v_isShared_3688_ == 0)
{
lean_ctor_set(v___x_3687_, 1, v_val_3689_);
v___x_3691_ = v___x_3687_;
goto v_reusejp_3690_;
}
else
{
lean_object* v_reuseFailAlloc_3693_; 
v_reuseFailAlloc_3693_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3693_, 0, v_toGoalState_3678_);
lean_ctor_set(v_reuseFailAlloc_3693_, 1, v_val_3689_);
v___x_3691_ = v_reuseFailAlloc_3693_;
goto v_reusejp_3690_;
}
v_reusejp_3690_:
{
lean_object* v___x_3692_; 
lean_inc(v___y_3677_);
lean_inc_ref(v___y_3676_);
lean_inc(v___y_3675_);
lean_inc_ref(v___y_3674_);
lean_inc(v___y_3673_);
lean_inc_ref(v___y_3672_);
lean_inc(v___y_3671_);
lean_inc_ref(v___y_3670_);
lean_inc(v___y_3669_);
v___x_3692_ = lean_apply_11(v_kp_3656_, v___x_3691_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3692_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3692_);
lean_dec_ref(v___x_3692_);
return _res;
}
}
}
else
{
lean_object* v___x_3697_; 
lean_dec(v___y_3684_);
lean_inc(v___y_3677_);
lean_inc_ref(v___y_3676_);
lean_inc(v___y_3675_);
lean_inc_ref(v___y_3674_);
lean_inc(v___y_3673_);
lean_inc_ref(v___y_3672_);
lean_inc(v___y_3671_);
lean_inc_ref(v___y_3670_);
lean_inc(v___y_3669_);
v___x_3697_ = lean_apply_11(v_kp_3656_, v_goal_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3697_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3697_);
lean_dec_ref(v___x_3697_);
return _res;
}
}
else
{
uint8_t v_tag_3698_; 
lean_dec_ref(v_goal_3668_);
lean_dec_ref(v_kp_3656_);
v_tag_3698_ = 1;
struct lean_results_1 _res = {v___y_3684_, v_tag_3698_};
return _res;
}
}
else
{
lean_object* v___x_3699_; 
lean_inc(v___y_3677_);
lean_inc_ref(v___y_3676_);
lean_inc(v___y_3675_);
lean_inc_ref(v___y_3674_);
lean_inc(v___y_3673_);
lean_inc_ref(v___y_3672_);
lean_inc(v___y_3671_);
lean_inc_ref(v___y_3670_);
lean_inc(v___y_3669_);
v___x_3699_ = lean_apply_11(v_kp_3656_, v_goal_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3699_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3699_);
lean_dec_ref(v___x_3699_);
return _res;
}
}
else
{
lean_object* v___x_3700_; 
lean_dec(v___y_3680_);
lean_inc(v___y_3677_);
lean_inc_ref(v___y_3676_);
lean_inc(v___y_3675_);
lean_inc_ref(v___y_3674_);
lean_inc(v___y_3673_);
lean_inc_ref(v___y_3672_);
lean_inc(v___y_3671_);
lean_inc_ref(v___y_3670_);
lean_inc(v___y_3669_);
v___x_3700_ = lean_apply_11(v_kp_3656_, v_goal_3668_, v___y_3669_, v___y_3670_, v___y_3671_, v___y_3672_, v___y_3673_, v___y_3674_, v___y_3675_, v___y_3676_, v___y_3677_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3700_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3700_);
lean_dec_ref(v___x_3700_);
return _res;
}
}
else
{
uint8_t v_tag_3701_; 
lean_dec_ref(v_goal_3668_);
lean_dec_ref(v_kp_3656_);
v_tag_3701_ = 1;
struct lean_results_1 _res = {v___y_3680_, v_tag_3701_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intro___boxed(lean_object* v_generation_3762_, lean_object* v_goal_3763_, lean_object* v_kna_3764_, lean_object* v_kp_3765_, lean_object* v_a_3766_, lean_object* v_a_3767_, lean_object* v_a_3768_, lean_object* v_a_3769_, lean_object* v_a_3770_, lean_object* v_a_3771_, lean_object* v_a_3772_, lean_object* v_a_3773_, lean_object* v_a_3774_, lean_object* v_a_3775_){
_start:
{
lean_object* v_res_3776_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_intro(v_generation_3762_, v_goal_3763_, v_kna_3764_, v_kp_3765_, v_a_3766_, v_a_3767_, v_a_3768_, v_a_3769_, v_a_3770_, v_a_3771_, v_a_3772_, v_a_3773_, v_a_3774_);
v_res_3776_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3776_, 0, _res.v0);
}
lean_dec(v_a_3774_);
lean_dec_ref(v_a_3773_);
lean_dec(v_a_3772_);
lean_dec_ref(v_a_3771_);
lean_dec(v_a_3770_);
lean_dec_ref(v_a_3769_);
lean_dec(v_a_3768_);
lean_dec_ref(v_a_3767_);
lean_dec(v_a_3766_);
return v_res_3776_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_hugeNumber(void){
_start:
{
lean_object* v___x_3777_; 
v___x_3777_ = lean_unsigned_to_nat(1000000u);
return v___x_3777_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intros___lam__0(lean_object* v___y_3778_, lean_object* v___y_3779_, lean_object* v___y_3780_, lean_object* v___y_3781_, lean_object* v___y_3782_, lean_object* v___y_3783_, lean_object* v___y_3784_, lean_object* v___y_3785_, lean_object* v___y_3786_, lean_object* v___y_3787_, lean_object* v___y_3788_, lean_object* v___y_3789_){
_start:
{
return l_Lean_Meta_Grind_Action_group___redArg(v___y_3778_, v___y_3780_, v___y_3781_, v___y_3782_, v___y_3783_, v___y_3784_, v___y_3785_, v___y_3786_, v___y_3787_, v___y_3788_, v___y_3789_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intros___lam__0___boxed(lean_object* v___y_3793_, lean_object* v___y_3794_, lean_object* v___y_3795_, lean_object* v___y_3796_, lean_object* v___y_3797_, lean_object* v___y_3798_, lean_object* v___y_3799_, lean_object* v___y_3800_, lean_object* v___y_3801_, lean_object* v___y_3802_, lean_object* v___y_3803_, lean_object* v___y_3804_, lean_object* v___y_3805_){
_start:
{
lean_object* v_res_3806_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_intros___lam__0(v___y_3793_, v___y_3794_, v___y_3795_, v___y_3796_, v___y_3797_, v___y_3798_, v___y_3799_, v___y_3800_, v___y_3801_, v___y_3802_, v___y_3803_, v___y_3804_);
v_res_3806_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3806_, 0, _res.v0);
}
lean_dec(v___y_3804_);
lean_dec_ref(v___y_3803_);
lean_dec(v___y_3802_);
lean_dec_ref(v___y_3801_);
lean_dec(v___y_3800_);
lean_dec_ref(v___y_3799_);
lean_dec(v___y_3798_);
lean_dec_ref(v___y_3797_);
lean_dec(v___y_3796_);
lean_dec_ref(v___y_3794_);
return v_res_3806_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intros___lam__1(lean_object* v_generation_3807_, lean_object* v___f_3808_, lean_object* v___y_3809_, lean_object* v___y_3810_, lean_object* v___y_3811_, lean_object* v___y_3812_, lean_object* v___y_3813_, lean_object* v___y_3814_, lean_object* v___y_3815_, lean_object* v___y_3816_, lean_object* v___y_3817_, lean_object* v___y_3818_, lean_object* v___y_3819_, lean_object* v___y_3820_){
_start:
{
lean_object* v___x_3822_; lean_object* v___x_3823_; lean_object* v___x_3824_; 
v___x_3822_ = lean_unsigned_to_nat(1000000u);
v___x_3823_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_intro___boxed), 14, 1);
lean_closure_set(v___x_3823_, 0, v_generation_3807_);
v___x_3824_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_loop___boxed), 15, 2);
lean_closure_set(v___x_3824_, 0, v___x_3822_);
lean_closure_set(v___x_3824_, 1, v___x_3823_);
return l_Lean_Meta_Grind_Action_andThen(v___x_3824_, v___f_3808_, v___y_3809_, v___y_3810_, v___y_3811_, v___y_3812_, v___y_3813_, v___y_3814_, v___y_3815_, v___y_3816_, v___y_3817_, v___y_3818_, v___y_3819_, v___y_3820_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intros___lam__1___boxed(lean_object* v_generation_3827_, lean_object* v___f_3828_, lean_object* v___y_3829_, lean_object* v___y_3830_, lean_object* v___y_3831_, lean_object* v___y_3832_, lean_object* v___y_3833_, lean_object* v___y_3834_, lean_object* v___y_3835_, lean_object* v___y_3836_, lean_object* v___y_3837_, lean_object* v___y_3838_, lean_object* v___y_3839_, lean_object* v___y_3840_, lean_object* v___y_3841_){
_start:
{
lean_object* v_res_3842_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_intros___lam__1(v_generation_3827_, v___f_3828_, v___y_3829_, v___y_3830_, v___y_3831_, v___y_3832_, v___y_3833_, v___y_3834_, v___y_3835_, v___y_3836_, v___y_3837_, v___y_3838_, v___y_3839_, v___y_3840_);
v_res_3842_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3842_, 0, _res.v0);
}
lean_dec(v___y_3840_);
lean_dec_ref(v___y_3839_);
lean_dec(v___y_3838_);
lean_dec_ref(v___y_3837_);
lean_dec(v___y_3836_);
lean_dec_ref(v___y_3835_);
lean_dec(v___y_3834_);
lean_dec_ref(v___y_3833_);
lean_dec(v___y_3832_);
return v_res_3842_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_intros(lean_object* v_generation_3845_, lean_object* v_a_3846_, lean_object* v_kna_3847_, lean_object* v_kp_3848_, lean_object* v_a_3849_, lean_object* v_a_3850_, lean_object* v_a_3851_, lean_object* v_a_3852_, lean_object* v_a_3853_, lean_object* v_a_3854_, lean_object* v_a_3855_, lean_object* v_a_3856_, lean_object* v_a_3857_){
_start:
{
lean_object* v___f_3859_; lean_object* v___f_3860_; lean_object* v___x_3861_; 
v___f_3859_ = ((lean_object*)(l_Lean_Meta_Grind_Action_intros___closed__0));
v___f_3860_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_intros___lam__1___boxed), 15, 2);
lean_closure_set(v___f_3860_, 0, v_generation_3845_);
lean_closure_set(v___f_3860_, 1, v___f_3859_);
v___x_3861_ = ((lean_object*)(l_Lean_Meta_Grind_Action_intros___closed__1));
return l_Lean_Meta_Grind_Action_andThen(v___x_3861_, v___f_3860_, v_a_3846_, v_kna_3847_, v_kp_3848_, v_a_3849_, v_a_3850_, v_a_3851_, v_a_3852_, v_a_3853_, v_a_3854_, v_a_3855_, v_a_3856_, v_a_3857_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_intros___boxed(lean_object* v_generation_3864_, lean_object* v_a_3865_, lean_object* v_kna_3866_, lean_object* v_kp_3867_, lean_object* v_a_3868_, lean_object* v_a_3869_, lean_object* v_a_3870_, lean_object* v_a_3871_, lean_object* v_a_3872_, lean_object* v_a_3873_, lean_object* v_a_3874_, lean_object* v_a_3875_, lean_object* v_a_3876_, lean_object* v_a_3877_){
_start:
{
lean_object* v_res_3878_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_intros(v_generation_3864_, v_a_3865_, v_kna_3866_, v_kp_3867_, v_a_3868_, v_a_3869_, v_a_3870_, v_a_3871_, v_a_3872_, v_a_3873_, v_a_3874_, v_a_3875_, v_a_3876_);
v_res_3878_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3878_, 0, _res.v0);
}
lean_dec(v_a_3876_);
lean_dec_ref(v_a_3875_);
lean_dec(v_a_3874_);
lean_dec_ref(v_a_3873_);
lean_dec(v_a_3872_);
lean_dec_ref(v_a_3871_);
lean_dec(v_a_3870_);
lean_dec_ref(v_a_3869_);
lean_dec(v_a_3868_);
return v_res_3878_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__3(void){
_start:
{
lean_object* v___x_3886_; lean_object* v___x_3887_; lean_object* v___x_3888_; 
v___x_3886_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__2));
v___x_3887_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__1));
v___x_3888_ = l_Lean_mkConst(v___x_3887_, v___x_3886_);
return v___x_3888_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0(lean_object* v_goal_3889_, lean_object* v_prop_3890_, lean_object* v_generation_3891_, lean_object* v_proof_3892_, lean_object* v___y_3893_, lean_object* v___y_3894_, lean_object* v___y_3895_, lean_object* v___y_3896_, lean_object* v___y_3897_, lean_object* v___y_3898_, lean_object* v___y_3899_, lean_object* v___y_3900_, lean_object* v___y_3901_){
_start:
{
lean_object* v___x_3903_; lean_object* v___y_3904_; uint8_t v___y_3905_; 
v___x_3903_ = lean_st_mk_ref(v_goal_3889_);
lean_inc(v_generation_3891_);
lean_inc_ref(v_prop_3890_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_registerRelevantFact(v_prop_3890_, v_generation_3891_, v___x_3903_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_);
v___y_3904_ = _res.v0;
v___y_3905_ = _res.v1;
}
if (v___y_3905_ == 0)
{
lean_object* v___x_3906_; 
lean_dec(v___y_3904_);
lean_inc_ref(v_prop_3890_);
v___x_3906_ = lean_grind_preprocess(v_prop_3890_, v___x_3903_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_);
if (lean_ptr_tag(v___x_3906_) == 0)
{
lean_object* v_a_3907_; lean_object* v_expr_3908_; lean_object* v___y_3909_; uint8_t v___y_3910_; 
v_a_3907_ = lean_ctor_get(v___x_3906_, 0);
lean_inc(v_a_3907_);
lean_dec_ref_known(v___x_3906_, 1);
v_expr_3908_ = lean_ctor_get(v_a_3907_, 0);
lean_inc_ref(v_expr_3908_);
{
struct lean_results_1 _res = l_Lean_Meta_Simp_Result_getProof(v_a_3907_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_);
v___y_3909_ = _res.v0;
v___y_3910_ = _res.v1;
}
if (v___y_3910_ == 0)
{
lean_object* v___x_3911_; lean_object* v___x_3912_; lean_object* v___y_3913_; uint8_t v___y_3914_; 
v___x_3911_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__3, &l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___closed__3);
lean_inc_ref(v_expr_3908_);
v___x_3912_ = l_Lean_mkApp4(v___x_3911_, v_prop_3890_, v_expr_3908_, v___y_3909_, v_proof_3892_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_add(v_expr_3908_, v___x_3912_, v_generation_3891_, v___x_3903_, v___y_3893_, v___y_3894_, v___y_3895_, v___y_3896_, v___y_3897_, v___y_3898_, v___y_3899_, v___y_3900_, v___y_3901_);
v___y_3913_ = _res.v0;
v___y_3914_ = _res.v1;
}
if (v___y_3914_ == 0)
{
lean_object* v___x_3915_; lean_object* v___x_3916_; uint8_t v_tag_3917_; 
lean_dec(v___y_3913_);
v___x_3915_ = lean_st_ref_get(v___x_3903_);
v___x_3916_ = lean_st_ref_get(v___x_3903_);
lean_dec(v___x_3903_);
lean_dec(v___x_3916_);
v_tag_3917_ = 0;
struct lean_results_1 _res = {v___x_3915_, v_tag_3917_};
return _res;
}
else
{
uint8_t v_tag_3918_; 
lean_dec(v___x_3903_);
v_tag_3918_ = 1;
struct lean_results_1 _res = {v___y_3913_, v_tag_3918_};
return _res;
}
}
else
{
uint8_t v_tag_3919_; 
lean_dec_ref(v_expr_3908_);
lean_dec(v___x_3903_);
lean_dec_ref(v_proof_3892_);
lean_dec(v_generation_3891_);
lean_dec_ref(v_prop_3890_);
v_tag_3919_ = 1;
struct lean_results_1 _res = {v___y_3909_, v_tag_3919_};
return _res;
}
}
else
{
lean_object* v_a_3920_; uint8_t v_tag_3921_; 
lean_dec(v___x_3903_);
lean_dec_ref(v_proof_3892_);
lean_dec(v_generation_3891_);
lean_dec_ref(v_prop_3890_);
v_a_3920_ = lean_ctor_get(v___x_3906_, 0);
lean_inc(v_a_3920_);
lean_dec_ref_known(v___x_3906_, 1);
v_tag_3921_ = 1;
struct lean_results_1 _res = {v_a_3920_, v_tag_3921_};
return _res;
}
}
else
{
uint8_t v_tag_3922_; 
lean_dec(v___x_3903_);
lean_dec_ref(v_proof_3892_);
lean_dec(v_generation_3891_);
lean_dec_ref(v_prop_3890_);
v_tag_3922_ = 1;
struct lean_results_1 _res = {v___y_3904_, v_tag_3922_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___boxed(lean_object* v_goal_3923_, lean_object* v_prop_3924_, lean_object* v_generation_3925_, lean_object* v_proof_3926_, lean_object* v___y_3927_, lean_object* v___y_3928_, lean_object* v___y_3929_, lean_object* v___y_3930_, lean_object* v___y_3931_, lean_object* v___y_3932_, lean_object* v___y_3933_, lean_object* v___y_3934_, lean_object* v___y_3935_, lean_object* v___y_3936_){
_start:
{
lean_object* v_res_3937_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0(v_goal_3923_, v_prop_3924_, v_generation_3925_, v_proof_3926_, v___y_3927_, v___y_3928_, v___y_3929_, v___y_3930_, v___y_3931_, v___y_3932_, v___y_3933_, v___y_3934_, v___y_3935_);
v_res_3937_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3937_, 0, _res.v0);
}
lean_dec(v___y_3935_);
lean_dec_ref(v___y_3934_);
lean_dec(v___y_3933_);
lean_dec_ref(v___y_3932_);
lean_dec(v___y_3931_);
lean_dec_ref(v___y_3930_);
lean_dec(v___y_3929_);
lean_dec_ref(v___y_3928_);
lean_dec(v___y_3927_);
return v_res_3937_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__1(lean_object* v_goal_3938_, lean_object* v___f_3939_, lean_object* v_kp_3940_, lean_object* v___y_3941_, lean_object* v___y_3942_, lean_object* v___y_3943_, lean_object* v___y_3944_, lean_object* v___y_3945_, lean_object* v___y_3946_, lean_object* v___y_3947_, lean_object* v___y_3948_, lean_object* v___y_3949_){
_start:
{
lean_object* v_mvarId_3951_; lean_object* v___y_3952_; uint8_t v___y_3953_; 
v_mvarId_3951_ = lean_ctor_get(v_goal_3938_, 1);
lean_inc(v_mvarId_3951_);
lean_dec_ref(v_goal_3938_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_3951_, v___f_3939_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_);
v___y_3952_ = _res.v0;
v___y_3953_ = _res.v1;
}
if (v___y_3953_ == 0)
{
lean_object* v___x_3954_; 
lean_inc(v___y_3949_);
lean_inc_ref(v___y_3948_);
lean_inc(v___y_3947_);
lean_inc_ref(v___y_3946_);
lean_inc(v___y_3945_);
lean_inc_ref(v___y_3944_);
lean_inc(v___y_3943_);
lean_inc_ref(v___y_3942_);
lean_inc(v___y_3941_);
v___x_3954_ = lean_apply_11(v_kp_3940_, v___y_3952_, v___y_3941_, v___y_3942_, v___y_3943_, v___y_3944_, v___y_3945_, v___y_3946_, v___y_3947_, v___y_3948_, v___y_3949_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_3954_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_3954_);
lean_dec_ref(v___x_3954_);
return _res;
}
else
{
uint8_t v_tag_3955_; 
lean_dec_ref(v_kp_3940_);
v_tag_3955_ = 1;
struct lean_results_1 _res = {v___y_3952_, v_tag_3955_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__1___boxed(lean_object* v_goal_3956_, lean_object* v___f_3957_, lean_object* v_kp_3958_, lean_object* v___y_3959_, lean_object* v___y_3960_, lean_object* v___y_3961_, lean_object* v___y_3962_, lean_object* v___y_3963_, lean_object* v___y_3964_, lean_object* v___y_3965_, lean_object* v___y_3966_, lean_object* v___y_3967_, lean_object* v___y_3968_){
_start:
{
lean_object* v_res_3969_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__1(v_goal_3956_, v___f_3957_, v_kp_3958_, v___y_3959_, v___y_3960_, v___y_3961_, v___y_3962_, v___y_3963_, v___y_3964_, v___y_3965_, v___y_3966_, v___y_3967_);
v_res_3969_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3969_, 0, _res.v0);
}
lean_dec(v___y_3967_);
lean_dec_ref(v___y_3966_);
lean_dec(v___y_3965_);
lean_dec_ref(v___y_3964_);
lean_dec(v___y_3963_);
lean_dec_ref(v___y_3962_);
lean_dec(v___y_3961_);
lean_dec_ref(v___y_3960_);
lean_dec(v___y_3959_);
return v_res_3969_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt(lean_object* v_proof_3970_, lean_object* v_prop_3971_, lean_object* v_generation_3972_, lean_object* v_goal_3973_, lean_object* v_kna_3974_, lean_object* v_kp_3975_, lean_object* v_a_3976_, lean_object* v_a_3977_, lean_object* v_a_3978_, lean_object* v_a_3979_, lean_object* v_a_3980_, lean_object* v_a_3981_, lean_object* v_a_3982_, lean_object* v_a_3983_, lean_object* v_a_3984_){
_start:
{
lean_object* v___f_3986_; lean_object* v___f_3987_; lean_object* v___y_3988_; uint8_t v___y_3989_; 
lean_inc_ref(v_proof_3970_);
lean_inc(v_generation_3972_);
lean_inc_ref(v_prop_3971_);
lean_inc_ref_n(v_goal_3973_, 2);
v___f_3986_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__0___boxed), 14, 4);
lean_closure_set(v___f_3986_, 0, v_goal_3973_);
lean_closure_set(v___f_3986_, 1, v_prop_3971_);
lean_closure_set(v___f_3986_, 2, v_generation_3972_);
lean_closure_set(v___f_3986_, 3, v_proof_3970_);
lean_inc_ref(v_kp_3975_);
v___f_3987_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___lam__1___boxed), 13, 3);
lean_closure_set(v___f_3987_, 0, v_goal_3973_);
lean_closure_set(v___f_3987_, 1, v___f_3986_);
lean_closure_set(v___f_3987_, 2, v_kp_3975_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_isEagerCasesCandidate___redArg(v_prop_3971_, v_a_3977_);
v___y_3988_ = _res.v0;
v___y_3989_ = _res.v1;
}
if (v___y_3989_ == 0)
{
uint8_t v___x_3990_; 
v___x_3990_ = lean_unbox(v___y_3988_);
lean_dec(v___y_3988_);
if (v___x_3990_ == 0)
{
lean_object* v_mvarId_3991_; 
lean_dec_ref(v_kp_3975_);
lean_dec_ref(v_kna_3974_);
lean_dec(v_generation_3972_);
lean_dec_ref(v_prop_3971_);
lean_dec_ref(v_proof_3970_);
v_mvarId_3991_ = lean_ctor_get(v_goal_3973_, 1);
lean_inc(v_mvarId_3991_);
lean_dec_ref(v_goal_3973_);
return l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_3991_, v___f_3987_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_, v_a_3980_, v_a_3981_, v_a_3982_, v_a_3983_, v_a_3984_);
}
else
{
lean_object* v___x_3994_; lean_object* v___y_3995_; uint8_t v___y_3996_; 
lean_dec_ref(v___f_3987_);
v___x_3994_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_mkBaseName___closed__3));
{
struct lean_results_1 _res = l_Lean_Core_mkFreshUserName(v___x_3994_, v_a_3983_, v_a_3984_);
v___y_3995_ = _res.v0;
v___y_3996_ = _res.v1;
}
if (v___y_3996_ == 0)
{
lean_object* v_toGoalState_3997_; lean_object* v_mvarId_3998_; lean_object* v___x_4000_; uint8_t v_isShared_4001_; uint8_t v_isSharedCheck_4016_; 
v_toGoalState_3997_ = lean_ctor_get(v_goal_3973_, 0);
v_mvarId_3998_ = lean_ctor_get(v_goal_3973_, 1);
v_isSharedCheck_4016_ = !lean_is_exclusive(v_goal_3973_);
if (v_isSharedCheck_4016_ == 0)
{
v___x_4000_ = v_goal_3973_;
v_isShared_4001_ = v_isSharedCheck_4016_;
goto v_resetjp_3999_;
}
else
{
lean_inc(v_mvarId_3998_);
lean_inc(v_toGoalState_3997_);
lean_dec(v_goal_3973_);
v___x_4000_ = lean_box(0);
v_isShared_4001_ = v_isSharedCheck_4016_;
goto v_resetjp_3999_;
}
v_resetjp_3999_:
{
lean_object* v___y_4002_; uint8_t v___y_4003_; 
lean_inc_ref(v_prop_3971_);
lean_inc(v_mvarId_3998_);
{
struct lean_results_1 _res = l_Lean_MVarId_assert(v_mvarId_3998_, v___y_3995_, v_prop_3971_, v_proof_3970_, v_a_3981_, v_a_3982_, v_a_3983_, v_a_3984_);
v___y_4002_ = _res.v0;
v___y_4003_ = _res.v1;
}
if (v___y_4003_ == 0)
{
lean_object* v___x_4004_; lean_object* v___y_4005_; uint8_t v___y_4006_; 
v___x_4004_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_getAnchor___boxed), 11, 1);
lean_closure_set(v___x_4004_, 0, v_prop_3971_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00__private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_introNext_spec__3___redArg(v_mvarId_3998_, v___x_4004_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_, v_a_3980_, v_a_3981_, v_a_3982_, v_a_3983_, v_a_3984_);
v___y_4005_ = _res.v0;
v___y_4006_ = _res.v1;
}
if (v___y_4006_ == 0)
{
lean_object* v___x_4008_; 
if (v_isShared_4001_ == 0)
{
lean_ctor_set(v___x_4000_, 1, v___y_4002_);
v___x_4008_ = v___x_4000_;
goto v_reusejp_4007_;
}
else
{
lean_object* v_reuseFailAlloc_4013_; 
v_reuseFailAlloc_4013_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4013_, 0, v_toGoalState_3997_);
lean_ctor_set(v_reuseFailAlloc_4013_, 1, v___y_4002_);
v___x_4008_ = v_reuseFailAlloc_4013_;
goto v_reusejp_4007_;
}
v_reusejp_4007_:
{
uint64_t v___x_4009_; lean_object* v___x_4010_; 
v___x_4009_ = lean_unbox_uint64(v___y_4005_);
lean_dec(v___y_4005_);
v___x_4010_ = l_Lean_Meta_Grind_Goal_setIntroBase(v___x_4008_, v___x_4009_);
return l_Lean_Meta_Grind_Action_intros(v_generation_3972_, v___x_4010_, v_kna_3974_, v_kp_3975_, v_a_3976_, v_a_3977_, v_a_3978_, v_a_3979_, v_a_3980_, v_a_3981_, v_a_3982_, v_a_3983_, v_a_3984_);
}
}
else
{
uint8_t v_tag_4014_; 
lean_dec(v___y_4002_);
lean_del_object(v___x_4000_);
lean_dec_ref(v_toGoalState_3997_);
lean_dec_ref(v_kp_3975_);
lean_dec_ref(v_kna_3974_);
lean_dec(v_generation_3972_);
v_tag_4014_ = 1;
struct lean_results_1 _res = {v___y_4005_, v_tag_4014_};
return _res;
}
}
else
{
uint8_t v_tag_4015_; 
lean_del_object(v___x_4000_);
lean_dec(v_mvarId_3998_);
lean_dec_ref(v_toGoalState_3997_);
lean_dec_ref(v_kp_3975_);
lean_dec_ref(v_kna_3974_);
lean_dec(v_generation_3972_);
lean_dec_ref(v_prop_3971_);
v_tag_4015_ = 1;
struct lean_results_1 _res = {v___y_4002_, v_tag_4015_};
return _res;
}
}
}
else
{
uint8_t v_tag_4017_; 
lean_dec_ref(v_kp_3975_);
lean_dec_ref(v_kna_3974_);
lean_dec_ref(v_goal_3973_);
lean_dec(v_generation_3972_);
lean_dec_ref(v_prop_3971_);
lean_dec_ref(v_proof_3970_);
v_tag_4017_ = 1;
struct lean_results_1 _res = {v___y_3995_, v_tag_4017_};
return _res;
}
}
}
else
{
uint8_t v_tag_4018_; 
lean_dec_ref(v___f_3987_);
lean_dec_ref(v_kp_3975_);
lean_dec_ref(v_kna_3974_);
lean_dec_ref(v_goal_3973_);
lean_dec(v_generation_3972_);
lean_dec_ref(v_prop_3971_);
lean_dec_ref(v_proof_3970_);
v_tag_4018_ = 1;
struct lean_results_1 _res = {v___y_3988_, v_tag_4018_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt___boxed(lean_object* v_proof_4019_, lean_object* v_prop_4020_, lean_object* v_generation_4021_, lean_object* v_goal_4022_, lean_object* v_kna_4023_, lean_object* v_kp_4024_, lean_object* v_a_4025_, lean_object* v_a_4026_, lean_object* v_a_4027_, lean_object* v_a_4028_, lean_object* v_a_4029_, lean_object* v_a_4030_, lean_object* v_a_4031_, lean_object* v_a_4032_, lean_object* v_a_4033_, lean_object* v_a_4034_){
_start:
{
lean_object* v_res_4035_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt(v_proof_4019_, v_prop_4020_, v_generation_4021_, v_goal_4022_, v_kna_4023_, v_kp_4024_, v_a_4025_, v_a_4026_, v_a_4027_, v_a_4028_, v_a_4029_, v_a_4030_, v_a_4031_, v_a_4032_, v_a_4033_);
v_res_4035_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4035_, 0, _res.v0);
}
lean_dec(v_a_4033_);
lean_dec_ref(v_a_4032_);
lean_dec(v_a_4031_);
lean_dec_ref(v_a_4030_);
lean_dec(v_a_4029_);
lean_dec_ref(v_a_4028_);
lean_dec(v_a_4027_);
lean_dec_ref(v_a_4026_);
lean_dec(v_a_4025_);
return v_res_4035_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_assertNext(lean_object* v_goal_4036_, lean_object* v_kna_4037_, lean_object* v_kp_4038_, lean_object* v_a_4039_, lean_object* v_a_4040_, lean_object* v_a_4041_, lean_object* v_a_4042_, lean_object* v_a_4043_, lean_object* v_a_4044_, lean_object* v_a_4045_, lean_object* v_a_4046_, lean_object* v_a_4047_){
_start:
{
lean_object* v_toGoalState_4049_; uint8_t v_inconsistent_4050_; 
v_toGoalState_4049_ = lean_ctor_get(v_goal_4036_, 0);
lean_inc_ref(v_toGoalState_4049_);
v_inconsistent_4050_ = lean_ctor_get_uint8(v_toGoalState_4049_, sizeof(void*)*22 + 8);
if (v_inconsistent_4050_ == 0)
{
lean_object* v_mvarId_4051_; lean_object* v_nextDeclIdx_4052_; lean_object* v_enodeMap_4053_; lean_object* v_exprs_4054_; lean_object* v_parents_4055_; lean_object* v_congrTable_4056_; lean_object* v_appMap_4057_; lean_object* v_indicesFound_4058_; lean_object* v_toProcess_4059_; lean_object* v_internalizing_4060_; lean_object* v_nextIdx_4061_; lean_object* v_newRawFacts_4062_; lean_object* v_facts_4063_; lean_object* v_extThms_4064_; lean_object* v_numExtInstances_4065_; lean_object* v_ematch_4066_; lean_object* v_inj_4067_; lean_object* v_split_4068_; lean_object* v_clean_4069_; lean_object* v_sstates_4070_; lean_object* v_goalStack_4071_; uint64_t v_introBase_4072_; lean_object* v_numIntros_4073_; lean_object* v_relevance_4074_; lean_object* v___x_4076_; uint8_t v_isShared_4077_; uint8_t v_isSharedCheck_4120_; 
v_mvarId_4051_ = lean_ctor_get(v_goal_4036_, 1);
v_nextDeclIdx_4052_ = lean_ctor_get(v_toGoalState_4049_, 0);
v_enodeMap_4053_ = lean_ctor_get(v_toGoalState_4049_, 1);
v_exprs_4054_ = lean_ctor_get(v_toGoalState_4049_, 2);
v_parents_4055_ = lean_ctor_get(v_toGoalState_4049_, 3);
v_congrTable_4056_ = lean_ctor_get(v_toGoalState_4049_, 4);
v_appMap_4057_ = lean_ctor_get(v_toGoalState_4049_, 5);
v_indicesFound_4058_ = lean_ctor_get(v_toGoalState_4049_, 6);
v_toProcess_4059_ = lean_ctor_get(v_toGoalState_4049_, 7);
v_internalizing_4060_ = lean_ctor_get(v_toGoalState_4049_, 8);
v_nextIdx_4061_ = lean_ctor_get(v_toGoalState_4049_, 9);
v_newRawFacts_4062_ = lean_ctor_get(v_toGoalState_4049_, 10);
v_facts_4063_ = lean_ctor_get(v_toGoalState_4049_, 11);
v_extThms_4064_ = lean_ctor_get(v_toGoalState_4049_, 12);
v_numExtInstances_4065_ = lean_ctor_get(v_toGoalState_4049_, 13);
v_ematch_4066_ = lean_ctor_get(v_toGoalState_4049_, 14);
v_inj_4067_ = lean_ctor_get(v_toGoalState_4049_, 15);
v_split_4068_ = lean_ctor_get(v_toGoalState_4049_, 16);
v_clean_4069_ = lean_ctor_get(v_toGoalState_4049_, 17);
v_sstates_4070_ = lean_ctor_get(v_toGoalState_4049_, 18);
v_goalStack_4071_ = lean_ctor_get(v_toGoalState_4049_, 19);
v_introBase_4072_ = lean_ctor_get_uint64(v_toGoalState_4049_, sizeof(void*)*22);
v_numIntros_4073_ = lean_ctor_get(v_toGoalState_4049_, 20);
v_relevance_4074_ = lean_ctor_get(v_toGoalState_4049_, 21);
v_isSharedCheck_4120_ = !lean_is_exclusive(v_toGoalState_4049_);
if (v_isSharedCheck_4120_ == 0)
{
v___x_4076_ = v_toGoalState_4049_;
v_isShared_4077_ = v_isSharedCheck_4120_;
goto v_resetjp_4075_;
}
else
{
lean_inc(v_relevance_4074_);
lean_inc(v_numIntros_4073_);
lean_inc(v_goalStack_4071_);
lean_inc(v_sstates_4070_);
lean_inc(v_clean_4069_);
lean_inc(v_split_4068_);
lean_inc(v_inj_4067_);
lean_inc(v_ematch_4066_);
lean_inc(v_numExtInstances_4065_);
lean_inc(v_extThms_4064_);
lean_inc(v_facts_4063_);
lean_inc(v_newRawFacts_4062_);
lean_inc(v_nextIdx_4061_);
lean_inc(v_internalizing_4060_);
lean_inc(v_toProcess_4059_);
lean_inc(v_indicesFound_4058_);
lean_inc(v_appMap_4057_);
lean_inc(v_congrTable_4056_);
lean_inc(v_parents_4055_);
lean_inc(v_exprs_4054_);
lean_inc(v_enodeMap_4053_);
lean_inc(v_nextDeclIdx_4052_);
lean_dec(v_toGoalState_4049_);
v___x_4076_ = lean_box(0);
v_isShared_4077_ = v_isSharedCheck_4120_;
goto v_resetjp_4075_;
}
v_resetjp_4075_:
{
lean_object* v___x_4078_; 
v___x_4078_ = l_Std_Queue_dequeue_x3f___redArg(v_newRawFacts_4062_);
if (lean_obj_tag(v___x_4078_) == 1)
{
lean_object* v___x_4080_; uint8_t v_isShared_4081_; uint8_t v_isSharedCheck_4116_; 
lean_inc(v_mvarId_4051_);
v_isSharedCheck_4116_ = !lean_is_exclusive(v_goal_4036_);
if (v_isSharedCheck_4116_ == 0)
{
lean_object* v_unused_4117_; lean_object* v_unused_4118_; 
v_unused_4117_ = lean_ctor_get(v_goal_4036_, 1);
lean_dec(v_unused_4117_);
v_unused_4118_ = lean_ctor_get(v_goal_4036_, 0);
lean_dec(v_unused_4118_);
v___x_4080_ = v_goal_4036_;
v_isShared_4081_ = v_isSharedCheck_4116_;
goto v_resetjp_4079_;
}
else
{
lean_dec(v_goal_4036_);
v___x_4080_ = lean_box(0);
v_isShared_4081_ = v_isSharedCheck_4116_;
goto v_resetjp_4079_;
}
v_resetjp_4079_:
{
lean_object* v_val_4082_; lean_object* v_fst_4083_; lean_object* v_snd_4084_; lean_object* v_proof_4085_; lean_object* v_prop_4086_; lean_object* v_generation_4087_; lean_object* v_splitSource_4088_; lean_object* v_ematchDiagSource_4089_; lean_object* v_simp_4090_; lean_object* v_simpMethods_4091_; lean_object* v_symSimpMethods_4092_; lean_object* v_symDSimpMethods_4093_; lean_object* v_config_4094_; lean_object* v_identity_4095_; lean_object* v_activeSolvers_4096_; uint8_t v_filterFacts_4097_; lean_object* v_relevantSymbols_4098_; lean_object* v_anchorRefs_x3f_4099_; uint8_t v_anchors_4100_; uint8_t v_cheapCases_4101_; uint8_t v_reportMVarIssue_4102_; lean_object* v_symPrios_4103_; lean_object* v_extensions_4104_; uint8_t v_debug_4105_; uint8_t v_ematchDiag_4106_; lean_object* v___x_4108_; 
v_val_4082_ = lean_ctor_get(v___x_4078_, 0);
lean_inc(v_val_4082_);
lean_dec_ref_known(v___x_4078_, 1);
v_fst_4083_ = lean_ctor_get(v_val_4082_, 0);
lean_inc(v_fst_4083_);
v_snd_4084_ = lean_ctor_get(v_val_4082_, 1);
lean_inc(v_snd_4084_);
lean_dec(v_val_4082_);
v_proof_4085_ = lean_ctor_get(v_fst_4083_, 0);
lean_inc_ref(v_proof_4085_);
v_prop_4086_ = lean_ctor_get(v_fst_4083_, 1);
lean_inc_ref(v_prop_4086_);
v_generation_4087_ = lean_ctor_get(v_fst_4083_, 2);
lean_inc(v_generation_4087_);
v_splitSource_4088_ = lean_ctor_get(v_fst_4083_, 3);
lean_inc(v_splitSource_4088_);
v_ematchDiagSource_4089_ = lean_ctor_get(v_fst_4083_, 4);
lean_inc(v_ematchDiagSource_4089_);
lean_dec(v_fst_4083_);
v_simp_4090_ = lean_ctor_get(v_a_4040_, 0);
v_simpMethods_4091_ = lean_ctor_get(v_a_4040_, 1);
v_symSimpMethods_4092_ = lean_ctor_get(v_a_4040_, 2);
v_symDSimpMethods_4093_ = lean_ctor_get(v_a_4040_, 3);
v_config_4094_ = lean_ctor_get(v_a_4040_, 4);
v_identity_4095_ = lean_ctor_get(v_a_4040_, 5);
v_activeSolvers_4096_ = lean_ctor_get(v_a_4040_, 6);
v_filterFacts_4097_ = lean_ctor_get_uint8(v_a_4040_, sizeof(void*)*13);
v_relevantSymbols_4098_ = lean_ctor_get(v_a_4040_, 7);
v_anchorRefs_x3f_4099_ = lean_ctor_get(v_a_4040_, 8);
v_anchors_4100_ = lean_ctor_get_uint8(v_a_4040_, sizeof(void*)*13 + 1);
v_cheapCases_4101_ = lean_ctor_get_uint8(v_a_4040_, sizeof(void*)*13 + 2);
v_reportMVarIssue_4102_ = lean_ctor_get_uint8(v_a_4040_, sizeof(void*)*13 + 3);
v_symPrios_4103_ = lean_ctor_get(v_a_4040_, 11);
v_extensions_4104_ = lean_ctor_get(v_a_4040_, 12);
v_debug_4105_ = lean_ctor_get_uint8(v_a_4040_, sizeof(void*)*13 + 4);
v_ematchDiag_4106_ = lean_ctor_get_uint8(v_a_4040_, sizeof(void*)*13 + 5);
if (v_isShared_4077_ == 0)
{
lean_ctor_set(v___x_4076_, 10, v_snd_4084_);
v___x_4108_ = v___x_4076_;
goto v_reusejp_4107_;
}
else
{
lean_object* v_reuseFailAlloc_4115_; 
v_reuseFailAlloc_4115_ = lean_alloc_ctor(0, 22, 9);
lean_ctor_set(v_reuseFailAlloc_4115_, 0, v_nextDeclIdx_4052_);
lean_ctor_set(v_reuseFailAlloc_4115_, 1, v_enodeMap_4053_);
lean_ctor_set(v_reuseFailAlloc_4115_, 2, v_exprs_4054_);
lean_ctor_set(v_reuseFailAlloc_4115_, 3, v_parents_4055_);
lean_ctor_set(v_reuseFailAlloc_4115_, 4, v_congrTable_4056_);
lean_ctor_set(v_reuseFailAlloc_4115_, 5, v_appMap_4057_);
lean_ctor_set(v_reuseFailAlloc_4115_, 6, v_indicesFound_4058_);
lean_ctor_set(v_reuseFailAlloc_4115_, 7, v_toProcess_4059_);
lean_ctor_set(v_reuseFailAlloc_4115_, 8, v_internalizing_4060_);
lean_ctor_set(v_reuseFailAlloc_4115_, 9, v_nextIdx_4061_);
lean_ctor_set(v_reuseFailAlloc_4115_, 10, v_snd_4084_);
lean_ctor_set(v_reuseFailAlloc_4115_, 11, v_facts_4063_);
lean_ctor_set(v_reuseFailAlloc_4115_, 12, v_extThms_4064_);
lean_ctor_set(v_reuseFailAlloc_4115_, 13, v_numExtInstances_4065_);
lean_ctor_set(v_reuseFailAlloc_4115_, 14, v_ematch_4066_);
lean_ctor_set(v_reuseFailAlloc_4115_, 15, v_inj_4067_);
lean_ctor_set(v_reuseFailAlloc_4115_, 16, v_split_4068_);
lean_ctor_set(v_reuseFailAlloc_4115_, 17, v_clean_4069_);
lean_ctor_set(v_reuseFailAlloc_4115_, 18, v_sstates_4070_);
lean_ctor_set(v_reuseFailAlloc_4115_, 19, v_goalStack_4071_);
lean_ctor_set(v_reuseFailAlloc_4115_, 20, v_numIntros_4073_);
lean_ctor_set(v_reuseFailAlloc_4115_, 21, v_relevance_4074_);
lean_ctor_set_uint8(v_reuseFailAlloc_4115_, sizeof(void*)*22 + 8, v_inconsistent_4050_);
lean_ctor_set_uint64(v_reuseFailAlloc_4115_, sizeof(void*)*22, v_introBase_4072_);
v___x_4108_ = v_reuseFailAlloc_4115_;
goto v_reusejp_4107_;
}
v_reusejp_4107_:
{
lean_object* v_goal_4110_; 
if (v_isShared_4081_ == 0)
{
lean_ctor_set(v___x_4080_, 0, v___x_4108_);
v_goal_4110_ = v___x_4080_;
goto v_reusejp_4109_;
}
else
{
lean_object* v_reuseFailAlloc_4114_; 
v_reuseFailAlloc_4114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_4114_, 0, v___x_4108_);
lean_ctor_set(v_reuseFailAlloc_4114_, 1, v_mvarId_4051_);
v_goal_4110_ = v_reuseFailAlloc_4114_;
goto v_reusejp_4109_;
}
v_reusejp_4109_:
{
lean_object* v___x_4111_; lean_object* v___y_4112_; uint8_t v___y_4113_; 
lean_inc_ref(v_extensions_4104_);
lean_inc_ref(v_symPrios_4103_);
lean_inc(v_anchorRefs_x3f_4099_);
lean_inc(v_relevantSymbols_4098_);
lean_inc_ref(v_activeSolvers_4096_);
lean_inc(v_identity_4095_);
lean_inc_ref(v_config_4094_);
lean_inc_ref(v_symDSimpMethods_4093_);
lean_inc_ref(v_symSimpMethods_4092_);
lean_inc_ref(v_simpMethods_4091_);
lean_inc_ref(v_simp_4090_);
v___x_4111_ = lean_alloc_ctor(0, 13, 6);
lean_ctor_set(v___x_4111_, 0, v_simp_4090_);
lean_ctor_set(v___x_4111_, 1, v_simpMethods_4091_);
lean_ctor_set(v___x_4111_, 2, v_symSimpMethods_4092_);
lean_ctor_set(v___x_4111_, 3, v_symDSimpMethods_4093_);
lean_ctor_set(v___x_4111_, 4, v_config_4094_);
lean_ctor_set(v___x_4111_, 5, v_identity_4095_);
lean_ctor_set(v___x_4111_, 6, v_activeSolvers_4096_);
lean_ctor_set(v___x_4111_, 7, v_relevantSymbols_4098_);
lean_ctor_set(v___x_4111_, 8, v_anchorRefs_x3f_4099_);
lean_ctor_set(v___x_4111_, 9, v_splitSource_4088_);
lean_ctor_set(v___x_4111_, 10, v_ematchDiagSource_4089_);
lean_ctor_set(v___x_4111_, 11, v_symPrios_4103_);
lean_ctor_set(v___x_4111_, 12, v_extensions_4104_);
lean_ctor_set_uint8(v___x_4111_, sizeof(void*)*13, v_filterFacts_4097_);
lean_ctor_set_uint8(v___x_4111_, sizeof(void*)*13 + 1, v_anchors_4100_);
lean_ctor_set_uint8(v___x_4111_, sizeof(void*)*13 + 2, v_cheapCases_4101_);
lean_ctor_set_uint8(v___x_4111_, sizeof(void*)*13 + 3, v_reportMVarIssue_4102_);
lean_ctor_set_uint8(v___x_4111_, sizeof(void*)*13 + 4, v_debug_4105_);
lean_ctor_set_uint8(v___x_4111_, sizeof(void*)*13 + 5, v_ematchDiag_4106_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_assertAt(v_proof_4085_, v_prop_4086_, v_generation_4087_, v_goal_4110_, v_kna_4037_, v_kp_4038_, v_a_4039_, v___x_4111_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_, v_a_4047_);
v___y_4112_ = _res.v0;
v___y_4113_ = _res.v1;
}
lean_dec_ref_known(v___x_4111_, 13);
struct lean_results_1 _res = {v___y_4112_, v___y_4113_};
return _res;
}
}
}
}
else
{
lean_object* v___x_4119_; 
lean_dec(v___x_4078_);
lean_del_object(v___x_4076_);
lean_dec_ref(v_relevance_4074_);
lean_dec(v_numIntros_4073_);
lean_dec_ref(v_goalStack_4071_);
lean_dec_ref(v_sstates_4070_);
lean_dec_ref(v_clean_4069_);
lean_dec_ref(v_split_4068_);
lean_dec_ref(v_inj_4067_);
lean_dec_ref(v_ematch_4066_);
lean_dec(v_numExtInstances_4065_);
lean_dec_ref(v_extThms_4064_);
lean_dec_ref(v_facts_4063_);
lean_dec(v_nextIdx_4061_);
lean_dec_ref(v_internalizing_4060_);
lean_dec_ref(v_toProcess_4059_);
lean_dec_ref(v_indicesFound_4058_);
lean_dec_ref(v_appMap_4057_);
lean_dec_ref(v_congrTable_4056_);
lean_dec_ref(v_parents_4055_);
lean_dec_ref(v_exprs_4054_);
lean_dec_ref(v_enodeMap_4053_);
lean_dec(v_nextDeclIdx_4052_);
lean_dec_ref(v_kp_4038_);
lean_inc(v_a_4047_);
lean_inc_ref(v_a_4046_);
lean_inc(v_a_4045_);
lean_inc_ref(v_a_4044_);
lean_inc(v_a_4043_);
lean_inc_ref(v_a_4042_);
lean_inc(v_a_4041_);
lean_inc_ref(v_a_4040_);
lean_inc(v_a_4039_);
v___x_4119_ = lean_apply_11(v_kna_4037_, v_goal_4036_, v_a_4039_, v_a_4040_, v_a_4041_, v_a_4042_, v_a_4043_, v_a_4044_, v_a_4045_, v_a_4046_, v_a_4047_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_4119_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_4119_);
lean_dec_ref(v___x_4119_);
return _res;
}
}
}
else
{
lean_object* v___x_4121_; uint8_t v_tag_4122_; 
lean_dec_ref(v_toGoalState_4049_);
lean_dec_ref(v_kp_4038_);
lean_dec_ref(v_kna_4037_);
lean_dec_ref(v_goal_4036_);
v___x_4121_ = ((lean_object*)(l_Lean_Meta_Grind_Action_intro___closed__0));
v_tag_4122_ = 0;
struct lean_results_1 _res = {v___x_4121_, v_tag_4122_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_assertNext___boxed(lean_object* v_goal_4123_, lean_object* v_kna_4124_, lean_object* v_kp_4125_, lean_object* v_a_4126_, lean_object* v_a_4127_, lean_object* v_a_4128_, lean_object* v_a_4129_, lean_object* v_a_4130_, lean_object* v_a_4131_, lean_object* v_a_4132_, lean_object* v_a_4133_, lean_object* v_a_4134_, lean_object* v_a_4135_){
_start:
{
lean_object* v_res_4136_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_assertNext(v_goal_4123_, v_kna_4124_, v_kp_4125_, v_a_4126_, v_a_4127_, v_a_4128_, v_a_4129_, v_a_4130_, v_a_4131_, v_a_4132_, v_a_4133_, v_a_4134_);
v_res_4136_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4136_, 0, _res.v0);
}
lean_dec(v_a_4134_);
lean_dec_ref(v_a_4133_);
lean_dec(v_a_4132_);
lean_dec_ref(v_a_4131_);
lean_dec(v_a_4130_);
lean_dec_ref(v_a_4129_);
lean_dec(v_a_4128_);
lean_dec_ref(v_a_4127_);
lean_dec(v_a_4126_);
return v_res_4136_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_assertAll___redArg(lean_object* v_a_4137_, lean_object* v_kp_4138_, lean_object* v_a_4139_, lean_object* v_a_4140_, lean_object* v_a_4141_, lean_object* v_a_4142_, lean_object* v_a_4143_, lean_object* v_a_4144_, lean_object* v_a_4145_, lean_object* v_a_4146_, lean_object* v_a_4147_){
_start:
{
lean_object* v___x_4149_; lean_object* v___x_4150_; 
v___x_4149_ = lean_unsigned_to_nat(1000000u);
v___x_4150_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Action_assertNext___boxed), 13, 0);
return l_Lean_Meta_Grind_Action_loop___redArg(v___x_4149_, v___x_4150_, v_a_4137_, v_kp_4138_, v_a_4139_, v_a_4140_, v_a_4141_, v_a_4142_, v_a_4143_, v_a_4144_, v_a_4145_, v_a_4146_, v_a_4147_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_assertAll___redArg___boxed(lean_object* v_a_4153_, lean_object* v_kp_4154_, lean_object* v_a_4155_, lean_object* v_a_4156_, lean_object* v_a_4157_, lean_object* v_a_4158_, lean_object* v_a_4159_, lean_object* v_a_4160_, lean_object* v_a_4161_, lean_object* v_a_4162_, lean_object* v_a_4163_, lean_object* v_a_4164_){
_start:
{
lean_object* v_res_4165_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_assertAll___redArg(v_a_4153_, v_kp_4154_, v_a_4155_, v_a_4156_, v_a_4157_, v_a_4158_, v_a_4159_, v_a_4160_, v_a_4161_, v_a_4162_, v_a_4163_);
v_res_4165_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4165_, 0, _res.v0);
}
lean_dec(v_a_4163_);
lean_dec_ref(v_a_4162_);
lean_dec(v_a_4161_);
lean_dec_ref(v_a_4160_);
lean_dec(v_a_4159_);
lean_dec_ref(v_a_4158_);
lean_dec(v_a_4157_);
lean_dec_ref(v_a_4156_);
lean_dec(v_a_4155_);
return v_res_4165_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Action_assertAll(lean_object* v_a_4166_, lean_object* v_kna_4167_, lean_object* v_kp_4168_, lean_object* v_a_4169_, lean_object* v_a_4170_, lean_object* v_a_4171_, lean_object* v_a_4172_, lean_object* v_a_4173_, lean_object* v_a_4174_, lean_object* v_a_4175_, lean_object* v_a_4176_, lean_object* v_a_4177_){
_start:
{
return l_Lean_Meta_Grind_Action_assertAll___redArg(v_a_4166_, v_kp_4168_, v_a_4169_, v_a_4170_, v_a_4171_, v_a_4172_, v_a_4173_, v_a_4174_, v_a_4175_, v_a_4176_, v_a_4177_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Action_assertAll___boxed(lean_object* v_a_4181_, lean_object* v_kna_4182_, lean_object* v_kp_4183_, lean_object* v_a_4184_, lean_object* v_a_4185_, lean_object* v_a_4186_, lean_object* v_a_4187_, lean_object* v_a_4188_, lean_object* v_a_4189_, lean_object* v_a_4190_, lean_object* v_a_4191_, lean_object* v_a_4192_, lean_object* v_a_4193_){
_start:
{
lean_object* v_res_4194_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Action_assertAll(v_a_4181_, v_kna_4182_, v_kp_4183_, v_a_4184_, v_a_4185_, v_a_4186_, v_a_4187_, v_a_4188_, v_a_4189_, v_a_4190_, v_a_4191_, v_a_4192_);
v_res_4194_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4194_, 0, _res.v0);
}
lean_dec(v_a_4192_);
lean_dec_ref(v_a_4191_);
lean_dec(v_a_4190_);
lean_dec_ref(v_a_4189_);
lean_dec(v_a_4188_);
lean_dec_ref(v_a_4187_);
lean_dec(v_a_4186_);
lean_dec_ref(v_a_4185_);
lean_dec(v_a_4184_);
lean_dec_ref(v_kna_4182_);
return v_res_4194_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Solvers_mkAction___lam__0(lean_object* v___y_4195_, lean_object* v___y_4196_, lean_object* v___y_4197_, lean_object* v___y_4198_, lean_object* v___y_4199_, lean_object* v___y_4200_, lean_object* v___y_4201_, lean_object* v___y_4202_, lean_object* v___y_4203_, lean_object* v___y_4204_, lean_object* v___y_4205_, lean_object* v___y_4206_){
_start:
{
return l_Lean_Meta_Grind_Action_assertAll___redArg(v___y_4195_, v___y_4197_, v___y_4198_, v___y_4199_, v___y_4200_, v___y_4201_, v___y_4202_, v___y_4203_, v___y_4204_, v___y_4205_, v___y_4206_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Solvers_mkAction___lam__0___boxed(lean_object* v___y_4210_, lean_object* v___y_4211_, lean_object* v___y_4212_, lean_object* v___y_4213_, lean_object* v___y_4214_, lean_object* v___y_4215_, lean_object* v___y_4216_, lean_object* v___y_4217_, lean_object* v___y_4218_, lean_object* v___y_4219_, lean_object* v___y_4220_, lean_object* v___y_4221_, lean_object* v___y_4222_){
_start:
{
lean_object* v_res_4223_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_mkAction___lam__0(v___y_4210_, v___y_4211_, v___y_4212_, v___y_4213_, v___y_4214_, v___y_4215_, v___y_4216_, v___y_4217_, v___y_4218_, v___y_4219_, v___y_4220_, v___y_4221_);
v_res_4223_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4223_, 0, _res.v0);
}
lean_dec(v___y_4221_);
lean_dec_ref(v___y_4220_);
lean_dec(v___y_4219_);
lean_dec_ref(v___y_4218_);
lean_dec(v___y_4217_);
lean_dec_ref(v___y_4216_);
lean_dec(v___y_4215_);
lean_dec_ref(v___y_4214_);
lean_dec(v___y_4213_);
lean_dec_ref(v___y_4211_);
return v_res_4223_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Solvers_mkAction___lam__1(lean_object* v_a_4224_, lean_object* v___f_4225_, lean_object* v___y_4226_, lean_object* v___y_4227_, lean_object* v___y_4228_, lean_object* v___y_4229_, lean_object* v___y_4230_, lean_object* v___y_4231_, lean_object* v___y_4232_, lean_object* v___y_4233_, lean_object* v___y_4234_, lean_object* v___y_4235_, lean_object* v___y_4236_, lean_object* v___y_4237_){
_start:
{
return l_Lean_Meta_Grind_Action_andThen(v_a_4224_, v___f_4225_, v___y_4226_, v___y_4227_, v___y_4228_, v___y_4229_, v___y_4230_, v___y_4231_, v___y_4232_, v___y_4233_, v___y_4234_, v___y_4235_, v___y_4236_, v___y_4237_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Solvers_mkAction___lam__1___boxed(lean_object* v_a_4241_, lean_object* v___f_4242_, lean_object* v___y_4243_, lean_object* v___y_4244_, lean_object* v___y_4245_, lean_object* v___y_4246_, lean_object* v___y_4247_, lean_object* v___y_4248_, lean_object* v___y_4249_, lean_object* v___y_4250_, lean_object* v___y_4251_, lean_object* v___y_4252_, lean_object* v___y_4253_, lean_object* v___y_4254_, lean_object* v___y_4255_){
_start:
{
lean_object* v_res_4256_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_mkAction___lam__1(v_a_4241_, v___f_4242_, v___y_4243_, v___y_4244_, v___y_4245_, v___y_4246_, v___y_4247_, v___y_4248_, v___y_4249_, v___y_4250_, v___y_4251_, v___y_4252_, v___y_4253_, v___y_4254_);
v_res_4256_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4256_, 0, _res.v0);
}
lean_dec(v___y_4254_);
lean_dec_ref(v___y_4253_);
lean_dec(v___y_4252_);
lean_dec_ref(v___y_4251_);
lean_dec(v___y_4250_);
lean_dec_ref(v___y_4249_);
lean_dec(v___y_4248_);
lean_dec_ref(v___y_4247_);
lean_dec(v___y_4246_);
return v_res_4256_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_Solvers_mkAction(){
_start:
{
lean_object* v___f_4259_; lean_object* v___y_4260_; uint8_t v___y_4261_; 
v___f_4259_ = ((lean_object*)(l_Lean_Meta_Grind_Solvers_mkAction___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_mkActionCore();
v___y_4260_ = _res.v0;
v___y_4261_ = _res.v1;
}
if (v___y_4261_ == 0)
{
lean_object* v___f_4262_; uint8_t v_tag_4263_; 
v___f_4262_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_Solvers_mkAction___lam__1___boxed), 15, 2);
lean_closure_set(v___f_4262_, 0, v___y_4260_);
lean_closure_set(v___f_4262_, 1, v___f_4259_);
v_tag_4263_ = 0;
struct lean_results_1 _res = {v___f_4262_, v_tag_4263_};
return _res;
}
else
{
struct lean_results_1 _res = {v___y_4260_, v___y_4261_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_Solvers_mkAction___boxed(lean_object* v_a_4264_){
_start:
{
lean_object* v_res_4265_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_Solvers_mkAction();
v_res_4265_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_4265_, 0, _res.v0);
}
return v_res_4265_;
}
}
lean_object* runtime_initialize_Init_Grind_Lemmas(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Action(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_CasesMatch(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Injection(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Core(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_MarkAccessible(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Relevance(uint8_t builtin);
lean_object* runtime_initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* runtime_initialize_Init_Grind_Util(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_Intro(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Action(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_CasesMatch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Injection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_MarkAccessible(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Relevance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Lean_Meta_Grind_instInhabitedIntroResult_default = _init_l_Lean_Meta_Grind_instInhabitedIntroResult_default();
lean_mark_persistent(l_Lean_Meta_Grind_instInhabitedIntroResult_default);
l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_instInhabitedIntroResult = _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_instInhabitedIntroResult();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_instInhabitedIntroResult);
l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_hugeNumber = _init_l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_hugeNumber();
lean_mark_persistent(l___private_Lean_Meta_Tactic_Grind_Intro_0__Lean_Meta_Grind_Action_hugeNumber);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_Intro(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind_Lemmas(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Action(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Apply(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Util(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_CasesMatch(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Injection(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Core(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Simp(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_MarkAccessible(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Anchor(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_Relevance(uint8_t builtin);
lean_object* initialize_Init_Data_List_MapIdx(uint8_t builtin);
lean_object* initialize_Init_Grind_Util(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_Intro(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind_Lemmas(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Action(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Apply(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_CasesMatch(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Injection(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Core(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Simp(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_MarkAccessible(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Anchor(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_Relevance(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Data_List_MapIdx(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init_Grind_Util(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_Intro(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_Intro(builtin);
}
#ifdef __cplusplus
}
#endif
