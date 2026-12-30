// Lean compiler output
// Module: Lean.Meta.Tactic.Grind.MatchCond
// Imports: import Init.Grind import Lean.Meta.Tactic.Contradiction import Lean.Meta.Tactic.Grind.ProveEq public import Lean.Meta.Tactic.Grind.PropagatorAttr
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
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Lean_Expr_cleanupAnnotations(lean_object*);
uint8_t l_Lean_Expr_isApp(lean_object*);
lean_object* l_Lean_Expr_appFnCleanup___redArg(lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_isConstOf(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasLooseBVars(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* lean_array_fget_borrowed(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkApp4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_mkApp3(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
size_t lean_ptr_addr(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* l_Lean_Expr_forallE___override(lean_object*, lean_object*, lean_object*, uint8_t);
uint8_t l_Lean_instBEqBinderInfo_beq(uint8_t, uint8_t);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Meta_mkLambdaFVars(lean_object*, lean_object*, uint8_t, uint8_t, uint8_t, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_shareCommon(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_name_append_index_after(lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Name_isAnonymous(lean_object*);
lean_object* l_Lean_Environment_setExporting(lean_object*, uint8_t);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_MessageData_ofConstName(lean_object*, uint8_t);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_MessageData_note(lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
uint8_t l_Lean_isPrivateName(lean_object*);
lean_object* lean_array_fget(lean_object*, lean_object*);
extern lean_object* l_Lean_unknownIdentifierMessageTag;
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Expr_getAppFn(lean_object*);
uint8_t l_Lean_Expr_isMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getRootENode___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isConstructorApp_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_name_eq(lean_object*, lean_object*);
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
lean_object* l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_set(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_forallMetaTelescope(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkGenDiseqMask(lean_object*);
lean_object* l_Array_toSubarray___redArg(lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
struct lean_results_1 l_Lean_Meta_isExprDefEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_proveEq_x3f(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_proveHEq_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_isDefEqD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_PersistentArray_push___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasExprMVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqv___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_mkEqTrueProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkOfEqTrueCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_hasAssignableMVar(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_mkEqTrueCore(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_pushEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_isEqTrue___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(lean_object*, lean_object*);
uint8_t l_Lean_Expr_isBVar(lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerParent___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_normLitValue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_updateLastTag(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkNot(lean_object*);
struct lean_results_1 l_Lean_Meta_mkDecideProof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_app___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getFalseExpr___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_mkNoConfusion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_whnfD(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_hasSameType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_eq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_grind_mk_heq_proof(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkHEqTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqOfHEq(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_getRootENode_x3f___redArg(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_getConfig___redArg(lean_object*);
struct lean_results_1 l_Lean_Meta_Sym_reportIssue(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_closeGoal(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "Eq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__0_value),LEAN_SCALAR_PTR_LITERAL(143, 37, 101, 248, 9, 246, 191, 223)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "HEq"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__2_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__2_value),LEAN_SCALAR_PTR_LITERAL(67, 180, 169, 191, 74, 196, 152, 188)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__3 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__3_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg(lean_object*);
static const lean_array_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f_spec__0(lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__0_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__1_value;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__3;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_replaceLhss(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_replaceLhss___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg(lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "x"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(243, 101, 181, 186, 114, 114, 131, 189)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__1_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "ty"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___closed__0_value;
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(73, 30, 115, 12, 44, 231, 45, 94)}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___closed__1 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__2___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0_value;
static const lean_string_object l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__1 = (const lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__1_value;
static const lean_string_object l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Grind"};
static const lean_object* l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__2_value;
static const lean_string_object l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "MatchCond"};
static const lean_object* l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__3 = (const lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__3_value;
static const lean_ctor_object l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__1_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4_value_aux_0),((lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__2_value),LEAN_SCALAR_PTR_LITERAL(116, 4, 170, 185, 29, 24, 60, 188)}};
static const lean_ctor_object l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4_value_aux_1),((lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__3_value),LEAN_SCALAR_PTR_LITERAL(109, 233, 187, 249, 156, 65, 204, 232)}};
static const lean_object* l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4 = (const lean_object*)&l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg___closed__0 = (const lean_object*)&l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___lam__0(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___closed__0 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___closed__0_value;
static const lean_array_object l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___closed__1 = (const lean_object*)&l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "grind"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__0_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "debug"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__1 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__1_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "matchCond"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__2 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__2_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3_value_aux_1),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(181, 170, 56, 23, 185, 62, 169, 45)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3_value;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__4 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__4_value;
static const lean_ctor_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__4_value),LEAN_SCALAR_PTR_LITERAL(212, 145, 141, 177, 67, 149, 127, 197)}};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__5 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__5_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "satifised"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__7 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__7_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__8;
static const lean_string_object l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "\nthe following equality is false"};
static const lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__9 = (const lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__9_value;
static lean_once_cell_t l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__10;
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1(uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = "A private declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 79, .m_capacity = 79, .m_length = 78, .m_data = "` (from the current module) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "A public declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 68, .m_capacity = 68, .m_length = 67, .m_data = "` exists but is imported privately; consider adding `public import "};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "`."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "A declaration `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = "` exists in the private scope of `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 56, .m_capacity = 56, .m_length = 55, .m_data = "`, which is accessible here through `import all`, but `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 66, .m_capacity = 66, .m_length = 65, .m_data = "` does not export it, so it cannot be accessed in a public scope."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "` (from `"};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25;
static const lean_string_object l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 54, .m_capacity = 54, .m_length = 53, .m_data = "`) exists but would need to be public to access here."};
static const lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26 = (const lean_object*)&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26_value;
static lean_once_cell_t l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27;
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "Unknown constant `"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__0 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__0_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__1;
static const lean_string_object l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "`"};
static const lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__2 = (const lean_object*)&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__2_value;
static lean_once_cell_t l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___closed__0_value;
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___boxed(lean_object**);
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 42, .m_capacity = 42, .m_length = 41, .m_data = "found term that has not been internalized"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__0 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__0_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__1;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "\nwhile trying to construct a proof for `MatchCond`"};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__2 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__2_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__3;
static const lean_string_object l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "go\?: "};
static const lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__4 = (const lean_object*)&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__4_value;
static lean_once_cell_t l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__1___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = ">>> "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0(lean_object*, lean_object*, uint8_t, lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f___lam__0(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___boxed(lean_object**);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_tryToProveFalse___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_tryToProveFalse___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "proveFalse"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(223, 115, 241, 203, 181, 236, 81, 221)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value_aux_0),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(92, 174, 15, 22, 76, 124, 59, 78)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value_aux_1),((lean_object*)&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__2_value),LEAN_SCALAR_PTR_LITERAL(181, 170, 56, 23, 185, 62, 169, 45)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value_aux_2),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(234, 57, 131, 114, 246, 81, 253, 136)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " =\?= "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__5;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_tryToProveFalse___lam__1(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_tryToProveFalse___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_Lean_Meta_Grind_tryToProveFalse___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_Grind_tryToProveFalse___lam__0___boxed, .m_arity = 13, .m_num_fixed = 1, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1_value)} };
static const lean_object* l_Lean_Meta_Grind_tryToProveFalse___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_tryToProveFalse___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_tryToProveFalse(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_tryToProveFalse___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Meta_Grind_propagateMatchCondUp___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 30, .m_capacity = 30, .m_length = 29, .m_data = "failed to construct proof for"};
static const lean_object* l_Lean_Meta_Grind_propagateMatchCondUp___closed__0 = (const lean_object*)&l_Lean_Meta_Grind_propagateMatchCondUp___closed__0_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateMatchCondUp___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateMatchCondUp___closed__1;
static const lean_string_object l_Lean_Meta_Grind_propagateMatchCondUp___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "visiting"};
static const lean_object* l_Lean_Meta_Grind_propagateMatchCondUp___closed__2 = (const lean_object*)&l_Lean_Meta_Grind_propagateMatchCondUp___closed__2_value;
static lean_once_cell_t l_Lean_Meta_Grind_propagateMatchCondUp___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Meta_Grind_propagateMatchCondUp___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateMatchCondUp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateMatchCondUp___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondUp___regBuiltin_Lean_Meta_Grind_propagateMatchCondUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_1804808425____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondUp___regBuiltin_Lean_Meta_Grind_propagateMatchCondUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_1804808425____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateMatchCondDown(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateMatchCondDown___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondDown___regBuiltin_Lean_Meta_Grind_propagateMatchCondDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_2992396906____hygCtx___hyg_9_();
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondDown___regBuiltin_Lean_Meta_Grind_propagateMatchCondDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_2992396906____hygCtx___hyg_9____boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f(lean_object* v_e_7_){
_start:
{
lean_object* v___x_8_; uint8_t v___x_9_; 
v___x_8_ = l_Lean_Expr_cleanupAnnotations(v_e_7_);
v___x_9_ = l_Lean_Expr_isApp(v___x_8_);
if (v___x_9_ == 0)
{
lean_object* v___x_10_; 
lean_dec_ref(v___x_8_);
v___x_10_ = lean_box(0);
return v___x_10_;
}
else
{
lean_object* v___x_11_; uint8_t v___x_12_; 
v___x_11_ = l_Lean_Expr_appFnCleanup___redArg(v___x_8_);
v___x_12_ = l_Lean_Expr_isApp(v___x_11_);
if (v___x_12_ == 0)
{
lean_object* v___x_13_; 
lean_dec_ref(v___x_11_);
lean_dec_ref(v___x_8_);
v___x_13_ = lean_box(0);
return v___x_13_;
}
else
{
lean_object* v___x_14_; uint8_t v___x_15_; 
v___x_14_ = l_Lean_Expr_appFnCleanup___redArg(v___x_11_);
v___x_15_ = l_Lean_Expr_isApp(v___x_14_);
if (v___x_15_ == 0)
{
lean_object* v___x_16_; 
lean_dec_ref(v___x_14_);
lean_dec_ref(v___x_11_);
lean_dec_ref(v___x_8_);
v___x_16_ = lean_box(0);
return v___x_16_;
}
else
{
lean_object* v_arg_17_; lean_object* v___x_18_; lean_object* v___x_19_; uint8_t v___x_20_; 
v_arg_17_ = lean_ctor_get(v___x_8_, 1);
lean_inc_ref(v_arg_17_);
lean_dec_ref(v___x_8_);
v___x_18_ = l_Lean_Expr_appFnCleanup___redArg(v___x_14_);
v___x_19_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__1));
v___x_20_ = l_Lean_Expr_isConstOf(v___x_18_, v___x_19_);
if (v___x_20_ == 0)
{
uint8_t v___x_21_; 
lean_dec_ref(v___x_11_);
v___x_21_ = l_Lean_Expr_isApp(v___x_18_);
if (v___x_21_ == 0)
{
lean_object* v___x_22_; 
lean_dec_ref(v___x_18_);
lean_dec_ref(v_arg_17_);
lean_dec_ref(v___x_14_);
v___x_22_ = lean_box(0);
return v___x_22_;
}
else
{
lean_object* v___x_23_; lean_object* v___x_24_; uint8_t v___x_25_; 
v___x_23_ = l_Lean_Expr_appFnCleanup___redArg(v___x_18_);
v___x_24_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__3));
v___x_25_ = l_Lean_Expr_isConstOf(v___x_23_, v___x_24_);
lean_dec_ref(v___x_23_);
if (v___x_25_ == 0)
{
lean_object* v___x_26_; 
lean_dec_ref(v___x_18_);
lean_dec_ref(v_arg_17_);
lean_dec_ref(v___x_14_);
v___x_26_ = lean_box(0);
return v___x_26_;
}
else
{
lean_object* v_arg_27_; lean_object* v_arg_28_; lean_object* v___x_29_; lean_object* v___x_30_; lean_object* v___x_31_; lean_object* v___x_32_; 
v_arg_27_ = lean_ctor_get(v___x_14_, 1);
lean_inc_ref(v_arg_27_);
lean_dec_ref(v___x_14_);
v_arg_28_ = lean_ctor_get(v___x_18_, 1);
lean_inc_ref(v_arg_28_);
lean_dec_ref(v___x_18_);
v___x_29_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_29_, 0, v_arg_28_);
v___x_30_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_30_, 0, v_arg_27_);
lean_ctor_set(v___x_30_, 1, v_arg_17_);
v___x_31_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_31_, 0, v___x_29_);
lean_ctor_set(v___x_31_, 1, v___x_30_);
v___x_32_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_32_, 0, v___x_31_);
return v___x_32_;
}
}
}
else
{
lean_object* v_arg_33_; lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; 
lean_dec_ref(v___x_18_);
lean_dec_ref(v___x_14_);
v_arg_33_ = lean_ctor_get(v___x_11_, 1);
lean_inc_ref(v_arg_33_);
lean_dec_ref(v___x_11_);
v___x_34_ = lean_box(0);
v___x_35_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_35_, 0, v_arg_33_);
lean_ctor_set(v___x_35_, 1, v_arg_17_);
v___x_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_34_);
lean_ctor_set(v___x_36_, 1, v___x_35_);
v___x_37_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_37_, 0, v___x_36_);
return v___x_37_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___boxed(lean_object* v_e_38_){
_start:
{
lean_object* v_res_39_; 
v_res_39_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f(v_e_38_);
lean_dec_ref(v_e_38_);
return v_res_39_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg___lam__0(lean_object* v_body_40_, lean_object* v___x_41_, lean_object* v_____r_42_, lean_object* v_r_43_){
_start:
{
lean_object* v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; 
v___x_44_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_44_, 0, v_r_43_);
lean_ctor_set(v___x_44_, 1, v_body_40_);
v___x_45_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_45_, 0, v___x_41_);
lean_ctor_set(v___x_45_, 1, v___x_44_);
v___x_46_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_46_, 0, v___x_45_);
return v___x_46_;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg(lean_object* v_a_47_){
_start:
{
lean_object* v___y_49_; lean_object* v_snd_53_; lean_object* v___x_55_; uint8_t v_isShared_56_; uint8_t v_isSharedCheck_96_; 
v_snd_53_ = lean_ctor_get(v_a_47_, 1);
v_isSharedCheck_96_ = !lean_is_exclusive(v_a_47_);
if (v_isSharedCheck_96_ == 0)
{
lean_object* v_unused_97_; 
v_unused_97_ = lean_ctor_get(v_a_47_, 0);
lean_dec(v_unused_97_);
v___x_55_ = v_a_47_;
v_isShared_56_ = v_isSharedCheck_96_;
goto v_resetjp_54_;
}
else
{
lean_inc(v_snd_53_);
lean_dec(v_a_47_);
v___x_55_ = lean_box(0);
v_isShared_56_ = v_isSharedCheck_96_;
goto v_resetjp_54_;
}
v___jp_48_:
{
if (lean_ptr_tag(v___y_49_) == 0)
{
lean_object* v_a_50_; 
v_a_50_ = lean_ctor_get(v___y_49_, 0);
lean_inc(v_a_50_);
lean_dec_ref_known(v___y_49_, 1);
return v_a_50_;
}
else
{
lean_object* v_a_51_; 
v_a_51_ = lean_ctor_get(v___y_49_, 0);
lean_inc(v_a_51_);
lean_dec_ref_known(v___y_49_, 1);
v_a_47_ = v_a_51_;
goto _start;
}
}
v_resetjp_54_:
{
lean_object* v_snd_57_; 
v_snd_57_ = lean_ctor_get(v_snd_53_, 1);
lean_inc(v_snd_57_);
if (lean_obj_tag(v_snd_57_) == 7)
{
lean_object* v_fst_58_; lean_object* v_binderType_59_; lean_object* v_body_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
lean_del_object(v___x_55_);
v_fst_58_ = lean_ctor_get(v_snd_53_, 0);
lean_inc(v_fst_58_);
lean_dec(v_snd_53_);
v_binderType_59_ = lean_ctor_get(v_snd_57_, 1);
lean_inc_ref(v_binderType_59_);
v_body_60_ = lean_ctor_get(v_snd_57_, 2);
lean_inc_ref(v_body_60_);
lean_dec_ref_known(v_snd_57_, 3);
v___x_61_ = lean_box(0);
v___x_62_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f(v_binderType_59_);
lean_dec_ref(v_binderType_59_);
if (lean_obj_tag(v___x_62_) == 1)
{
lean_object* v_val_63_; lean_object* v_snd_64_; lean_object* v_fst_65_; lean_object* v_fst_66_; lean_object* v___x_68_; uint8_t v_isShared_69_; uint8_t v_isSharedCheck_79_; 
v_val_63_ = lean_ctor_get(v___x_62_, 0);
lean_inc(v_val_63_);
lean_dec_ref_known(v___x_62_, 1);
v_snd_64_ = lean_ctor_get(v_val_63_, 1);
lean_inc(v_snd_64_);
v_fst_65_ = lean_ctor_get(v_val_63_, 0);
lean_inc(v_fst_65_);
lean_dec(v_val_63_);
v_fst_66_ = lean_ctor_get(v_snd_64_, 0);
v_isSharedCheck_79_ = !lean_is_exclusive(v_snd_64_);
if (v_isSharedCheck_79_ == 0)
{
lean_object* v_unused_80_; 
v_unused_80_ = lean_ctor_get(v_snd_64_, 1);
lean_dec(v_unused_80_);
v___x_68_ = v_snd_64_;
v_isShared_69_ = v_isSharedCheck_79_;
goto v_resetjp_67_;
}
else
{
lean_inc(v_fst_66_);
lean_dec(v_snd_64_);
v___x_68_ = lean_box(0);
v_isShared_69_ = v_isSharedCheck_79_;
goto v_resetjp_67_;
}
v_resetjp_67_:
{
uint8_t v___x_70_; 
v___x_70_ = l_Lean_Expr_hasLooseBVars(v_fst_66_);
if (v___x_70_ == 0)
{
lean_object* v___x_72_; 
if (v_isShared_69_ == 0)
{
lean_ctor_set(v___x_68_, 1, v_fst_65_);
v___x_72_ = v___x_68_;
goto v_reusejp_71_;
}
else
{
lean_object* v_reuseFailAlloc_76_; 
v_reuseFailAlloc_76_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_76_, 0, v_fst_66_);
lean_ctor_set(v_reuseFailAlloc_76_, 1, v_fst_65_);
v___x_72_ = v_reuseFailAlloc_76_;
goto v_reusejp_71_;
}
v_reusejp_71_:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_73_ = lean_array_push(v_fst_58_, v___x_72_);
v___x_74_ = lean_box(0);
v___x_75_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg___lam__0(v_body_60_, v___x_61_, v___x_74_, v___x_73_);
v___y_49_ = v___x_75_;
goto v___jp_48_;
}
}
else
{
lean_object* v___x_77_; lean_object* v___x_78_; 
lean_del_object(v___x_68_);
lean_dec(v_fst_66_);
lean_dec(v_fst_65_);
v___x_77_ = lean_box(0);
v___x_78_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg___lam__0(v_body_60_, v___x_61_, v___x_77_, v_fst_58_);
v___y_49_ = v___x_78_;
goto v___jp_48_;
}
}
}
else
{
lean_object* v___x_81_; lean_object* v___x_82_; 
lean_dec(v___x_62_);
v___x_81_ = lean_box(0);
v___x_82_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg___lam__0(v_body_60_, v___x_61_, v___x_81_, v_fst_58_);
v___y_49_ = v___x_82_;
goto v___jp_48_;
}
}
else
{
lean_object* v_fst_83_; lean_object* v___x_85_; uint8_t v_isShared_86_; uint8_t v_isSharedCheck_94_; 
v_fst_83_ = lean_ctor_get(v_snd_53_, 0);
v_isSharedCheck_94_ = !lean_is_exclusive(v_snd_53_);
if (v_isSharedCheck_94_ == 0)
{
lean_object* v_unused_95_; 
v_unused_95_ = lean_ctor_get(v_snd_53_, 1);
lean_dec(v_unused_95_);
v___x_85_ = v_snd_53_;
v_isShared_86_ = v_isSharedCheck_94_;
goto v_resetjp_84_;
}
else
{
lean_inc(v_fst_83_);
lean_dec(v_snd_53_);
v___x_85_ = lean_box(0);
v_isShared_86_ = v_isSharedCheck_94_;
goto v_resetjp_84_;
}
v_resetjp_84_:
{
lean_object* v___x_87_; lean_object* v___x_89_; 
lean_inc(v_fst_83_);
v___x_87_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_87_, 0, v_fst_83_);
if (v_isShared_86_ == 0)
{
v___x_89_ = v___x_85_;
goto v_reusejp_88_;
}
else
{
lean_object* v_reuseFailAlloc_93_; 
v_reuseFailAlloc_93_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_93_, 0, v_fst_83_);
lean_ctor_set(v_reuseFailAlloc_93_, 1, v_snd_57_);
v___x_89_ = v_reuseFailAlloc_93_;
goto v_reusejp_88_;
}
v_reusejp_88_:
{
lean_object* v___x_91_; 
if (v_isShared_56_ == 0)
{
lean_ctor_set(v___x_55_, 1, v___x_89_);
lean_ctor_set(v___x_55_, 0, v___x_87_);
v___x_91_ = v___x_55_;
goto v_reusejp_90_;
}
else
{
lean_object* v_reuseFailAlloc_92_; 
v_reuseFailAlloc_92_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_92_, 0, v___x_87_);
lean_ctor_set(v_reuseFailAlloc_92_, 1, v___x_89_);
v___x_91_ = v_reuseFailAlloc_92_;
goto v_reusejp_90_;
}
v_reusejp_90_:
{
return v___x_91_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss(lean_object* v_e_100_){
_start:
{
lean_object* v_r_101_; lean_object* v___x_102_; lean_object* v___x_103_; lean_object* v___x_104_; lean_object* v___x_105_; lean_object* v_fst_106_; 
v_r_101_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss___closed__0));
v___x_102_ = lean_box(0);
v___x_103_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_103_, 0, v_r_101_);
lean_ctor_set(v___x_103_, 1, v_e_100_);
v___x_104_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_104_, 0, v___x_102_);
lean_ctor_set(v___x_104_, 1, v___x_103_);
v___x_105_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg(v___x_104_);
v_fst_106_ = lean_ctor_get(v___x_105_, 0);
if (!lean_is_scalar(v_fst_106_))
{
lean_object* v_val_109_; 
lean_inc_ref(v_fst_106_);
lean_dec_ref(v___x_105_);
v_val_109_ = lean_ctor_get(v_fst_106_, 0);
lean_inc(v_val_109_);
lean_dec_ref_known(v_fst_106_, 1);
return v_val_109_;
}
else
{
lean_object* v_snd_107_; lean_object* v_fst_108_; 
v_snd_107_ = lean_ctor_get(v___x_105_, 1);
lean_inc(v_snd_107_);
lean_dec_ref(v___x_105_);
v_fst_108_ = lean_ctor_get(v_snd_107_, 0);
lean_inc(v_fst_108_);
lean_dec(v_snd_107_);
return v_fst_108_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0(lean_object* v_inst_110_, lean_object* v_a_111_){
_start:
{
lean_object* v___x_112_; 
v___x_112_ = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss_spec__0___redArg(v_a_111_);
return v___x_112_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f_spec__0(lean_object* v_msg_113_){
_start:
{
lean_object* v___x_114_; lean_object* v___x_115_; 
v___x_114_ = l_Lean_instInhabitedExpr;
v___x_115_ = lean_panic_fn_borrowed(v___x_114_, v_msg_113_);
return v___x_115_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__3(void){
_start:
{
lean_object* v___x_119_; lean_object* v___x_120_; lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; 
v___x_119_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__2));
v___x_120_ = lean_unsigned_to_nat(14u);
v___x_121_ = lean_unsigned_to_nat(22u);
v___x_122_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__1));
v___x_123_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__0));
v___x_124_ = l_mkPanicMessageWithDecl(v___x_123_, v___x_122_, v___x_121_, v___x_120_, v___x_119_);
return v___x_124_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f(lean_object* v_e_125_, lean_object* v_lhsNew_126_, lean_object* v_ty_x3f_127_){
_start:
{
lean_object* v___x_128_; uint8_t v___x_129_; 
v___x_128_ = l_Lean_Expr_cleanupAnnotations(v_e_125_);
v___x_129_ = l_Lean_Expr_isApp(v___x_128_);
if (v___x_129_ == 0)
{
lean_object* v___x_130_; 
lean_dec_ref(v___x_128_);
lean_dec(v_ty_x3f_127_);
lean_dec_ref(v_lhsNew_126_);
v___x_130_ = lean_box(0);
return v___x_130_;
}
else
{
lean_object* v___x_131_; uint8_t v___x_132_; 
v___x_131_ = l_Lean_Expr_appFnCleanup___redArg(v___x_128_);
v___x_132_ = l_Lean_Expr_isApp(v___x_131_);
if (v___x_132_ == 0)
{
lean_object* v___x_133_; 
lean_dec_ref(v___x_131_);
lean_dec_ref(v___x_128_);
lean_dec(v_ty_x3f_127_);
lean_dec_ref(v_lhsNew_126_);
v___x_133_ = lean_box(0);
return v___x_133_;
}
else
{
lean_object* v___x_134_; uint8_t v___x_135_; 
v___x_134_ = l_Lean_Expr_appFnCleanup___redArg(v___x_131_);
v___x_135_ = l_Lean_Expr_isApp(v___x_134_);
if (v___x_135_ == 0)
{
lean_object* v___x_136_; 
lean_dec_ref(v___x_134_);
lean_dec_ref(v___x_131_);
lean_dec_ref(v___x_128_);
lean_dec(v_ty_x3f_127_);
lean_dec_ref(v_lhsNew_126_);
v___x_136_ = lean_box(0);
return v___x_136_;
}
else
{
lean_object* v_arg_137_; lean_object* v_arg_138_; lean_object* v_arg_139_; lean_object* v___x_140_; lean_object* v___x_141_; uint8_t v___x_142_; 
v_arg_137_ = lean_ctor_get(v___x_128_, 1);
lean_inc_ref(v_arg_137_);
lean_dec_ref(v___x_128_);
v_arg_138_ = lean_ctor_get(v___x_131_, 1);
lean_inc_ref(v_arg_138_);
lean_dec_ref(v___x_131_);
v_arg_139_ = lean_ctor_get(v___x_134_, 1);
lean_inc_ref(v_arg_139_);
v___x_140_ = l_Lean_Expr_appFnCleanup___redArg(v___x_134_);
lean_dec_ref(v___x_134_);
v___x_141_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__1));
v___x_142_ = l_Lean_Expr_isConstOf(v___x_140_, v___x_141_);
if (v___x_142_ == 0)
{
uint8_t v___x_143_; 
v___x_143_ = l_Lean_Expr_isApp(v___x_140_);
if (v___x_143_ == 0)
{
lean_object* v___x_144_; 
lean_dec_ref(v___x_140_);
lean_dec_ref(v_arg_139_);
lean_dec_ref(v_arg_138_);
lean_dec_ref(v_arg_137_);
lean_dec(v_ty_x3f_127_);
lean_dec_ref(v_lhsNew_126_);
v___x_144_ = lean_box(0);
return v___x_144_;
}
else
{
lean_object* v___x_145_; lean_object* v___y_147_; lean_object* v___x_150_; uint8_t v___x_151_; 
v___x_145_ = l_Lean_Expr_appFnCleanup___redArg(v___x_140_);
lean_dec_ref(v___x_140_);
v___x_150_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f___closed__3));
v___x_151_ = l_Lean_Expr_isConstOf(v___x_145_, v___x_150_);
if (v___x_151_ == 0)
{
lean_object* v___x_152_; 
lean_dec_ref(v___x_145_);
lean_dec_ref(v_arg_139_);
lean_dec_ref(v_arg_138_);
lean_dec_ref(v_arg_137_);
lean_dec(v_ty_x3f_127_);
lean_dec_ref(v_lhsNew_126_);
v___x_152_ = lean_box(0);
return v___x_152_;
}
else
{
uint8_t v___x_153_; 
v___x_153_ = l_Lean_Expr_hasLooseBVars(v_arg_139_);
lean_dec_ref(v_arg_139_);
if (v___x_153_ == 0)
{
if (!lean_is_scalar(v_ty_x3f_127_))
{
lean_object* v_val_156_; 
v_val_156_ = lean_ctor_get(v_ty_x3f_127_, 0);
lean_inc(v_val_156_);
lean_dec_ref_known(v_ty_x3f_127_, 1);
v___y_147_ = v_val_156_;
goto v___jp_146_;
}
else
{
lean_object* v___x_154_; lean_object* v___x_155_; 
v___x_154_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__3, &l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___closed__3);
v___x_155_ = l_panic___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f_spec__0(v___x_154_);
v___y_147_ = v___x_155_;
goto v___jp_146_;
}
}
else
{
lean_object* v___x_157_; 
lean_dec_ref(v___x_145_);
lean_dec_ref(v_arg_138_);
lean_dec_ref(v_arg_137_);
lean_dec(v_ty_x3f_127_);
lean_dec_ref(v_lhsNew_126_);
v___x_157_ = lean_box(0);
return v___x_157_;
}
}
v___jp_146_:
{
lean_object* v___x_148_; lean_object* v___x_149_; 
v___x_148_ = l_Lean_mkApp4(v___x_145_, v___y_147_, v_lhsNew_126_, v_arg_138_, v_arg_137_);
v___x_149_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_149_, 0, v___x_148_);
return v___x_149_;
}
}
}
else
{
uint8_t v___x_158_; 
lean_dec(v_ty_x3f_127_);
v___x_158_ = l_Lean_Expr_hasLooseBVars(v_arg_138_);
lean_dec_ref(v_arg_138_);
if (v___x_158_ == 0)
{
lean_object* v___x_159_; lean_object* v___x_160_; 
v___x_159_ = l_Lean_mkApp3(v___x_140_, v_arg_139_, v_lhsNew_126_, v_arg_137_);
v___x_160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_160_, 0, v___x_159_);
return v___x_160_;
}
else
{
lean_object* v___x_161_; 
lean_dec_ref(v___x_140_);
lean_dec_ref(v_arg_139_);
lean_dec_ref(v_arg_137_);
lean_dec_ref(v_lhsNew_126_);
v___x_161_ = lean_box(0);
return v___x_161_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f___boxed(lean_object* v_e_162_, lean_object* v_lhsNew_163_, lean_object* v_ty_x3f_164_){
_start:
{
lean_object* v_res_165_; 
v_res_165_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f(v_e_162_, v_lhsNew_163_, v_ty_x3f_164_);
lean_dec_ref(v_e_162_);
return v_res_165_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_replaceLhss(lean_object* v_xs_166_, lean_object* v_tys_167_, lean_object* v_e_168_, lean_object* v_i_169_){
_start:
{
if (lean_ptr_tag(v_e_168_) == 7)
{
lean_object* v_binderName_170_; lean_object* v_binderType_171_; lean_object* v_body_172_; uint8_t v_binderInfo_173_; lean_object* v___x_174_; uint8_t v___x_175_; 
v_binderName_170_ = lean_ctor_get(v_e_168_, 0);
v_binderType_171_ = lean_ctor_get(v_e_168_, 1);
v_body_172_ = lean_ctor_get(v_e_168_, 2);
v_binderInfo_173_ = lean_ctor_get_uint8(v_e_168_, sizeof(void*)*3 + 8);
v___x_174_ = lean_array_get_size(v_xs_166_);
v___x_175_ = lean_nat_dec_lt(v_i_169_, v___x_174_);
if (v___x_175_ == 0)
{
return v_e_168_;
}
else
{
lean_object* v___x_176_; lean_object* v___x_177_; lean_object* v___x_178_; lean_object* v___x_179_; 
v___x_176_ = lean_box(0);
v___x_177_ = lean_array_fget_borrowed(v_xs_166_, v_i_169_);
v___x_178_ = lean_array_get_borrowed(v___x_176_, v_tys_167_, v_i_169_);
lean_inc(v___x_178_);
lean_inc(v___x_177_);
v___x_179_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_replaceLhs_x3f(v_binderType_171_, v___x_177_, v___x_178_);
if (lean_obj_tag(v___x_179_) == 1)
{
lean_object* v_val_180_; lean_object* v___x_181_; lean_object* v___x_182_; lean_object* v___x_183_; size_t v___x_184_; size_t v___x_185_; uint8_t v___x_186_; 
v_val_180_ = lean_ctor_get(v___x_179_, 0);
lean_inc(v_val_180_);
lean_dec_ref_known(v___x_179_, 1);
v___x_181_ = lean_unsigned_to_nat(1u);
v___x_182_ = lean_nat_add(v_i_169_, v___x_181_);
lean_inc_ref(v_body_172_);
v___x_183_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_replaceLhss(v_xs_166_, v_tys_167_, v_body_172_, v___x_182_);
lean_dec(v___x_182_);
v___x_184_ = lean_ptr_addr(v_binderType_171_);
v___x_185_ = lean_ptr_addr(v_val_180_);
v___x_186_ = lean_usize_dec_eq(v___x_184_, v___x_185_);
if (v___x_186_ == 0)
{
lean_object* v___x_187_; 
lean_inc(v_binderName_170_);
lean_dec_ref_known(v_e_168_, 3);
v___x_187_ = l_Lean_Expr_forallE___override(v_binderName_170_, v_val_180_, v___x_183_, v_binderInfo_173_);
return v___x_187_;
}
else
{
size_t v___x_188_; size_t v___x_189_; uint8_t v___x_190_; 
v___x_188_ = lean_ptr_addr(v_body_172_);
v___x_189_ = lean_ptr_addr(v___x_183_);
v___x_190_ = lean_usize_dec_eq(v___x_188_, v___x_189_);
if (v___x_190_ == 0)
{
lean_object* v___x_191_; 
lean_inc(v_binderName_170_);
lean_dec_ref_known(v_e_168_, 3);
v___x_191_ = l_Lean_Expr_forallE___override(v_binderName_170_, v_val_180_, v___x_183_, v_binderInfo_173_);
return v___x_191_;
}
else
{
uint8_t v___x_192_; 
v___x_192_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_173_, v_binderInfo_173_);
if (v___x_192_ == 0)
{
lean_object* v___x_193_; 
lean_inc(v_binderName_170_);
lean_dec_ref_known(v_e_168_, 3);
v___x_193_ = l_Lean_Expr_forallE___override(v_binderName_170_, v_val_180_, v___x_183_, v_binderInfo_173_);
return v___x_193_;
}
else
{
lean_dec_ref(v___x_183_);
lean_dec(v_val_180_);
return v_e_168_;
}
}
}
}
else
{
lean_object* v___x_194_; size_t v___x_195_; size_t v___x_196_; uint8_t v___x_197_; 
lean_dec(v___x_179_);
lean_inc_ref(v_body_172_);
v___x_194_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_replaceLhss(v_xs_166_, v_tys_167_, v_body_172_, v_i_169_);
v___x_195_ = lean_ptr_addr(v_binderType_171_);
v___x_196_ = lean_ptr_addr(v_binderType_171_);
v___x_197_ = lean_usize_dec_eq(v___x_195_, v___x_196_);
if (v___x_197_ == 0)
{
lean_object* v___x_198_; 
lean_inc_ref(v_binderType_171_);
lean_inc(v_binderName_170_);
lean_dec_ref_known(v_e_168_, 3);
v___x_198_ = l_Lean_Expr_forallE___override(v_binderName_170_, v_binderType_171_, v___x_194_, v_binderInfo_173_);
return v___x_198_;
}
else
{
size_t v___x_199_; size_t v___x_200_; uint8_t v___x_201_; 
v___x_199_ = lean_ptr_addr(v_body_172_);
v___x_200_ = lean_ptr_addr(v___x_194_);
v___x_201_ = lean_usize_dec_eq(v___x_199_, v___x_200_);
if (v___x_201_ == 0)
{
lean_object* v___x_202_; 
lean_inc_ref(v_binderType_171_);
lean_inc(v_binderName_170_);
lean_dec_ref_known(v_e_168_, 3);
v___x_202_ = l_Lean_Expr_forallE___override(v_binderName_170_, v_binderType_171_, v___x_194_, v_binderInfo_173_);
return v___x_202_;
}
else
{
uint8_t v___x_203_; 
v___x_203_ = l_Lean_instBEqBinderInfo_beq(v_binderInfo_173_, v_binderInfo_173_);
if (v___x_203_ == 0)
{
lean_object* v___x_204_; 
lean_inc_ref(v_binderType_171_);
lean_inc(v_binderName_170_);
lean_dec_ref_known(v_e_168_, 3);
v___x_204_ = l_Lean_Expr_forallE___override(v_binderName_170_, v_binderType_171_, v___x_194_, v_binderInfo_173_);
return v___x_204_;
}
else
{
lean_dec_ref(v___x_194_);
return v_e_168_;
}
}
}
}
}
}
else
{
return v_e_168_;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_replaceLhss___boxed(lean_object* v_xs_205_, lean_object* v_tys_206_, lean_object* v_e_207_, lean_object* v_i_208_){
_start:
{
lean_object* v_res_209_; 
v_res_209_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_replaceLhss(v_xs_205_, v_tys_206_, v_e_207_, v_i_208_);
lean_dec(v_i_208_);
lean_dec_ref(v_tys_206_);
lean_dec_ref(v_xs_205_);
return v_res_209_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg___lam__0(lean_object* v_k_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_, lean_object* v___y_214_, lean_object* v___y_215_, lean_object* v___y_216_, lean_object* v_b_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_){
_start:
{
lean_object* v___x_223_; 
lean_inc(v___y_221_);
lean_inc_ref(v___y_220_);
lean_inc(v___y_219_);
lean_inc_ref(v___y_218_);
lean_inc(v___y_216_);
lean_inc_ref(v___y_215_);
lean_inc(v___y_214_);
lean_inc_ref(v___y_213_);
lean_inc(v___y_212_);
lean_inc(v___y_211_);
v___x_223_ = lean_apply_12(v_k_210_, v_b_217_, v___y_211_, v___y_212_, v___y_213_, v___y_214_, v___y_215_, v___y_216_, v___y_218_, v___y_219_, v___y_220_, v___y_221_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_223_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_223_);
lean_dec_ref(v___x_223_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg___lam__0___boxed(lean_object* v_k_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_, lean_object* v___y_228_, lean_object* v___y_229_, lean_object* v___y_230_, lean_object* v_b_231_, lean_object* v___y_232_, lean_object* v___y_233_, lean_object* v___y_234_, lean_object* v___y_235_, lean_object* v___y_236_){
_start:
{
lean_object* v_res_237_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg___lam__0(v_k_224_, v___y_225_, v___y_226_, v___y_227_, v___y_228_, v___y_229_, v___y_230_, v_b_231_, v___y_232_, v___y_233_, v___y_234_, v___y_235_);
v_res_237_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_237_, 0, _res.v0);
}
lean_dec(v___y_235_);
lean_dec_ref(v___y_234_);
lean_dec(v___y_233_);
lean_dec_ref(v___y_232_);
lean_dec(v___y_230_);
lean_dec_ref(v___y_229_);
lean_dec(v___y_228_);
lean_dec_ref(v___y_227_);
lean_dec(v___y_226_);
lean_dec(v___y_225_);
return v_res_237_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg(lean_object* v_name_238_, uint8_t v_bi_239_, lean_object* v_type_240_, lean_object* v_k_241_, uint8_t v_kind_242_, lean_object* v___y_243_, lean_object* v___y_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
lean_object* v___f_254_; lean_object* v___y_255_; uint8_t v___y_256_; 
lean_inc(v___y_248_);
lean_inc_ref(v___y_247_);
lean_inc(v___y_246_);
lean_inc_ref(v___y_245_);
lean_inc(v___y_244_);
lean_inc(v___y_243_);
v___f_254_ = lean_alloc_closure((void*)(l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg___lam__0___boxed), 13, 7);
lean_closure_set(v___f_254_, 0, v_k_241_);
lean_closure_set(v___f_254_, 1, v___y_243_);
lean_closure_set(v___f_254_, 2, v___y_244_);
lean_closure_set(v___f_254_, 3, v___y_245_);
lean_closure_set(v___f_254_, 4, v___y_246_);
lean_closure_set(v___f_254_, 5, v___y_247_);
lean_closure_set(v___f_254_, 6, v___y_248_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withLocalDeclImp(lean_box(0), v_name_238_, v_bi_239_, v_type_240_, v___f_254_, v_kind_242_, v___y_249_, v___y_250_, v___y_251_, v___y_252_);
v___y_255_ = _res.v0;
v___y_256_ = _res.v1;
}
if (v___y_256_ == 0)
{
struct lean_results_1 _res = {v___y_255_, v___y_256_};
return _res;
}
else
{
uint8_t v_tag_257_; 
v_tag_257_ = 1;
struct lean_results_1 _res = {v___y_255_, v_tag_257_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg___boxed(lean_object* v_name_258_, lean_object* v_bi_259_, lean_object* v_type_260_, lean_object* v_k_261_, lean_object* v_kind_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_, lean_object* v___y_267_, lean_object* v___y_268_, lean_object* v___y_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_){
_start:
{
uint8_t v_bi_boxed_274_; uint8_t v_kind_boxed_275_; lean_object* v_res_276_; 
v_bi_boxed_274_ = lean_unbox(v_bi_259_);
v_kind_boxed_275_ = lean_unbox(v_kind_262_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg(v_name_258_, v_bi_boxed_274_, v_type_260_, v_k_261_, v_kind_boxed_275_, v___y_263_, v___y_264_, v___y_265_, v___y_266_, v___y_267_, v___y_268_, v___y_269_, v___y_270_, v___y_271_, v___y_272_);
v_res_276_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_276_, 0, _res.v0);
}
lean_dec(v___y_272_);
lean_dec_ref(v___y_271_);
lean_dec(v___y_270_);
lean_dec_ref(v___y_269_);
lean_dec(v___y_268_);
lean_dec_ref(v___y_267_);
lean_dec(v___y_266_);
lean_dec_ref(v___y_265_);
lean_dec(v___y_264_);
lean_dec(v___y_263_);
return v_res_276_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg(lean_object* v_name_277_, lean_object* v_type_278_, lean_object* v_k_279_, lean_object* v___y_280_, lean_object* v___y_281_, lean_object* v___y_282_, lean_object* v___y_283_, lean_object* v___y_284_, lean_object* v___y_285_, lean_object* v___y_286_, lean_object* v___y_287_, lean_object* v___y_288_, lean_object* v___y_289_){
_start:
{
uint8_t v___x_291_; uint8_t v___x_292_; 
v___x_291_ = 0;
v___x_292_ = 0;
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg(v_name_277_, v___x_291_, v_type_278_, v_k_279_, v___x_292_, v___y_280_, v___y_281_, v___y_282_, v___y_283_, v___y_284_, v___y_285_, v___y_286_, v___y_287_, v___y_288_, v___y_289_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg___boxed(lean_object* v_name_295_, lean_object* v_type_296_, lean_object* v_k_297_, lean_object* v___y_298_, lean_object* v___y_299_, lean_object* v___y_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_res_309_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg(v_name_295_, v_type_296_, v_k_297_, v___y_298_, v___y_299_, v___y_300_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_);
v_res_309_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_309_, 0, _res.v0);
}
lean_dec(v___y_307_);
lean_dec_ref(v___y_306_);
lean_dec(v___y_305_);
lean_dec_ref(v___y_304_);
lean_dec(v___y_303_);
lean_dec_ref(v___y_302_);
lean_dec(v___y_301_);
lean_dec_ref(v___y_300_);
lean_dec(v___y_299_);
lean_dec(v___y_298_);
return v_res_309_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___boxed(lean_object** _args){
lean_object* v_i_313_ = _args[0];
lean_object* v_xs_314_ = _args[1];
lean_object* v_tys_315_ = _args[2];
lean_object* v_tysxs_316_ = _args[3];
lean_object* v_args_317_ = _args[4];
lean_object* v_val_318_ = _args[5];
lean_object* v_fst_319_ = _args[6];
lean_object* v_e_320_ = _args[7];
lean_object* v_lhss_u03b1s_321_ = _args[8];
lean_object* v_ty_322_ = _args[9];
lean_object* v___y_323_ = _args[10];
lean_object* v___y_324_ = _args[11];
lean_object* v___y_325_ = _args[12];
lean_object* v___y_326_ = _args[13];
lean_object* v___y_327_ = _args[14];
lean_object* v___y_328_ = _args[15];
lean_object* v___y_329_ = _args[16];
lean_object* v___y_330_ = _args[17];
lean_object* v___y_331_ = _args[18];
lean_object* v___y_332_ = _args[19];
lean_object* v___y_333_ = _args[20];
_start:
{
lean_object* v_res_334_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1(v_i_313_, v_xs_314_, v_tys_315_, v_tysxs_316_, v_args_317_, v_val_318_, v_fst_319_, v_e_320_, v_lhss_u03b1s_321_, v_ty_322_, v___y_323_, v___y_324_, v___y_325_, v___y_326_, v___y_327_, v___y_328_, v___y_329_, v___y_330_, v___y_331_, v___y_332_);
v_res_334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_334_, 0, _res.v0);
}
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec(v___y_330_);
lean_dec_ref(v___y_329_);
lean_dec(v___y_328_);
lean_dec_ref(v___y_327_);
lean_dec(v___y_326_);
lean_dec_ref(v___y_325_);
lean_dec(v___y_324_);
lean_dec(v___y_323_);
return v_res_334_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__2(lean_object* v_i_338_, lean_object* v_xs_339_, lean_object* v_tys_340_, lean_object* v_tysxs_341_, lean_object* v_args_342_, lean_object* v_fst_343_, lean_object* v_e_344_, lean_object* v_lhss_u03b1s_345_, lean_object* v_x_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_, lean_object* v___y_354_, lean_object* v___y_355_, lean_object* v___y_356_){
_start:
{
lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; 
v___x_358_ = lean_unsigned_to_nat(1u);
v___x_359_ = lean_nat_add(v_i_338_, v___x_358_);
lean_inc_ref(v_x_346_);
v___x_360_ = lean_array_push(v_xs_339_, v_x_346_);
v___x_361_ = lean_box(0);
v___x_362_ = lean_array_push(v_tys_340_, v___x_361_);
v___x_363_ = lean_array_push(v_tysxs_341_, v_x_346_);
v___x_364_ = lean_array_push(v_args_342_, v_fst_343_);
return l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go(v_e_344_, v_lhss_u03b1s_345_, v___x_359_, v___x_360_, v___x_362_, v___x_363_, v___x_364_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_, v___y_354_, v___y_355_, v___y_356_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__2___boxed(lean_object** _args){
lean_object* v_i_367_ = _args[0];
lean_object* v_xs_368_ = _args[1];
lean_object* v_tys_369_ = _args[2];
lean_object* v_tysxs_370_ = _args[3];
lean_object* v_args_371_ = _args[4];
lean_object* v_fst_372_ = _args[5];
lean_object* v_e_373_ = _args[6];
lean_object* v_lhss_u03b1s_374_ = _args[7];
lean_object* v_x_375_ = _args[8];
lean_object* v___y_376_ = _args[9];
lean_object* v___y_377_ = _args[10];
lean_object* v___y_378_ = _args[11];
lean_object* v___y_379_ = _args[12];
lean_object* v___y_380_ = _args[13];
lean_object* v___y_381_ = _args[14];
lean_object* v___y_382_ = _args[15];
lean_object* v___y_383_ = _args[16];
lean_object* v___y_384_ = _args[17];
lean_object* v___y_385_ = _args[18];
lean_object* v___y_386_ = _args[19];
_start:
{
lean_object* v_res_387_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__2(v_i_367_, v_xs_368_, v_tys_369_, v_tysxs_370_, v_args_371_, v_fst_372_, v_e_373_, v_lhss_u03b1s_374_, v_x_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_, v___y_381_, v___y_382_, v___y_383_, v___y_384_, v___y_385_);
v_res_387_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_387_, 0, _res.v0);
}
lean_dec(v___y_385_);
lean_dec_ref(v___y_384_);
lean_dec(v___y_383_);
lean_dec_ref(v___y_382_);
lean_dec(v___y_381_);
lean_dec_ref(v___y_380_);
lean_dec(v___y_379_);
lean_dec_ref(v___y_378_);
lean_dec(v___y_377_);
lean_dec(v___y_376_);
lean_dec(v_i_367_);
return v_res_387_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go(lean_object* v_e_388_, lean_object* v_lhss_u03b1s_389_, lean_object* v_i_390_, lean_object* v_xs_391_, lean_object* v_tys_392_, lean_object* v_tysxs_393_, lean_object* v_args_394_, lean_object* v_a_395_, lean_object* v_a_396_, lean_object* v_a_397_, lean_object* v_a_398_, lean_object* v_a_399_, lean_object* v_a_400_, lean_object* v_a_401_, lean_object* v_a_402_, lean_object* v_a_403_, lean_object* v_a_404_){
_start:
{
lean_object* v___x_406_; uint8_t v___x_407_; 
v___x_406_ = lean_array_get_size(v_lhss_u03b1s_389_);
v___x_407_ = lean_nat_dec_lt(v_i_390_, v___x_406_);
if (v___x_407_ == 0)
{
lean_object* v___x_408_; lean_object* v_eAbst_409_; uint8_t v___x_410_; uint8_t v___x_411_; lean_object* v___y_412_; uint8_t v___y_413_; 
lean_dec(v_i_390_);
lean_dec_ref(v_lhss_u03b1s_389_);
v___x_408_ = lean_unsigned_to_nat(0u);
v_eAbst_409_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_replaceLhss(v_xs_391_, v_tys_392_, v_e_388_, v___x_408_);
lean_dec_ref(v_tys_392_);
lean_dec_ref(v_xs_391_);
v___x_410_ = 1;
v___x_411_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_tysxs_393_, v_eAbst_409_, v___x_407_, v___x_410_, v___x_407_, v___x_410_, v___x_411_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_412_ = _res.v0;
v___y_413_ = _res.v1;
}
lean_dec_ref(v_tysxs_393_);
if (v___y_413_ == 0)
{
lean_object* v___x_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
v___x_414_ = l_Lean_mkAppN(v___y_412_, v_args_394_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v___x_414_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
if (v___y_416_ == 0)
{
lean_object* v___x_417_; uint8_t v_tag_418_; 
v___x_417_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_417_, 0, v_args_394_);
lean_ctor_set(v___x_417_, 1, v___y_415_);
v_tag_418_ = 0;
struct lean_results_1 _res = {v___x_417_, v_tag_418_};
return _res;
}
else
{
uint8_t v_tag_419_; 
lean_dec_ref(v_args_394_);
v_tag_419_ = 1;
struct lean_results_1 _res = {v___y_415_, v_tag_419_};
return _res;
}
}
else
{
uint8_t v_tag_420_; 
lean_dec_ref(v_args_394_);
v_tag_420_ = 1;
struct lean_results_1 _res = {v___y_412_, v_tag_420_};
return _res;
}
}
else
{
lean_object* v___x_421_; lean_object* v_snd_422_; 
v___x_421_ = lean_array_fget_borrowed(v_lhss_u03b1s_389_, v_i_390_);
v_snd_422_ = lean_ctor_get(v___x_421_, 1);
if (lean_obj_tag(v_snd_422_) == 1)
{
lean_object* v_fst_423_; lean_object* v_val_424_; lean_object* v___f_425_; lean_object* v___x_426_; 
v_fst_423_ = lean_ctor_get(v___x_421_, 0);
lean_inc(v_fst_423_);
v_val_424_ = lean_ctor_get(v_snd_422_, 0);
lean_inc_n(v_val_424_, 2);
lean_inc(v_i_390_);
v___f_425_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___boxed), 21, 9);
lean_closure_set(v___f_425_, 0, v_i_390_);
lean_closure_set(v___f_425_, 1, v_xs_391_);
lean_closure_set(v___f_425_, 2, v_tys_392_);
lean_closure_set(v___f_425_, 3, v_tysxs_393_);
lean_closure_set(v___f_425_, 4, v_args_394_);
lean_closure_set(v___f_425_, 5, v_val_424_);
lean_closure_set(v___f_425_, 6, v_fst_423_);
lean_closure_set(v___f_425_, 7, v_e_388_);
lean_closure_set(v___f_425_, 8, v_lhss_u03b1s_389_);
v___x_426_ = lean_infer_type(v_val_424_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
if (lean_ptr_tag(v___x_426_) == 0)
{
lean_object* v_a_427_; lean_object* v___x_428_; lean_object* v___x_429_; 
v_a_427_ = lean_ctor_get(v___x_426_, 0);
lean_inc(v_a_427_);
lean_dec_ref_known(v___x_426_, 1);
v___x_428_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___closed__1));
v___x_429_ = lean_name_append_index_after(v___x_428_, v_i_390_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg(v___x_429_, v_a_427_, v___f_425_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
}
else
{
lean_object* v_a_432_; uint8_t v_tag_433_; 
lean_dec_ref(v___f_425_);
lean_dec(v_i_390_);
v_a_432_ = lean_ctor_get(v___x_426_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v___x_426_, 1);
v_tag_433_ = 1;
struct lean_results_1 _res = {v_a_432_, v_tag_433_};
return _res;
}
}
else
{
lean_object* v_fst_434_; lean_object* v___f_435_; lean_object* v___x_436_; 
v_fst_434_ = lean_ctor_get(v___x_421_, 0);
lean_inc_n(v_fst_434_, 2);
lean_inc(v_i_390_);
v___f_435_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__2___boxed), 20, 8);
lean_closure_set(v___f_435_, 0, v_i_390_);
lean_closure_set(v___f_435_, 1, v_xs_391_);
lean_closure_set(v___f_435_, 2, v_tys_392_);
lean_closure_set(v___f_435_, 3, v_tysxs_393_);
lean_closure_set(v___f_435_, 4, v_args_394_);
lean_closure_set(v___f_435_, 5, v_fst_434_);
lean_closure_set(v___f_435_, 6, v_e_388_);
lean_closure_set(v___f_435_, 7, v_lhss_u03b1s_389_);
v___x_436_ = lean_infer_type(v_fst_434_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
if (lean_ptr_tag(v___x_436_) == 0)
{
lean_object* v_a_437_; lean_object* v___x_438_; lean_object* v___x_439_; 
v_a_437_ = lean_ctor_get(v___x_436_, 0);
lean_inc(v_a_437_);
lean_dec_ref_known(v___x_436_, 1);
v___x_438_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__1));
v___x_439_ = lean_name_append_index_after(v___x_438_, v_i_390_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg(v___x_439_, v_a_437_, v___f_435_, v_a_395_, v_a_396_, v_a_397_, v_a_398_, v_a_399_, v_a_400_, v_a_401_, v_a_402_, v_a_403_, v_a_404_);
}
else
{
lean_object* v_a_442_; uint8_t v_tag_443_; 
lean_dec_ref(v___f_435_);
lean_dec(v_i_390_);
v_a_442_ = lean_ctor_get(v___x_436_, 0);
lean_inc(v_a_442_);
lean_dec_ref_known(v___x_436_, 1);
v_tag_443_ = 1;
struct lean_results_1 _res = {v_a_442_, v_tag_443_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__0(lean_object* v_i_444_, lean_object* v_xs_445_, lean_object* v_ty_446_, lean_object* v_tys_447_, lean_object* v_tysxs_448_, lean_object* v_args_449_, lean_object* v_val_450_, lean_object* v_fst_451_, lean_object* v_e_452_, lean_object* v_lhss_u03b1s_453_, lean_object* v_x_454_, lean_object* v___y_455_, lean_object* v___y_456_, lean_object* v___y_457_, lean_object* v___y_458_, lean_object* v___y_459_, lean_object* v___y_460_, lean_object* v___y_461_, lean_object* v___y_462_, lean_object* v___y_463_, lean_object* v___y_464_){
_start:
{
lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; 
v___x_466_ = lean_unsigned_to_nat(1u);
v___x_467_ = lean_nat_add(v_i_444_, v___x_466_);
lean_inc_ref(v_x_454_);
v___x_468_ = lean_array_push(v_xs_445_, v_x_454_);
lean_inc_ref(v_ty_446_);
v___x_469_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_469_, 0, v_ty_446_);
v___x_470_ = lean_array_push(v_tys_447_, v___x_469_);
v___x_471_ = lean_array_push(v_tysxs_448_, v_ty_446_);
v___x_472_ = lean_array_push(v___x_471_, v_x_454_);
v___x_473_ = lean_array_push(v_args_449_, v_val_450_);
v___x_474_ = lean_array_push(v___x_473_, v_fst_451_);
return l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go(v_e_452_, v_lhss_u03b1s_453_, v___x_467_, v___x_468_, v___x_470_, v___x_472_, v___x_474_, v___y_455_, v___y_456_, v___y_457_, v___y_458_, v___y_459_, v___y_460_, v___y_461_, v___y_462_, v___y_463_, v___y_464_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__0___boxed(lean_object** _args){
lean_object* v_i_477_ = _args[0];
lean_object* v_xs_478_ = _args[1];
lean_object* v_ty_479_ = _args[2];
lean_object* v_tys_480_ = _args[3];
lean_object* v_tysxs_481_ = _args[4];
lean_object* v_args_482_ = _args[5];
lean_object* v_val_483_ = _args[6];
lean_object* v_fst_484_ = _args[7];
lean_object* v_e_485_ = _args[8];
lean_object* v_lhss_u03b1s_486_ = _args[9];
lean_object* v_x_487_ = _args[10];
lean_object* v___y_488_ = _args[11];
lean_object* v___y_489_ = _args[12];
lean_object* v___y_490_ = _args[13];
lean_object* v___y_491_ = _args[14];
lean_object* v___y_492_ = _args[15];
lean_object* v___y_493_ = _args[16];
lean_object* v___y_494_ = _args[17];
lean_object* v___y_495_ = _args[18];
lean_object* v___y_496_ = _args[19];
lean_object* v___y_497_ = _args[20];
lean_object* v___y_498_ = _args[21];
_start:
{
lean_object* v_res_499_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__0(v_i_477_, v_xs_478_, v_ty_479_, v_tys_480_, v_tysxs_481_, v_args_482_, v_val_483_, v_fst_484_, v_e_485_, v_lhss_u03b1s_486_, v_x_487_, v___y_488_, v___y_489_, v___y_490_, v___y_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_);
v_res_499_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_499_, 0, _res.v0);
}
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
lean_dec(v___y_491_);
lean_dec_ref(v___y_490_);
lean_dec(v___y_489_);
lean_dec(v___y_488_);
lean_dec(v_i_477_);
return v_res_499_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1(lean_object* v_i_500_, lean_object* v_xs_501_, lean_object* v_tys_502_, lean_object* v_tysxs_503_, lean_object* v_args_504_, lean_object* v_val_505_, lean_object* v_fst_506_, lean_object* v_e_507_, lean_object* v_lhss_u03b1s_508_, lean_object* v_ty_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_, lean_object* v___y_513_, lean_object* v___y_514_, lean_object* v___y_515_, lean_object* v___y_516_, lean_object* v___y_517_, lean_object* v___y_518_, lean_object* v___y_519_){
_start:
{
lean_object* v___f_521_; lean_object* v___x_522_; lean_object* v___x_523_; 
lean_inc_ref(v_ty_509_);
lean_inc(v_i_500_);
v___f_521_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__0___boxed), 22, 10);
lean_closure_set(v___f_521_, 0, v_i_500_);
lean_closure_set(v___f_521_, 1, v_xs_501_);
lean_closure_set(v___f_521_, 2, v_ty_509_);
lean_closure_set(v___f_521_, 3, v_tys_502_);
lean_closure_set(v___f_521_, 4, v_tysxs_503_);
lean_closure_set(v___f_521_, 5, v_args_504_);
lean_closure_set(v___f_521_, 6, v_val_505_);
lean_closure_set(v___f_521_, 7, v_fst_506_);
lean_closure_set(v___f_521_, 8, v_e_507_);
lean_closure_set(v___f_521_, 9, v_lhss_u03b1s_508_);
v___x_522_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___lam__1___closed__1));
v___x_523_ = lean_name_append_index_after(v___x_522_, v_i_500_);
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg(v___x_523_, v_ty_509_, v___f_521_, v___y_510_, v___y_511_, v___y_512_, v___y_513_, v___y_514_, v___y_515_, v___y_516_, v___y_517_, v___y_518_, v___y_519_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go___boxed(lean_object** _args){
lean_object* v_e_526_ = _args[0];
lean_object* v_lhss_u03b1s_527_ = _args[1];
lean_object* v_i_528_ = _args[2];
lean_object* v_xs_529_ = _args[3];
lean_object* v_tys_530_ = _args[4];
lean_object* v_tysxs_531_ = _args[5];
lean_object* v_args_532_ = _args[6];
lean_object* v_a_533_ = _args[7];
lean_object* v_a_534_ = _args[8];
lean_object* v_a_535_ = _args[9];
lean_object* v_a_536_ = _args[10];
lean_object* v_a_537_ = _args[11];
lean_object* v_a_538_ = _args[12];
lean_object* v_a_539_ = _args[13];
lean_object* v_a_540_ = _args[14];
lean_object* v_a_541_ = _args[15];
lean_object* v_a_542_ = _args[16];
lean_object* v_a_543_ = _args[17];
_start:
{
lean_object* v_res_544_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go(v_e_526_, v_lhss_u03b1s_527_, v_i_528_, v_xs_529_, v_tys_530_, v_tysxs_531_, v_args_532_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_, v_a_539_, v_a_540_, v_a_541_, v_a_542_);
v_res_544_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_544_, 0, _res.v0);
}
lean_dec(v_a_542_);
lean_dec_ref(v_a_541_);
lean_dec(v_a_540_);
lean_dec_ref(v_a_539_);
lean_dec(v_a_538_);
lean_dec_ref(v_a_537_);
lean_dec(v_a_536_);
lean_dec_ref(v_a_535_);
lean_dec(v_a_534_);
lean_dec(v_a_533_);
return v_res_544_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0(lean_object* v_00_u03b1_545_, lean_object* v_name_546_, uint8_t v_bi_547_, lean_object* v_type_548_, lean_object* v_k_549_, uint8_t v_kind_550_, lean_object* v___y_551_, lean_object* v___y_552_, lean_object* v___y_553_, lean_object* v___y_554_, lean_object* v___y_555_, lean_object* v___y_556_, lean_object* v___y_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_){
_start:
{
return l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___redArg(v_name_546_, v_bi_547_, v_type_548_, v_k_549_, v_kind_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_, v___y_555_, v___y_556_, v___y_557_, v___y_558_, v___y_559_, v___y_560_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0___boxed(lean_object** _args){
lean_object* v_00_u03b1_564_ = _args[0];
lean_object* v_name_565_ = _args[1];
lean_object* v_bi_566_ = _args[2];
lean_object* v_type_567_ = _args[3];
lean_object* v_k_568_ = _args[4];
lean_object* v_kind_569_ = _args[5];
lean_object* v___y_570_ = _args[6];
lean_object* v___y_571_ = _args[7];
lean_object* v___y_572_ = _args[8];
lean_object* v___y_573_ = _args[9];
lean_object* v___y_574_ = _args[10];
lean_object* v___y_575_ = _args[11];
lean_object* v___y_576_ = _args[12];
lean_object* v___y_577_ = _args[13];
lean_object* v___y_578_ = _args[14];
lean_object* v___y_579_ = _args[15];
lean_object* v___y_580_ = _args[16];
_start:
{
uint8_t v_bi_boxed_581_; uint8_t v_kind_boxed_582_; lean_object* v_res_583_; 
v_bi_boxed_581_ = lean_unbox(v_bi_566_);
v_kind_boxed_582_ = lean_unbox(v_kind_569_);
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDecl___at___00Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0_spec__0(v_00_u03b1_564_, v_name_565_, v_bi_boxed_581_, v_type_567_, v_k_568_, v_kind_boxed_582_, v___y_570_, v___y_571_, v___y_572_, v___y_573_, v___y_574_, v___y_575_, v___y_576_, v___y_577_, v___y_578_, v___y_579_);
v_res_583_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_583_, 0, _res.v0);
}
lean_dec(v___y_579_);
lean_dec_ref(v___y_578_);
lean_dec(v___y_577_);
lean_dec_ref(v___y_576_);
lean_dec(v___y_575_);
lean_dec_ref(v___y_574_);
lean_dec(v___y_573_);
lean_dec_ref(v___y_572_);
lean_dec(v___y_571_);
lean_dec(v___y_570_);
return v_res_583_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0(lean_object* v_00_u03b1_584_, lean_object* v_name_585_, lean_object* v_type_586_, lean_object* v_k_587_, lean_object* v___y_588_, lean_object* v___y_589_, lean_object* v___y_590_, lean_object* v___y_591_, lean_object* v___y_592_, lean_object* v___y_593_, lean_object* v___y_594_, lean_object* v___y_595_, lean_object* v___y_596_, lean_object* v___y_597_){
_start:
{
return l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___redArg(v_name_585_, v_type_586_, v_k_587_, v___y_588_, v___y_589_, v___y_590_, v___y_591_, v___y_592_, v___y_593_, v___y_594_, v___y_595_, v___y_596_, v___y_597_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0___boxed(lean_object* v_00_u03b1_601_, lean_object* v_name_602_, lean_object* v_type_603_, lean_object* v_k_604_, lean_object* v___y_605_, lean_object* v___y_606_, lean_object* v___y_607_, lean_object* v___y_608_, lean_object* v___y_609_, lean_object* v___y_610_, lean_object* v___y_611_, lean_object* v___y_612_, lean_object* v___y_613_, lean_object* v___y_614_, lean_object* v___y_615_){
_start:
{
lean_object* v_res_616_; 
{
struct lean_results_1 _res = l_Lean_Meta_withLocalDeclD___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go_spec__0(v_00_u03b1_601_, v_name_602_, v_type_603_, v_k_604_, v___y_605_, v___y_606_, v___y_607_, v___y_608_, v___y_609_, v___y_610_, v___y_611_, v___y_612_, v___y_613_, v___y_614_);
v_res_616_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_616_, 0, _res.v0);
}
lean_dec(v___y_614_);
lean_dec_ref(v___y_613_);
lean_dec(v___y_612_);
lean_dec_ref(v___y_611_);
lean_dec(v___y_610_);
lean_dec_ref(v___y_609_);
lean_dec(v___y_608_);
lean_dec_ref(v___y_607_);
lean_dec(v___y_606_);
lean_dec(v___y_605_);
return v_res_616_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract(lean_object* v_matchCond_626_, lean_object* v_a_627_, lean_object* v_a_628_, lean_object* v_a_629_, lean_object* v_a_630_, lean_object* v_a_631_, lean_object* v_a_632_, lean_object* v_a_633_, lean_object* v_a_634_, lean_object* v_a_635_, lean_object* v_a_636_){
_start:
{
lean_object* v___x_642_; uint8_t v___x_643_; 
v___x_642_ = l_Lean_Expr_cleanupAnnotations(v_matchCond_626_);
v___x_643_ = l_Lean_Expr_isApp(v___x_642_);
if (v___x_643_ == 0)
{
lean_dec_ref(v___x_642_);
goto v___jp_638_;
}
else
{
lean_object* v___x_644_; lean_object* v___x_645_; uint8_t v___x_646_; 
v___x_644_ = l_Lean_Expr_appFnCleanup___redArg(v___x_642_);
v___x_645_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4));
v___x_646_ = l_Lean_Expr_isConstOf(v___x_644_, v___x_645_);
lean_dec_ref(v___x_644_);
if (v___x_646_ == 0)
{
lean_dec_ref(v___x_642_);
goto v___jp_638_;
}
else
{
lean_object* v_arg_647_; lean_object* v_lhss_u03b1s_648_; lean_object* v___x_649_; lean_object* v___x_650_; 
lean_dec_ref(v_matchCond_626_);
v_arg_647_ = lean_ctor_get(v___x_642_, 1);
lean_inc_ref_n(v_arg_647_, 2);
lean_dec_ref(v___x_642_);
v_lhss_u03b1s_648_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhss(v_arg_647_);
v___x_649_ = lean_unsigned_to_nat(0u);
v___x_650_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0));
return l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_collectMatchCondLhssAndAbstract_go(v_arg_647_, v_lhss_u03b1s_648_, v___x_649_, v___x_650_, v___x_650_, v___x_650_, v___x_650_, v_a_627_, v_a_628_, v_a_629_, v_a_630_, v_a_631_, v_a_632_, v_a_633_, v_a_634_, v_a_635_, v_a_636_);
}
}
v___jp_638_:
{
lean_object* v___x_639_; lean_object* v___x_640_; uint8_t v_tag_641_; 
v___x_639_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0));
v___x_640_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_640_, 0, v___x_639_);
lean_ctor_set(v___x_640_, 1, v_matchCond_626_);
v_tag_641_ = 0;
struct lean_results_1 _res = {v___x_640_, v_tag_641_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___boxed(lean_object* v_matchCond_653_, lean_object* v_a_654_, lean_object* v_a_655_, lean_object* v_a_656_, lean_object* v_a_657_, lean_object* v_a_658_, lean_object* v_a_659_, lean_object* v_a_660_, lean_object* v_a_661_, lean_object* v_a_662_, lean_object* v_a_663_, lean_object* v_a_664_){
_start:
{
lean_object* v_res_665_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract(v_matchCond_653_, v_a_654_, v_a_655_, v_a_656_, v_a_657_, v_a_658_, v_a_659_, v_a_660_, v_a_661_, v_a_662_, v_a_663_);
v_res_665_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_665_, 0, _res.v0);
}
lean_dec(v_a_663_);
lean_dec_ref(v_a_662_);
lean_dec(v_a_661_);
lean_dec_ref(v_a_660_);
lean_dec(v_a_659_);
lean_dec_ref(v_a_658_);
lean_dec(v_a_657_);
lean_dec_ref(v_a_656_);
lean_dec(v_a_655_);
lean_dec(v_a_654_);
return v_res_665_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse(lean_object* v_matchCond_x3f_669_, lean_object* v_lhs_670_, lean_object* v_rhs_671_, lean_object* v_a_672_, lean_object* v_a_673_, lean_object* v_a_674_, lean_object* v_a_675_, lean_object* v_a_676_, lean_object* v_a_677_, lean_object* v_a_678_, lean_object* v_a_679_, lean_object* v_a_680_, lean_object* v_a_681_){
_start:
{
uint8_t v___x_683_; 
v___x_683_ = l_Lean_Expr_hasLooseBVars(v_lhs_670_);
if (v___x_683_ == 0)
{
uint8_t v___x_684_; lean_object* v___y_685_; uint8_t v___y_686_; 
v___x_684_ = 1;
lean_inc_ref(v_lhs_670_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_lhs_670_, v_a_672_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
v___y_685_ = _res.v0;
v___y_686_ = _res.v1;
}
if (v___y_686_ == 0)
{
uint8_t v_ctor_687_; 
v_ctor_687_ = lean_ctor_get_uint8(v___y_685_, sizeof(void*)*12 + 2);
if (v_ctor_687_ == 0)
{
uint8_t v_interpreted_688_; 
v_interpreted_688_ = lean_ctor_get_uint8(v___y_685_, sizeof(void*)*12 + 1);
if (v_interpreted_688_ == 0)
{
lean_dec(v___y_685_);
if (lean_obj_tag(v_matchCond_x3f_669_) == 1)
{
lean_object* v_val_689_; lean_object* v___x_690_; uint8_t v___x_691_; 
v_val_689_ = lean_ctor_get(v_matchCond_x3f_669_, 0);
lean_inc(v_val_689_);
lean_dec_ref_known(v_matchCond_x3f_669_, 1);
v___x_690_ = l_Lean_Expr_getAppFn(v_rhs_671_);
lean_dec_ref(v_rhs_671_);
v___x_691_ = l_Lean_Expr_isBVar(v___x_690_);
lean_dec_ref(v___x_690_);
if (v___x_691_ == 0)
{
lean_object* v___y_692_; uint8_t v___y_693_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_registerParent___redArg(v_val_689_, v_lhs_670_, v_a_672_);
v___y_692_ = _res.v0;
v___y_693_ = _res.v1;
}
if (v___y_693_ == 0)
{
uint8_t v_tag_694_; lean_object* v___x_695_; 
lean_dec(v___y_692_);
v_tag_694_ = 0;
v___x_695_ = lean_box(v_interpreted_688_);
struct lean_results_1 _res = {v___x_695_, v_tag_694_};
return _res;
}
else
{
uint8_t v_tag_696_; 
v_tag_696_ = 1;
struct lean_results_1 _res = {v___y_692_, v_tag_696_};
return _res;
}
}
else
{
uint8_t v_tag_697_; lean_object* v___x_698_; 
lean_dec(v_val_689_);
lean_dec_ref(v_lhs_670_);
v_tag_697_ = 0;
v___x_698_ = lean_box(v_interpreted_688_);
struct lean_results_1 _res = {v___x_698_, v_tag_697_};
return _res;
}
}
else
{
uint8_t v_tag_699_; lean_object* v___x_700_; 
lean_dec_ref(v_rhs_671_);
lean_dec_ref(v_lhs_670_);
lean_dec(v_matchCond_x3f_669_);
v_tag_699_ = 0;
v___x_700_ = lean_box(v_interpreted_688_);
struct lean_results_1 _res = {v___x_700_, v_tag_699_};
return _res;
}
}
else
{
lean_object* v_self_701_; uint8_t v___x_702_; 
lean_dec_ref(v_lhs_670_);
lean_dec(v_matchCond_x3f_669_);
v_self_701_ = lean_ctor_get(v___y_685_, 0);
lean_inc_ref(v_self_701_);
lean_dec(v___y_685_);
v___x_702_ = l_Lean_Expr_hasLooseBVars(v_rhs_671_);
if (v___x_702_ == 0)
{
lean_object* v___y_703_; uint8_t v___y_704_; 
lean_inc_ref(v_rhs_671_);
{
struct lean_results_1 _res = l_Lean_Meta_isLitValue(v_rhs_671_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
v___y_703_ = _res.v0;
v___y_704_ = _res.v1;
}
if (v___y_704_ == 0)
{
uint8_t v___x_705_; 
v___x_705_ = lean_unbox(v___y_703_);
if (v___x_705_ == 0)
{
lean_dec_ref(v_self_701_);
lean_dec_ref(v_rhs_671_);
struct lean_results_1 _res = {v___y_703_, v___y_704_};
return _res;
}
else
{
lean_object* v___y_706_; uint8_t v___y_707_; 
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v_self_701_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
v___y_706_ = _res.v0;
v___y_707_ = _res.v1;
}
if (v___y_707_ == 0)
{
lean_object* v___y_708_; uint8_t v___y_709_; 
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v_rhs_671_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
v___y_708_ = _res.v0;
v___y_709_ = _res.v1;
}
if (v___y_709_ == 0)
{
uint8_t v___x_710_; 
v___x_710_ = lean_expr_eqv(v___y_706_, v___y_708_);
lean_dec(v___y_708_);
lean_dec(v___y_706_);
if (v___x_710_ == 0)
{
uint8_t v_tag_711_; 
v_tag_711_ = 0;
struct lean_results_1 _res = {v___y_703_, v_tag_711_};
return _res;
}
else
{
uint8_t v_tag_712_; lean_object* v___x_713_; 
lean_dec(v___y_703_);
v_tag_712_ = 0;
v___x_713_ = lean_box(v___x_702_);
struct lean_results_1 _res = {v___x_713_, v_tag_712_};
return _res;
}
}
else
{
uint8_t v_tag_714_; 
lean_dec(v___y_706_);
lean_dec(v___y_703_);
v_tag_714_ = 1;
struct lean_results_1 _res = {v___y_708_, v_tag_714_};
return _res;
}
}
else
{
uint8_t v_tag_715_; 
lean_dec(v___y_703_);
lean_dec_ref(v_rhs_671_);
v_tag_715_ = 1;
struct lean_results_1 _res = {v___y_706_, v_tag_715_};
return _res;
}
}
}
else
{
lean_dec_ref(v_self_701_);
lean_dec_ref(v_rhs_671_);
struct lean_results_1 _res = {v___y_703_, v___y_704_};
return _res;
}
}
else
{
uint8_t v_tag_716_; lean_object* v___x_717_; 
lean_dec_ref(v_self_701_);
lean_dec_ref(v_rhs_671_);
v_tag_716_ = 0;
v___x_717_ = lean_box(v_ctor_687_);
struct lean_results_1 _res = {v___x_717_, v_tag_716_};
return _res;
}
}
}
else
{
lean_object* v_self_718_; lean_object* v___y_719_; uint8_t v___y_720_; 
lean_dec_ref(v_lhs_670_);
v_self_718_ = lean_ctor_get(v___y_685_, 0);
lean_inc_ref_n(v_self_718_, 2);
lean_dec(v___y_685_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_self_718_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
v___y_719_ = _res.v0;
v___y_720_ = _res.v1;
}
if (v___y_720_ == 0)
{
if (lean_obj_tag(v___y_719_) == 1)
{
lean_object* v_val_721_; lean_object* v___y_722_; uint8_t v___y_723_; 
v_val_721_ = lean_ctor_get(v___y_719_, 0);
lean_inc(v_val_721_);
lean_dec_ref_known(v___y_719_, 1);
lean_inc_ref(v_rhs_671_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_rhs_671_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
v___y_722_ = _res.v0;
v___y_723_ = _res.v1;
}
if (v___y_723_ == 0)
{
if (lean_obj_tag(v___y_722_) == 1)
{
lean_object* v_val_724_; lean_object* v_toConstantVal_725_; lean_object* v_numParams_726_; lean_object* v_numFields_727_; lean_object* v___y_729_; uint8_t v___y_730_; lean_object* v___y_731_; uint8_t v___y_743_; lean_object* v___y_744_; lean_object* v_toConstantVal_749_; lean_object* v_name_750_; lean_object* v_name_751_; uint8_t v___x_752_; 
v_val_724_ = lean_ctor_get(v___y_722_, 0);
lean_inc(v_val_724_);
lean_dec_ref_known(v___y_722_, 1);
v_toConstantVal_725_ = lean_ctor_get(v_val_721_, 0);
lean_inc_ref(v_toConstantVal_725_);
v_numParams_726_ = lean_ctor_get(v_val_721_, 3);
lean_inc(v_numParams_726_);
v_numFields_727_ = lean_ctor_get(v_val_721_, 4);
lean_inc(v_numFields_727_);
lean_dec(v_val_721_);
v_toConstantVal_749_ = lean_ctor_get(v_val_724_, 0);
lean_inc_ref(v_toConstantVal_749_);
lean_dec(v_val_724_);
v_name_750_ = lean_ctor_get(v_toConstantVal_725_, 0);
lean_inc(v_name_750_);
lean_dec_ref(v_toConstantVal_725_);
v_name_751_ = lean_ctor_get(v_toConstantVal_749_, 0);
lean_inc(v_name_751_);
lean_dec_ref(v_toConstantVal_749_);
v___x_752_ = lean_name_eq(v_name_750_, v_name_751_);
lean_dec(v_name_751_);
lean_dec(v_name_750_);
if (v___x_752_ == 0)
{
uint8_t v_tag_753_; lean_object* v___x_754_; 
lean_dec(v_numFields_727_);
lean_dec(v_numParams_726_);
lean_dec_ref(v_self_718_);
lean_dec_ref(v_rhs_671_);
lean_dec(v_matchCond_x3f_669_);
v_tag_753_ = 0;
v___x_754_ = lean_box(v___x_684_);
struct lean_results_1 _res = {v___x_754_, v_tag_753_};
return _res;
}
else
{
uint8_t v___x_755_; 
v___x_755_ = l_Lean_Expr_isApp(v_self_718_);
if (v___x_755_ == 0)
{
lean_object* v___x_756_; 
lean_dec_ref(v_self_718_);
v___x_756_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0));
v___y_743_ = v___x_683_;
v___y_744_ = v___x_756_;
goto v___jp_742_;
}
else
{
lean_object* v___x_757_; lean_object* v___x_758_; 
v___x_757_ = l_Lean_Expr_getAppNumArgs(v_self_718_);
v___x_758_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_757_, v_self_718_);
lean_dec_ref(v_self_718_);
lean_dec(v___x_757_);
v___y_743_ = v___x_683_;
v___y_744_ = v___x_758_;
goto v___jp_742_;
}
}
v___jp_728_:
{
lean_object* v___x_732_; lean_object* v___x_733_; lean_object* v___y_734_; uint8_t v___y_735_; 
v___x_732_ = lean_nat_add(v_numParams_726_, v_numFields_727_);
lean_dec(v_numFields_727_);
v___x_733_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg___closed__0));
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg(v___x_732_, v___y_729_, v___y_731_, v_matchCond_x3f_669_, v_numParams_726_, v___x_733_, v_a_672_, v_a_673_, v_a_674_, v_a_675_, v_a_676_, v_a_677_, v_a_678_, v_a_679_, v_a_680_, v_a_681_);
v___y_734_ = _res.v0;
v___y_735_ = _res.v1;
}
lean_dec_ref(v___y_731_);
lean_dec_ref(v___y_729_);
lean_dec(v___x_732_);
if (v___y_735_ == 0)
{
lean_object* v_fst_736_; 
v_fst_736_ = lean_ctor_get(v___y_734_, 0);
lean_inc(v_fst_736_);
lean_dec(v___y_734_);
if (!lean_is_scalar(v_fst_736_))
{
lean_object* v_val_739_; uint8_t v_tag_740_; 
v_val_739_ = lean_ctor_get(v_fst_736_, 0);
lean_inc(v_val_739_);
lean_dec_ref_known(v_fst_736_, 1);
v_tag_740_ = 0;
struct lean_results_1 _res = {v_val_739_, v_tag_740_};
return _res;
}
else
{
uint8_t v_tag_737_; lean_object* v___x_738_; 
v_tag_737_ = 0;
v___x_738_ = lean_box(v___y_730_);
struct lean_results_1 _res = {v___x_738_, v_tag_737_};
return _res;
}
}
else
{
uint8_t v_tag_741_; 
v_tag_741_ = 1;
struct lean_results_1 _res = {v___y_734_, v_tag_741_};
return _res;
}
}
v___jp_742_:
{
uint8_t v___x_745_; 
v___x_745_ = l_Lean_Expr_isApp(v_rhs_671_);
if (v___x_745_ == 0)
{
lean_object* v___x_746_; 
lean_dec_ref(v_rhs_671_);
v___x_746_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0));
v___y_729_ = v___y_744_;
v___y_730_ = v___y_743_;
v___y_731_ = v___x_746_;
goto v___jp_728_;
}
else
{
lean_object* v___x_747_; lean_object* v___x_748_; 
v___x_747_ = l_Lean_Expr_getAppNumArgs(v_rhs_671_);
v___x_748_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_747_, v_rhs_671_);
lean_dec_ref(v_rhs_671_);
lean_dec(v___x_747_);
v___y_729_ = v___y_744_;
v___y_730_ = v___y_743_;
v___y_731_ = v___x_748_;
goto v___jp_728_;
}
}
}
else
{
uint8_t v_tag_759_; lean_object* v___x_760_; 
lean_dec(v___y_722_);
lean_dec(v_val_721_);
lean_dec_ref(v_self_718_);
lean_dec_ref(v_rhs_671_);
lean_dec(v_matchCond_x3f_669_);
v_tag_759_ = 0;
v___x_760_ = lean_box(v___x_683_);
struct lean_results_1 _res = {v___x_760_, v_tag_759_};
return _res;
}
}
else
{
uint8_t v_tag_761_; 
lean_dec(v_val_721_);
lean_dec_ref(v_self_718_);
lean_dec_ref(v_rhs_671_);
lean_dec(v_matchCond_x3f_669_);
v_tag_761_ = 1;
struct lean_results_1 _res = {v___y_722_, v_tag_761_};
return _res;
}
}
else
{
uint8_t v_tag_762_; lean_object* v___x_763_; 
lean_dec(v___y_719_);
lean_dec_ref(v_self_718_);
lean_dec_ref(v_rhs_671_);
lean_dec(v_matchCond_x3f_669_);
v_tag_762_ = 0;
v___x_763_ = lean_box(v___x_683_);
struct lean_results_1 _res = {v___x_763_, v_tag_762_};
return _res;
}
}
else
{
uint8_t v_tag_764_; 
lean_dec_ref(v_self_718_);
lean_dec_ref(v_rhs_671_);
lean_dec(v_matchCond_x3f_669_);
v_tag_764_ = 1;
struct lean_results_1 _res = {v___y_719_, v_tag_764_};
return _res;
}
}
}
else
{
uint8_t v_tag_765_; 
lean_dec_ref(v_rhs_671_);
lean_dec_ref(v_lhs_670_);
lean_dec(v_matchCond_x3f_669_);
v_tag_765_ = 1;
struct lean_results_1 _res = {v___y_685_, v_tag_765_};
return _res;
}
}
else
{
uint8_t v___x_766_; uint8_t v_tag_767_; lean_object* v___x_768_; 
lean_dec_ref(v_rhs_671_);
lean_dec_ref(v_lhs_670_);
lean_dec(v_matchCond_x3f_669_);
v___x_766_ = 0;
v_tag_767_ = 0;
v___x_768_ = lean_box(v___x_766_);
struct lean_results_1 _res = {v___x_768_, v_tag_767_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg(lean_object* v_upperBound_769_, lean_object* v___y_770_, lean_object* v___y_771_, lean_object* v_matchCond_x3f_772_, lean_object* v_a_773_, lean_object* v_b_774_, lean_object* v___y_775_, lean_object* v___y_776_, lean_object* v___y_777_, lean_object* v___y_778_, lean_object* v___y_779_, lean_object* v___y_780_, lean_object* v___y_781_, lean_object* v___y_782_, lean_object* v___y_783_, lean_object* v___y_784_){
_start:
{
uint8_t v___x_786_; 
v___x_786_ = lean_nat_dec_lt(v_a_773_, v_upperBound_769_);
if (v___x_786_ == 0)
{
uint8_t v_tag_787_; 
lean_dec(v_a_773_);
lean_dec(v_matchCond_x3f_772_);
v_tag_787_ = 0;
struct lean_results_1 _res = {v_b_774_, v_tag_787_};
return _res;
}
else
{
lean_object* v___x_788_; lean_object* v___x_789_; lean_object* v___x_790_; lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v___y_793_; uint8_t v___y_794_; 
lean_dec_ref(v_b_774_);
v___x_788_ = l_Lean_instInhabitedExpr;
v___x_789_ = lean_box(0);
v___x_790_ = ((lean_object*)(l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg___closed__0));
v___x_791_ = lean_array_get_borrowed(v___x_788_, v___y_770_, v_a_773_);
v___x_792_ = lean_array_get_borrowed(v___x_788_, v___y_771_, v_a_773_);
lean_inc(v___x_792_);
lean_inc(v___x_791_);
lean_inc(v_matchCond_x3f_772_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse(v_matchCond_x3f_772_, v___x_791_, v___x_792_, v___y_775_, v___y_776_, v___y_777_, v___y_778_, v___y_779_, v___y_780_, v___y_781_, v___y_782_, v___y_783_, v___y_784_);
v___y_793_ = _res.v0;
v___y_794_ = _res.v1;
}
if (v___y_794_ == 0)
{
uint8_t v___x_795_; 
v___x_795_ = lean_unbox(v___y_793_);
lean_dec(v___y_793_);
if (v___x_795_ == 0)
{
lean_object* v___x_796_; lean_object* v___x_797_; 
v___x_796_ = lean_unsigned_to_nat(1u);
v___x_797_ = lean_nat_add(v_a_773_, v___x_796_);
lean_dec(v_a_773_);
v_a_773_ = v___x_797_;
v_b_774_ = v___x_790_;
goto _start;
}
else
{
lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; uint8_t v_tag_803_; 
lean_dec(v_a_773_);
lean_dec(v_matchCond_x3f_772_);
v___x_800_ = lean_box(v___x_786_);
v___x_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_801_, 0, v___x_800_);
v___x_802_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_802_, 0, v___x_801_);
lean_ctor_set(v___x_802_, 1, v___x_789_);
v_tag_803_ = 0;
struct lean_results_1 _res = {v___x_802_, v_tag_803_};
return _res;
}
}
else
{
uint8_t v_tag_804_; 
lean_dec(v_a_773_);
lean_dec(v_matchCond_x3f_772_);
v_tag_804_ = 1;
struct lean_results_1 _res = {v___y_793_, v_tag_804_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg___boxed(lean_object** _args){
lean_object* v_upperBound_805_ = _args[0];
lean_object* v___y_806_ = _args[1];
lean_object* v___y_807_ = _args[2];
lean_object* v_matchCond_x3f_808_ = _args[3];
lean_object* v_a_809_ = _args[4];
lean_object* v_b_810_ = _args[5];
lean_object* v___y_811_ = _args[6];
lean_object* v___y_812_ = _args[7];
lean_object* v___y_813_ = _args[8];
lean_object* v___y_814_ = _args[9];
lean_object* v___y_815_ = _args[10];
lean_object* v___y_816_ = _args[11];
lean_object* v___y_817_ = _args[12];
lean_object* v___y_818_ = _args[13];
lean_object* v___y_819_ = _args[14];
lean_object* v___y_820_ = _args[15];
lean_object* v___y_821_ = _args[16];
_start:
{
lean_object* v_res_822_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg(v_upperBound_805_, v___y_806_, v___y_807_, v_matchCond_x3f_808_, v_a_809_, v_b_810_, v___y_811_, v___y_812_, v___y_813_, v___y_814_, v___y_815_, v___y_816_, v___y_817_, v___y_818_, v___y_819_, v___y_820_);
v_res_822_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_822_, 0, _res.v0);
}
lean_dec(v___y_820_);
lean_dec_ref(v___y_819_);
lean_dec(v___y_818_);
lean_dec_ref(v___y_817_);
lean_dec(v___y_816_);
lean_dec_ref(v___y_815_);
lean_dec(v___y_814_);
lean_dec_ref(v___y_813_);
lean_dec(v___y_812_);
lean_dec(v___y_811_);
lean_dec_ref(v___y_807_);
lean_dec_ref(v___y_806_);
lean_dec(v_upperBound_805_);
return v_res_822_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse___boxed(lean_object* v_matchCond_x3f_823_, lean_object* v_lhs_824_, lean_object* v_rhs_825_, lean_object* v_a_826_, lean_object* v_a_827_, lean_object* v_a_828_, lean_object* v_a_829_, lean_object* v_a_830_, lean_object* v_a_831_, lean_object* v_a_832_, lean_object* v_a_833_, lean_object* v_a_834_, lean_object* v_a_835_, lean_object* v_a_836_){
_start:
{
lean_object* v_res_837_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse(v_matchCond_x3f_823_, v_lhs_824_, v_rhs_825_, v_a_826_, v_a_827_, v_a_828_, v_a_829_, v_a_830_, v_a_831_, v_a_832_, v_a_833_, v_a_834_, v_a_835_);
v_res_837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_837_, 0, _res.v0);
}
lean_dec(v_a_835_);
lean_dec_ref(v_a_834_);
lean_dec(v_a_833_);
lean_dec_ref(v_a_832_);
lean_dec(v_a_831_);
lean_dec_ref(v_a_830_);
lean_dec(v_a_829_);
lean_dec_ref(v_a_828_);
lean_dec(v_a_827_);
lean_dec(v_a_826_);
return v_res_837_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0(lean_object* v_upperBound_838_, lean_object* v___y_839_, lean_object* v___y_840_, lean_object* v_matchCond_x3f_841_, lean_object* v_inst_842_, lean_object* v_R_843_, lean_object* v_a_844_, lean_object* v_b_845_, lean_object* v_c_846_, lean_object* v___y_847_, lean_object* v___y_848_, lean_object* v___y_849_, lean_object* v___y_850_, lean_object* v___y_851_, lean_object* v___y_852_, lean_object* v___y_853_, lean_object* v___y_854_, lean_object* v___y_855_, lean_object* v___y_856_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___redArg(v_upperBound_838_, v___y_839_, v___y_840_, v_matchCond_x3f_841_, v_a_844_, v_b_845_, v___y_847_, v___y_848_, v___y_849_, v___y_850_, v___y_851_, v___y_852_, v___y_853_, v___y_854_, v___y_855_, v___y_856_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0___boxed(lean_object** _args){
lean_object* v_upperBound_860_ = _args[0];
lean_object* v___y_861_ = _args[1];
lean_object* v___y_862_ = _args[2];
lean_object* v_matchCond_x3f_863_ = _args[3];
lean_object* v_inst_864_ = _args[4];
lean_object* v_R_865_ = _args[5];
lean_object* v_a_866_ = _args[6];
lean_object* v_b_867_ = _args[7];
lean_object* v_c_868_ = _args[8];
lean_object* v___y_869_ = _args[9];
lean_object* v___y_870_ = _args[10];
lean_object* v___y_871_ = _args[11];
lean_object* v___y_872_ = _args[12];
lean_object* v___y_873_ = _args[13];
lean_object* v___y_874_ = _args[14];
lean_object* v___y_875_ = _args[15];
lean_object* v___y_876_ = _args[16];
lean_object* v___y_877_ = _args[17];
lean_object* v___y_878_ = _args[18];
lean_object* v___y_879_ = _args[19];
_start:
{
lean_object* v_res_880_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse_spec__0(v_upperBound_860_, v___y_861_, v___y_862_, v_matchCond_x3f_863_, v_inst_864_, v_R_865_, v_a_866_, v_b_867_, v_c_868_, v___y_869_, v___y_870_, v___y_871_, v___y_872_, v___y_873_, v___y_874_, v___y_875_, v___y_876_, v___y_877_, v___y_878_);
v_res_880_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_880_, 0, _res.v0);
}
lean_dec(v___y_878_);
lean_dec_ref(v___y_877_);
lean_dec(v___y_876_);
lean_dec_ref(v___y_875_);
lean_dec(v___y_874_);
lean_dec_ref(v___y_873_);
lean_dec(v___y_872_);
lean_dec_ref(v___y_871_);
lean_dec(v___y_870_);
lean_dec(v___y_869_);
lean_dec_ref(v___y_862_);
lean_dec_ref(v___y_861_);
lean_dec(v_upperBound_860_);
return v_res_880_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp(lean_object* v_e_881_, lean_object* v_matchCond_x3f_882_, lean_object* v_a_883_, lean_object* v_a_884_, lean_object* v_a_885_, lean_object* v_a_886_, lean_object* v_a_887_, lean_object* v_a_888_, lean_object* v_a_889_, lean_object* v_a_890_, lean_object* v_a_891_, lean_object* v_a_892_){
_start:
{
lean_object* v___x_894_; 
v___x_894_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f(v_e_881_);
if (lean_obj_tag(v___x_894_) == 1)
{
lean_object* v_val_895_; lean_object* v_snd_896_; lean_object* v_fst_897_; lean_object* v_snd_898_; 
v_val_895_ = lean_ctor_get(v___x_894_, 0);
lean_inc(v_val_895_);
lean_dec_ref_known(v___x_894_, 1);
v_snd_896_ = lean_ctor_get(v_val_895_, 1);
lean_inc(v_snd_896_);
lean_dec(v_val_895_);
v_fst_897_ = lean_ctor_get(v_snd_896_, 0);
lean_inc(v_fst_897_);
v_snd_898_ = lean_ctor_get(v_snd_896_, 1);
lean_inc(v_snd_898_);
lean_dec(v_snd_896_);
return l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp_isFalse(v_matchCond_x3f_882_, v_fst_897_, v_snd_898_, v_a_883_, v_a_884_, v_a_885_, v_a_886_, v_a_887_, v_a_888_, v_a_889_, v_a_890_, v_a_891_, v_a_892_);
}
else
{
uint8_t v___x_901_; uint8_t v_tag_902_; lean_object* v___x_903_; 
lean_dec(v___x_894_);
lean_dec(v_matchCond_x3f_882_);
v___x_901_ = 0;
v_tag_902_ = 0;
v___x_903_ = lean_box(v___x_901_);
struct lean_results_1 _res = {v___x_903_, v_tag_902_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp___boxed(lean_object* v_e_904_, lean_object* v_matchCond_x3f_905_, lean_object* v_a_906_, lean_object* v_a_907_, lean_object* v_a_908_, lean_object* v_a_909_, lean_object* v_a_910_, lean_object* v_a_911_, lean_object* v_a_912_, lean_object* v_a_913_, lean_object* v_a_914_, lean_object* v_a_915_, lean_object* v_a_916_){
_start:
{
lean_object* v_res_917_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp(v_e_904_, v_matchCond_x3f_905_, v_a_906_, v_a_907_, v_a_908_, v_a_909_, v_a_910_, v_a_911_, v_a_912_, v_a_913_, v_a_914_, v_a_915_);
v_res_917_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_917_, 0, _res.v0);
}
lean_dec(v_a_915_);
lean_dec_ref(v_a_914_);
lean_dec(v_a_913_);
lean_dec_ref(v_a_912_);
lean_dec(v_a_911_);
lean_dec_ref(v_a_910_);
lean_dec(v_a_909_);
lean_dec_ref(v_a_908_);
lean_dec(v_a_907_);
lean_dec(v_a_906_);
lean_dec_ref(v_e_904_);
return v_res_917_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___lam__0(uint8_t v___x_918_, lean_object* v_snd_919_, lean_object* v_____r_920_, lean_object* v___y_921_, lean_object* v___y_922_, lean_object* v___y_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
lean_object* v___x_932_; lean_object* v___x_933_; lean_object* v___x_934_; lean_object* v___x_935_; uint8_t v_tag_936_; 
v___x_932_ = lean_box(v___x_918_);
v___x_933_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_933_, 0, v___x_932_);
v___x_934_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_934_, 0, v___x_933_);
lean_ctor_set(v___x_934_, 1, v_snd_919_);
v___x_935_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
v_tag_936_ = 0;
struct lean_results_1 _res = {v___x_935_, v_tag_936_};
return _res;
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___lam__0___boxed(lean_object* v___x_937_, lean_object* v_snd_938_, lean_object* v_____r_939_, lean_object* v___y_940_, lean_object* v___y_941_, lean_object* v___y_942_, lean_object* v___y_943_, lean_object* v___y_944_, lean_object* v___y_945_, lean_object* v___y_946_, lean_object* v___y_947_, lean_object* v___y_948_, lean_object* v___y_949_, lean_object* v___y_950_){
_start:
{
uint8_t v___x_20242__boxed_951_; lean_object* v_res_952_; 
v___x_20242__boxed_951_ = lean_unbox(v___x_937_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___lam__0(v___x_20242__boxed_951_, v_snd_938_, v_____r_939_, v___y_940_, v___y_941_, v___y_942_, v___y_943_, v___y_944_, v___y_945_, v___y_946_, v___y_947_, v___y_948_, v___y_949_);
v_res_952_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_952_, 0, _res.v0);
}
lean_dec(v___y_949_);
lean_dec_ref(v___y_948_);
lean_dec(v___y_947_);
lean_dec_ref(v___y_946_);
lean_dec(v___y_945_);
lean_dec_ref(v___y_944_);
lean_dec(v___y_943_);
lean_dec_ref(v___y_942_);
lean_dec(v___y_941_);
lean_dec(v___y_940_);
return v_res_952_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0_spec__0(lean_object* v_msgData_953_, lean_object* v___y_954_, lean_object* v___y_955_, lean_object* v___y_956_, lean_object* v___y_957_){
_start:
{
lean_object* v___x_959_; lean_object* v_env_960_; uint8_t v___x_961_; lean_object* v_env_962_; lean_object* v___x_963_; lean_object* v_toCold_964_; lean_object* v_mctx_965_; lean_object* v_lctx_966_; lean_object* v_options_967_; lean_object* v___x_968_; lean_object* v___x_969_; uint8_t v_tag_970_; 
v___x_959_ = lean_st_ref_get(v___y_957_);
v_env_960_ = lean_ctor_get(v___x_959_, 0);
lean_inc_ref(v_env_960_);
lean_dec(v___x_959_);
v___x_961_ = 0;
v_env_962_ = l_Lean_Environment_setRecordingDeps(v_env_960_, v___x_961_);
v___x_963_ = lean_st_ref_get(v___y_955_);
v_toCold_964_ = lean_ctor_get(v___y_956_, 0);
v_mctx_965_ = lean_ctor_get(v___x_963_, 0);
lean_inc_ref(v_mctx_965_);
lean_dec(v___x_963_);
v_lctx_966_ = lean_ctor_get(v___y_954_, 2);
v_options_967_ = lean_ctor_get(v_toCold_964_, 2);
lean_inc_ref(v_options_967_);
lean_inc_ref(v_lctx_966_);
v___x_968_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_968_, 0, v_env_962_);
lean_ctor_set(v___x_968_, 1, v_mctx_965_);
lean_ctor_set(v___x_968_, 2, v_lctx_966_);
lean_ctor_set(v___x_968_, 3, v_options_967_);
v___x_969_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_969_, 0, v___x_968_);
lean_ctor_set(v___x_969_, 1, v_msgData_953_);
v_tag_970_ = 0;
struct lean_results_1 _res = {v___x_969_, v_tag_970_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0_spec__0___boxed(lean_object* v_msgData_971_, lean_object* v___y_972_, lean_object* v___y_973_, lean_object* v___y_974_, lean_object* v___y_975_, lean_object* v___y_976_){
_start:
{
lean_object* v_res_977_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0_spec__0(v_msgData_971_, v___y_972_, v___y_973_, v___y_974_, v___y_975_);
v_res_977_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_977_, 0, _res.v0);
}
lean_dec(v___y_975_);
lean_dec_ref(v___y_974_);
lean_dec(v___y_973_);
lean_dec_ref(v___y_972_);
return v_res_977_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(lean_object* v_cls_981_, lean_object* v_msg_982_, lean_object* v___y_983_, lean_object* v___y_984_, lean_object* v___y_985_, lean_object* v___y_986_){
_start:
{
lean_object* v_ref_988_; lean_object* v___y_989_; uint8_t v___y_990_; lean_object* v___x_991_; lean_object* v_traceState_992_; lean_object* v_env_993_; lean_object* v_nextMacroScope_994_; lean_object* v_ngen_995_; lean_object* v_auxDeclNGen_996_; lean_object* v_cache_997_; lean_object* v_recordedDeps_998_; lean_object* v_messages_999_; lean_object* v_infoState_1000_; lean_object* v_snapshotTasks_1001_; lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1029_; 
v_ref_988_ = lean_ctor_get(v___y_985_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0_spec__0(v_msg_982_, v___y_983_, v___y_984_, v___y_985_, v___y_986_);
v___y_989_ = _res.v0;
v___y_990_ = _res.v1;
}
v___x_991_ = lean_st_ref_take(v___y_986_);
v_traceState_992_ = lean_ctor_get(v___x_991_, 4);
v_env_993_ = lean_ctor_get(v___x_991_, 0);
v_nextMacroScope_994_ = lean_ctor_get(v___x_991_, 1);
v_ngen_995_ = lean_ctor_get(v___x_991_, 2);
v_auxDeclNGen_996_ = lean_ctor_get(v___x_991_, 3);
v_cache_997_ = lean_ctor_get(v___x_991_, 5);
v_recordedDeps_998_ = lean_ctor_get(v___x_991_, 6);
v_messages_999_ = lean_ctor_get(v___x_991_, 7);
v_infoState_1000_ = lean_ctor_get(v___x_991_, 8);
v_snapshotTasks_1001_ = lean_ctor_get(v___x_991_, 9);
v_isSharedCheck_1029_ = !lean_is_exclusive(v___x_991_);
if (v_isSharedCheck_1029_ == 0)
{
v___x_1003_ = v___x_991_;
v_isShared_1004_ = v_isSharedCheck_1029_;
goto v_resetjp_1002_;
}
else
{
lean_inc(v_snapshotTasks_1001_);
lean_inc(v_infoState_1000_);
lean_inc(v_messages_999_);
lean_inc(v_recordedDeps_998_);
lean_inc(v_cache_997_);
lean_inc(v_traceState_992_);
lean_inc(v_auxDeclNGen_996_);
lean_inc(v_ngen_995_);
lean_inc(v_nextMacroScope_994_);
lean_inc(v_env_993_);
lean_dec(v___x_991_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1029_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
uint64_t v_tid_1005_; lean_object* v_traces_1006_; lean_object* v___x_1008_; uint8_t v_isShared_1009_; uint8_t v_isSharedCheck_1028_; 
v_tid_1005_ = lean_ctor_get_uint64(v_traceState_992_, sizeof(void*)*1);
v_traces_1006_ = lean_ctor_get(v_traceState_992_, 0);
v_isSharedCheck_1028_ = !lean_is_exclusive(v_traceState_992_);
if (v_isSharedCheck_1028_ == 0)
{
v___x_1008_ = v_traceState_992_;
v_isShared_1009_ = v_isSharedCheck_1028_;
goto v_resetjp_1007_;
}
else
{
lean_inc(v_traces_1006_);
lean_dec(v_traceState_992_);
v___x_1008_ = lean_box(0);
v_isShared_1009_ = v_isSharedCheck_1028_;
goto v_resetjp_1007_;
}
v_resetjp_1007_:
{
lean_object* v___x_1010_; lean_object* v___x_1011_; double v___x_1012_; uint8_t v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1021_; 
v___x_1010_ = lean_box(0);
v___x_1011_ = lean_box(0);
v___x_1012_ = lean_float_of_bits(0ULL);
v___x_1013_ = 0;
v___x_1014_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___closed__0));
v___x_1015_ = lean_alloc_ctor(0, 3, 17);
lean_ctor_set(v___x_1015_, 0, v_cls_981_);
lean_ctor_set(v___x_1015_, 1, v___x_1011_);
lean_ctor_set(v___x_1015_, 2, v___x_1014_);
lean_ctor_set_float(v___x_1015_, sizeof(void*)*3, v___x_1012_);
lean_ctor_set_float(v___x_1015_, sizeof(void*)*3 + 8, v___x_1012_);
lean_ctor_set_uint8(v___x_1015_, sizeof(void*)*3 + 16, v___x_1013_);
v___x_1016_ = ((lean_object*)(l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___closed__1));
v___x_1017_ = lean_alloc_ctor(10, 3, 0);
lean_ctor_set(v___x_1017_, 0, v___x_1015_);
lean_ctor_set(v___x_1017_, 1, v___y_989_);
lean_ctor_set(v___x_1017_, 2, v___x_1016_);
lean_inc(v_ref_988_);
v___x_1018_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1018_, 0, v_ref_988_);
lean_ctor_set(v___x_1018_, 1, v___x_1017_);
v___x_1019_ = l_Lean_PersistentArray_push___redArg(v_traces_1006_, v___x_1018_);
if (v_isShared_1009_ == 0)
{
lean_ctor_set(v___x_1008_, 0, v___x_1019_);
v___x_1021_ = v___x_1008_;
goto v_reusejp_1020_;
}
else
{
lean_object* v_reuseFailAlloc_1027_; 
v_reuseFailAlloc_1027_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v_reuseFailAlloc_1027_, 0, v___x_1019_);
lean_ctor_set_uint64(v_reuseFailAlloc_1027_, sizeof(void*)*1, v_tid_1005_);
v___x_1021_ = v_reuseFailAlloc_1027_;
goto v_reusejp_1020_;
}
v_reusejp_1020_:
{
lean_object* v___x_1023_; 
if (v_isShared_1004_ == 0)
{
lean_ctor_set(v___x_1003_, 4, v___x_1021_);
v___x_1023_ = v___x_1003_;
goto v_reusejp_1022_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_env_993_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v_nextMacroScope_994_);
lean_ctor_set(v_reuseFailAlloc_1026_, 2, v_ngen_995_);
lean_ctor_set(v_reuseFailAlloc_1026_, 3, v_auxDeclNGen_996_);
lean_ctor_set(v_reuseFailAlloc_1026_, 4, v___x_1021_);
lean_ctor_set(v_reuseFailAlloc_1026_, 5, v_cache_997_);
lean_ctor_set(v_reuseFailAlloc_1026_, 6, v_recordedDeps_998_);
lean_ctor_set(v_reuseFailAlloc_1026_, 7, v_messages_999_);
lean_ctor_set(v_reuseFailAlloc_1026_, 8, v_infoState_1000_);
lean_ctor_set(v_reuseFailAlloc_1026_, 9, v_snapshotTasks_1001_);
v___x_1023_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1022_;
}
v_reusejp_1022_:
{
lean_object* v___x_1024_; uint8_t v_tag_1025_; 
v___x_1024_ = lean_st_ref_put(v___y_986_, v___x_1023_);
v_tag_1025_ = 0;
struct lean_results_1 _res = {v___x_1010_, v_tag_1025_};
return _res;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg___boxed(lean_object* v_cls_1030_, lean_object* v_msg_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_){
_start:
{
lean_object* v_res_1037_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v_cls_1030_, v_msg_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_);
v_res_1037_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1037_, 0, _res.v0);
}
lean_dec(v___y_1035_);
lean_dec_ref(v___y_1034_);
lean_dec(v___y_1033_);
lean_dec_ref(v___y_1032_);
return v_res_1037_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6(void){
_start:
{
lean_object* v___x_1048_; lean_object* v___x_1049_; lean_object* v___x_1050_; 
v___x_1048_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3));
v___x_1049_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__5));
v___x_1050_ = l_Lean_Name_append(v___x_1049_, v___x_1048_);
return v___x_1050_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__8(void){
_start:
{
lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1052_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__7));
v___x_1053_ = l_Lean_stringToMessageData(v___x_1052_);
return v___x_1053_;
}
}
static lean_object* _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__10(void){
_start:
{
lean_object* v___x_1055_; lean_object* v___x_1056_; 
v___x_1055_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__9));
v___x_1056_ = l_Lean_stringToMessageData(v___x_1055_);
return v___x_1056_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg(uint8_t v___x_1057_, lean_object* v_e_1058_, lean_object* v_a_1059_, lean_object* v___y_1060_, lean_object* v___y_1061_, lean_object* v___y_1062_, lean_object* v___y_1063_, lean_object* v___y_1064_, lean_object* v___y_1065_, lean_object* v___y_1066_, lean_object* v___y_1067_, lean_object* v___y_1068_, lean_object* v___y_1069_){
_start:
{
lean_object* v___y_1072_; lean_object* v_snd_1081_; lean_object* v___x_1083_; uint8_t v_isShared_1084_; uint8_t v_isSharedCheck_1126_; 
v_snd_1081_ = lean_ctor_get(v_a_1059_, 1);
v_isSharedCheck_1126_ = !lean_is_exclusive(v_a_1059_);
if (v_isSharedCheck_1126_ == 0)
{
lean_object* v_unused_1127_; 
v_unused_1127_ = lean_ctor_get(v_a_1059_, 0);
lean_dec(v_unused_1127_);
v___x_1083_ = v_a_1059_;
v_isShared_1084_ = v_isSharedCheck_1126_;
goto v_resetjp_1082_;
}
else
{
lean_inc(v_snd_1081_);
lean_dec(v_a_1059_);
v___x_1083_ = lean_box(0);
v_isShared_1084_ = v_isSharedCheck_1126_;
goto v_resetjp_1082_;
}
v___jp_1071_:
{
if (lean_ptr_tag(v___y_1072_) == 0)
{
lean_object* v_a_1073_; 
v_a_1073_ = lean_ctor_get(v___y_1072_, 0);
lean_inc(v_a_1073_);
lean_dec_ref_known(v___y_1072_, 1);
if (lean_obj_tag(v_a_1073_) == 0)
{
lean_object* v_a_1074_; uint8_t v_tag_1075_; 
lean_dec_ref(v_e_1058_);
v_a_1074_ = lean_ctor_get(v_a_1073_, 0);
lean_inc(v_a_1074_);
lean_dec_ref_known(v_a_1073_, 1);
v_tag_1075_ = 0;
struct lean_results_1 _res = {v_a_1074_, v_tag_1075_};
return _res;
}
else
{
lean_object* v_a_1076_; 
v_a_1076_ = lean_ctor_get(v_a_1073_, 0);
lean_inc(v_a_1076_);
lean_dec_ref_known(v_a_1073_, 1);
v_a_1059_ = v_a_1076_;
goto _start;
}
}
else
{
lean_object* v_a_1079_; uint8_t v_tag_1080_; 
lean_dec_ref(v_e_1058_);
v_a_1079_ = lean_ctor_get(v___y_1072_, 0);
lean_inc(v_a_1079_);
lean_dec_ref_known(v___y_1072_, 1);
v_tag_1080_ = 1;
struct lean_results_1 _res = {v_a_1079_, v_tag_1080_};
return _res;
}
}
v_resetjp_1082_:
{
lean_object* v___x_1085_; 
v___x_1085_ = lean_box(0);
if (lean_obj_tag(v_snd_1081_) == 7)
{
lean_object* v_binderType_1086_; lean_object* v_body_1087_; lean_object* v___x_1091_; lean_object* v___y_1092_; uint8_t v___y_1093_; 
v_binderType_1086_ = lean_ctor_get(v_snd_1081_, 1);
v_body_1087_ = lean_ctor_get(v_snd_1081_, 2);
lean_inc_ref(v_e_1058_);
v___x_1091_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1091_, 0, v_e_1058_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp(v_binderType_1086_, v___x_1091_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v___y_1092_ = _res.v0;
v___y_1093_ = _res.v1;
}
if (v___y_1093_ == 0)
{
uint8_t v___x_1094_; 
v___x_1094_ = lean_unbox(v___y_1092_);
lean_dec(v___y_1092_);
if (v___x_1094_ == 0)
{
lean_object* v___x_1096_; 
lean_inc_ref(v_body_1087_);
lean_dec_ref_known(v_snd_1081_, 3);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 1, v_body_1087_);
lean_ctor_set(v___x_1083_, 0, v___x_1085_);
v___x_1096_ = v___x_1083_;
goto v_reusejp_1095_;
}
else
{
lean_object* v_reuseFailAlloc_1099_; 
v_reuseFailAlloc_1099_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1099_, 0, v___x_1085_);
lean_ctor_set(v_reuseFailAlloc_1099_, 1, v_body_1087_);
v___x_1096_ = v_reuseFailAlloc_1099_;
goto v_reusejp_1095_;
}
v_reusejp_1095_:
{
v_a_1059_ = v___x_1096_;
goto _start;
}
}
else
{
lean_object* v_toCold_1100_; lean_object* v_options_1101_; uint8_t v_hasTrace_1102_; 
lean_del_object(v___x_1083_);
v_toCold_1100_ = lean_ctor_get(v___y_1068_, 0);
v_options_1101_ = lean_ctor_get(v_toCold_1100_, 2);
v_hasTrace_1102_ = lean_ctor_get_uint8(v_options_1101_, sizeof(void*)*1);
if (v_hasTrace_1102_ == 0)
{
goto v___jp_1088_;
}
else
{
lean_object* v_inheritedTraceOptions_1103_; lean_object* v___x_1104_; lean_object* v___x_1105_; uint8_t v___x_1106_; 
v_inheritedTraceOptions_1103_ = lean_ctor_get(v_toCold_1100_, 11);
v___x_1104_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3));
v___x_1105_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6);
v___x_1106_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_1103_, v_options_1101_, v___x_1105_);
if (v___x_1106_ == 0)
{
goto v___jp_1088_;
}
else
{
lean_object* v___y_1107_; uint8_t v___y_1108_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v___y_1107_ = _res.v0;
v___y_1108_ = _res.v1;
}
if (v___y_1108_ == 0)
{
lean_object* v___x_1109_; lean_object* v___x_1110_; lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; lean_object* v___x_1114_; lean_object* v___x_1115_; lean_object* v___y_1116_; uint8_t v___y_1117_; 
lean_dec(v___y_1107_);
v___x_1109_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__8, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__8_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__8);
lean_inc_ref(v_snd_1081_);
v___x_1110_ = l_Lean_indentExpr(v_snd_1081_);
v___x_1111_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1111_, 0, v___x_1109_);
lean_ctor_set(v___x_1111_, 1, v___x_1110_);
v___x_1112_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__10, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__10_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__10);
v___x_1113_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1111_);
lean_ctor_set(v___x_1113_, 1, v___x_1112_);
lean_inc_ref(v_binderType_1086_);
v___x_1114_ = l_Lean_indentExpr(v_binderType_1086_);
v___x_1115_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1115_, 0, v___x_1113_);
lean_ctor_set(v___x_1115_, 1, v___x_1114_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v___x_1104_, v___x_1115_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v___y_1116_ = _res.v0;
v___y_1117_ = _res.v1;
}
if (v___y_1117_ == 0)
{
lean_object* v___x_1118_; 
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___lam__0(v___x_1057_, v_snd_1081_, v___y_1116_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v___x_1118_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1118_, 0, _res.v0);
}
v___y_1072_ = v___x_1118_;
goto v___jp_1071_;
}
else
{
uint8_t v_tag_1119_; 
lean_dec_ref_known(v_snd_1081_, 3);
lean_dec_ref(v_e_1058_);
v_tag_1119_ = 1;
struct lean_results_1 _res = {v___y_1116_, v_tag_1119_};
return _res;
}
}
else
{
uint8_t v_tag_1120_; 
lean_dec_ref_known(v_snd_1081_, 3);
lean_dec_ref(v_e_1058_);
v_tag_1120_ = 1;
struct lean_results_1 _res = {v___y_1107_, v_tag_1120_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1121_; 
lean_dec_ref_known(v_snd_1081_, 3);
lean_del_object(v___x_1083_);
lean_dec_ref(v_e_1058_);
v_tag_1121_ = 1;
struct lean_results_1 _res = {v___y_1092_, v_tag_1121_};
return _res;
}
v___jp_1088_:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = lean_box(0);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___lam__0(v___x_1057_, v_snd_1081_, v___x_1089_, v___y_1060_, v___y_1061_, v___y_1062_, v___y_1063_, v___y_1064_, v___y_1065_, v___y_1066_, v___y_1067_, v___y_1068_, v___y_1069_);
v___x_1090_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v___x_1090_, 0, _res.v0);
}
v___y_1072_ = v___x_1090_;
goto v___jp_1071_;
}
}
else
{
lean_object* v___x_1123_; 
lean_dec_ref(v_e_1058_);
if (v_isShared_1084_ == 0)
{
lean_ctor_set(v___x_1083_, 0, v___x_1085_);
v___x_1123_ = v___x_1083_;
goto v_reusejp_1122_;
}
else
{
lean_object* v_reuseFailAlloc_1125_; 
v_reuseFailAlloc_1125_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1125_, 0, v___x_1085_);
lean_ctor_set(v_reuseFailAlloc_1125_, 1, v_snd_1081_);
v___x_1123_ = v_reuseFailAlloc_1125_;
goto v_reusejp_1122_;
}
v_reusejp_1122_:
{
uint8_t v_tag_1124_; 
v_tag_1124_ = 0;
struct lean_results_1 _res = {v___x_1123_, v_tag_1124_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___boxed(lean_object* v___x_1128_, lean_object* v_e_1129_, lean_object* v_a_1130_, lean_object* v___y_1131_, lean_object* v___y_1132_, lean_object* v___y_1133_, lean_object* v___y_1134_, lean_object* v___y_1135_, lean_object* v___y_1136_, lean_object* v___y_1137_, lean_object* v___y_1138_, lean_object* v___y_1139_, lean_object* v___y_1140_, lean_object* v___y_1141_){
_start:
{
uint8_t v___x_20458__boxed_1142_; lean_object* v_res_1143_; 
v___x_20458__boxed_1142_ = lean_unbox(v___x_1128_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg(v___x_20458__boxed_1142_, v_e_1129_, v_a_1130_, v___y_1131_, v___y_1132_, v___y_1133_, v___y_1134_, v___y_1135_, v___y_1136_, v___y_1137_, v___y_1138_, v___y_1139_, v___y_1140_);
v_res_1143_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1143_, 0, _res.v0);
}
lean_dec(v___y_1140_);
lean_dec_ref(v___y_1139_);
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1137_);
lean_dec(v___y_1136_);
lean_dec_ref(v___y_1135_);
lean_dec(v___y_1134_);
lean_dec_ref(v___y_1133_);
lean_dec(v___y_1132_);
lean_dec(v___y_1131_);
return v_res_1143_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied(lean_object* v_e_1144_, lean_object* v_a_1145_, lean_object* v_a_1146_, lean_object* v_a_1147_, lean_object* v_a_1148_, lean_object* v_a_1149_, lean_object* v_a_1150_, lean_object* v_a_1151_, lean_object* v_a_1152_, lean_object* v_a_1153_, lean_object* v_a_1154_){
_start:
{
lean_object* v___y_1160_; uint8_t v___y_1161_; 
lean_inc_ref(v_e_1144_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_1144_, v_a_1152_);
v___y_1160_ = _res.v0;
v___y_1161_ = _res.v1;
}
if (v___y_1161_ == 0)
{
lean_object* v___x_1162_; uint8_t v___x_1163_; 
v___x_1162_ = l_Lean_Expr_cleanupAnnotations(v___y_1160_);
lean_dec(v___y_1160_);
v___x_1163_ = l_Lean_Expr_isApp(v___x_1162_);
if (v___x_1163_ == 0)
{
lean_dec_ref(v___x_1162_);
lean_dec_ref(v_e_1144_);
goto v___jp_1156_;
}
else
{
lean_object* v___x_1164_; lean_object* v___x_1165_; uint8_t v___x_1166_; 
v___x_1164_ = l_Lean_Expr_appFnCleanup___redArg(v___x_1162_);
v___x_1165_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4));
v___x_1166_ = l_Lean_Expr_isConstOf(v___x_1164_, v___x_1165_);
lean_dec_ref(v___x_1164_);
if (v___x_1166_ == 0)
{
lean_dec_ref(v___x_1162_);
lean_dec_ref(v_e_1144_);
goto v___jp_1156_;
}
else
{
lean_object* v_arg_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; lean_object* v___y_1170_; uint8_t v___y_1171_; 
v_arg_1167_ = lean_ctor_get(v___x_1162_, 1);
lean_inc_ref(v_arg_1167_);
lean_dec_ref(v___x_1162_);
v___x_1168_ = lean_box(0);
v___x_1169_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1169_, 0, v___x_1168_);
lean_ctor_set(v___x_1169_, 1, v_arg_1167_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg(v___x_1166_, v_e_1144_, v___x_1169_, v_a_1145_, v_a_1146_, v_a_1147_, v_a_1148_, v_a_1149_, v_a_1150_, v_a_1151_, v_a_1152_, v_a_1153_, v_a_1154_);
v___y_1170_ = _res.v0;
v___y_1171_ = _res.v1;
}
if (v___y_1171_ == 0)
{
lean_object* v_fst_1172_; 
v_fst_1172_ = lean_ctor_get(v___y_1170_, 0);
lean_inc(v_fst_1172_);
lean_dec(v___y_1170_);
if (!lean_is_scalar(v_fst_1172_))
{
lean_object* v_val_1176_; uint8_t v_tag_1177_; 
v_val_1176_ = lean_ctor_get(v_fst_1172_, 0);
lean_inc(v_val_1176_);
lean_dec_ref_known(v_fst_1172_, 1);
v_tag_1177_ = 0;
struct lean_results_1 _res = {v_val_1176_, v_tag_1177_};
return _res;
}
else
{
uint8_t v___x_1173_; uint8_t v_tag_1174_; lean_object* v___x_1175_; 
v___x_1173_ = 0;
v_tag_1174_ = 0;
v___x_1175_ = lean_box(v___x_1173_);
struct lean_results_1 _res = {v___x_1175_, v_tag_1174_};
return _res;
}
}
else
{
uint8_t v_tag_1178_; 
v_tag_1178_ = 1;
struct lean_results_1 _res = {v___y_1170_, v_tag_1178_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1179_; 
lean_dec_ref(v_e_1144_);
v_tag_1179_ = 1;
struct lean_results_1 _res = {v___y_1160_, v_tag_1179_};
return _res;
}
v___jp_1156_:
{
uint8_t v___x_1157_; uint8_t v_tag_1158_; lean_object* v___x_1159_; 
v___x_1157_ = 0;
v_tag_1158_ = 0;
v___x_1159_ = lean_box(v___x_1157_);
struct lean_results_1 _res = {v___x_1159_, v_tag_1158_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied___boxed(lean_object* v_e_1180_, lean_object* v_a_1181_, lean_object* v_a_1182_, lean_object* v_a_1183_, lean_object* v_a_1184_, lean_object* v_a_1185_, lean_object* v_a_1186_, lean_object* v_a_1187_, lean_object* v_a_1188_, lean_object* v_a_1189_, lean_object* v_a_1190_, lean_object* v_a_1191_){
_start:
{
lean_object* v_res_1192_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied(v_e_1180_, v_a_1181_, v_a_1182_, v_a_1183_, v_a_1184_, v_a_1185_, v_a_1186_, v_a_1187_, v_a_1188_, v_a_1189_, v_a_1190_);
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
return v_res_1192_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0(lean_object* v_cls_1193_, lean_object* v_msg_1194_, lean_object* v___y_1195_, lean_object* v___y_1196_, lean_object* v___y_1197_, lean_object* v___y_1198_, lean_object* v___y_1199_, lean_object* v___y_1200_, lean_object* v___y_1201_, lean_object* v___y_1202_, lean_object* v___y_1203_, lean_object* v___y_1204_){
_start:
{
return l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v_cls_1193_, v_msg_1194_, v___y_1201_, v___y_1202_, v___y_1203_, v___y_1204_);
}
}
LEAN_EXPORT lean_object* l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___boxed(lean_object* v_cls_1208_, lean_object* v_msg_1209_, lean_object* v___y_1210_, lean_object* v___y_1211_, lean_object* v___y_1212_, lean_object* v___y_1213_, lean_object* v___y_1214_, lean_object* v___y_1215_, lean_object* v___y_1216_, lean_object* v___y_1217_, lean_object* v___y_1218_, lean_object* v___y_1219_, lean_object* v___y_1220_){
_start:
{
lean_object* v_res_1221_; 
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0(v_cls_1208_, v_msg_1209_, v___y_1210_, v___y_1211_, v___y_1212_, v___y_1213_, v___y_1214_, v___y_1215_, v___y_1216_, v___y_1217_, v___y_1218_, v___y_1219_);
v_res_1221_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1221_, 0, _res.v0);
}
lean_dec(v___y_1219_);
lean_dec_ref(v___y_1218_);
lean_dec(v___y_1217_);
lean_dec_ref(v___y_1216_);
lean_dec(v___y_1215_);
lean_dec_ref(v___y_1214_);
lean_dec(v___y_1213_);
lean_dec_ref(v___y_1212_);
lean_dec(v___y_1211_);
lean_dec(v___y_1210_);
return v_res_1221_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1(uint8_t v___x_1222_, lean_object* v_e_1223_, lean_object* v_inst_1224_, lean_object* v_a_1225_, lean_object* v___y_1226_, lean_object* v___y_1227_, lean_object* v___y_1228_, lean_object* v___y_1229_, lean_object* v___y_1230_, lean_object* v___y_1231_, lean_object* v___y_1232_, lean_object* v___y_1233_, lean_object* v___y_1234_, lean_object* v___y_1235_){
_start:
{
return l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg(v___x_1222_, v_e_1223_, v_a_1225_, v___y_1226_, v___y_1227_, v___y_1228_, v___y_1229_, v___y_1230_, v___y_1231_, v___y_1232_, v___y_1233_, v___y_1234_, v___y_1235_);
}
}
LEAN_EXPORT lean_object* l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___boxed(lean_object* v___x_1239_, lean_object* v_e_1240_, lean_object* v_inst_1241_, lean_object* v_a_1242_, lean_object* v___y_1243_, lean_object* v___y_1244_, lean_object* v___y_1245_, lean_object* v___y_1246_, lean_object* v___y_1247_, lean_object* v___y_1248_, lean_object* v___y_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_){
_start:
{
uint8_t v___x_20729__boxed_1254_; lean_object* v_res_1255_; 
v___x_20729__boxed_1254_ = lean_unbox(v___x_1239_);
{
struct lean_results_1 _res = l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1(v___x_20729__boxed_1254_, v_e_1240_, v_inst_1241_, v_a_1242_, v___y_1243_, v___y_1244_, v___y_1245_, v___y_1246_, v___y_1247_, v___y_1248_, v___y_1249_, v___y_1250_, v___y_1251_, v___y_1252_);
v_res_1255_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1255_, 0, _res.v0);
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
return v_res_1255_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg___lam__0(lean_object* v_k_1256_, lean_object* v___y_1257_, lean_object* v___y_1258_, lean_object* v___y_1259_, lean_object* v___y_1260_, lean_object* v___y_1261_, lean_object* v___y_1262_, lean_object* v_b_1263_, lean_object* v_c_1264_, lean_object* v___y_1265_, lean_object* v___y_1266_, lean_object* v___y_1267_, lean_object* v___y_1268_){
_start:
{
lean_object* v___x_1270_; 
lean_inc(v___y_1268_);
lean_inc_ref(v___y_1267_);
lean_inc(v___y_1266_);
lean_inc_ref(v___y_1265_);
lean_inc(v___y_1262_);
lean_inc_ref(v___y_1261_);
lean_inc(v___y_1260_);
lean_inc_ref(v___y_1259_);
lean_inc(v___y_1258_);
lean_inc(v___y_1257_);
v___x_1270_ = lean_apply_13(v_k_1256_, v_b_1263_, v_c_1264_, v___y_1257_, v___y_1258_, v___y_1259_, v___y_1260_, v___y_1261_, v___y_1262_, v___y_1265_, v___y_1266_, v___y_1267_, v___y_1268_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1270_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1270_);
lean_dec_ref(v___x_1270_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg___lam__0___boxed(lean_object* v_k_1271_, lean_object* v___y_1272_, lean_object* v___y_1273_, lean_object* v___y_1274_, lean_object* v___y_1275_, lean_object* v___y_1276_, lean_object* v___y_1277_, lean_object* v_b_1278_, lean_object* v_c_1279_, lean_object* v___y_1280_, lean_object* v___y_1281_, lean_object* v___y_1282_, lean_object* v___y_1283_, lean_object* v___y_1284_){
_start:
{
lean_object* v_res_1285_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg___lam__0(v_k_1271_, v___y_1272_, v___y_1273_, v___y_1274_, v___y_1275_, v___y_1276_, v___y_1277_, v_b_1278_, v_c_1279_, v___y_1280_, v___y_1281_, v___y_1282_, v___y_1283_);
v_res_1285_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1285_, 0, _res.v0);
}
lean_dec(v___y_1283_);
lean_dec_ref(v___y_1282_);
lean_dec(v___y_1281_);
lean_dec_ref(v___y_1280_);
lean_dec(v___y_1277_);
lean_dec_ref(v___y_1276_);
lean_dec(v___y_1275_);
lean_dec_ref(v___y_1274_);
lean_dec(v___y_1273_);
lean_dec(v___y_1272_);
return v_res_1285_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg(lean_object* v_type_1286_, lean_object* v_k_1287_, uint8_t v_cleanupAnnotations_1288_, uint8_t v_whnfType_1289_, lean_object* v___y_1290_, lean_object* v___y_1291_, lean_object* v___y_1292_, lean_object* v___y_1293_, lean_object* v___y_1294_, lean_object* v___y_1295_, lean_object* v___y_1296_, lean_object* v___y_1297_, lean_object* v___y_1298_, lean_object* v___y_1299_){
_start:
{
lean_object* v___f_1301_; lean_object* v___y_1302_; uint8_t v___y_1303_; 
lean_inc(v___y_1295_);
lean_inc_ref(v___y_1294_);
lean_inc(v___y_1293_);
lean_inc_ref(v___y_1292_);
lean_inc(v___y_1291_);
lean_inc(v___y_1290_);
v___f_1301_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg___lam__0___boxed), 14, 7);
lean_closure_set(v___f_1301_, 0, v_k_1287_);
lean_closure_set(v___f_1301_, 1, v___y_1290_);
lean_closure_set(v___f_1301_, 2, v___y_1291_);
lean_closure_set(v___f_1301_, 3, v___y_1292_);
lean_closure_set(v___f_1301_, 4, v___y_1293_);
lean_closure_set(v___f_1301_, 5, v___y_1294_);
lean_closure_set(v___f_1301_, 6, v___y_1295_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_1286_, v___f_1301_, v_cleanupAnnotations_1288_, v_whnfType_1289_, v___y_1296_, v___y_1297_, v___y_1298_, v___y_1299_);
v___y_1302_ = _res.v0;
v___y_1303_ = _res.v1;
}
if (v___y_1303_ == 0)
{
struct lean_results_1 _res = {v___y_1302_, v___y_1303_};
return _res;
}
else
{
uint8_t v_tag_1304_; 
v_tag_1304_ = 1;
struct lean_results_1 _res = {v___y_1302_, v_tag_1304_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg___boxed(lean_object* v_type_1305_, lean_object* v_k_1306_, lean_object* v_cleanupAnnotations_1307_, lean_object* v_whnfType_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_, lean_object* v___y_1312_, lean_object* v___y_1313_, lean_object* v___y_1314_, lean_object* v___y_1315_, lean_object* v___y_1316_, lean_object* v___y_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1320_; uint8_t v_whnfType_boxed_1321_; lean_object* v_res_1322_; 
v_cleanupAnnotations_boxed_1320_ = lean_unbox(v_cleanupAnnotations_1307_);
v_whnfType_boxed_1321_ = lean_unbox(v_whnfType_1308_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg(v_type_1305_, v_k_1306_, v_cleanupAnnotations_boxed_1320_, v_whnfType_boxed_1321_, v___y_1309_, v___y_1310_, v___y_1311_, v___y_1312_, v___y_1313_, v___y_1314_, v___y_1315_, v___y_1316_, v___y_1317_, v___y_1318_);
v_res_1322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1322_, 0, _res.v0);
}
lean_dec(v___y_1318_);
lean_dec_ref(v___y_1317_);
lean_dec(v___y_1316_);
lean_dec_ref(v___y_1315_);
lean_dec(v___y_1314_);
lean_dec_ref(v___y_1313_);
lean_dec(v___y_1312_);
lean_dec_ref(v___y_1311_);
lean_dec(v___y_1310_);
lean_dec(v___y_1309_);
return v_res_1322_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2(lean_object* v_00_u03b1_1323_, lean_object* v_type_1324_, lean_object* v_k_1325_, uint8_t v_cleanupAnnotations_1326_, uint8_t v_whnfType_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_, lean_object* v___y_1334_, lean_object* v___y_1335_, lean_object* v___y_1336_, lean_object* v___y_1337_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg(v_type_1324_, v_k_1325_, v_cleanupAnnotations_1326_, v_whnfType_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_, v___y_1334_, v___y_1335_, v___y_1336_, v___y_1337_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___boxed(lean_object* v_00_u03b1_1341_, lean_object* v_type_1342_, lean_object* v_k_1343_, lean_object* v_cleanupAnnotations_1344_, lean_object* v_whnfType_1345_, lean_object* v___y_1346_, lean_object* v___y_1347_, lean_object* v___y_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_, lean_object* v___y_1355_, lean_object* v___y_1356_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_1357_; uint8_t v_whnfType_boxed_1358_; lean_object* v_res_1359_; 
v_cleanupAnnotations_boxed_1357_ = lean_unbox(v_cleanupAnnotations_1344_);
v_whnfType_boxed_1358_ = lean_unbox(v_whnfType_1345_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2(v_00_u03b1_1341_, v_type_1342_, v_k_1343_, v_cleanupAnnotations_boxed_1357_, v_whnfType_boxed_1358_, v___y_1346_, v___y_1347_, v___y_1348_, v___y_1349_, v___y_1350_, v___y_1351_, v___y_1352_, v___y_1353_, v___y_1354_, v___y_1355_);
v_res_1359_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1359_, 0, _res.v0);
}
lean_dec(v___y_1355_);
lean_dec_ref(v___y_1354_);
lean_dec(v___y_1353_);
lean_dec_ref(v___y_1352_);
lean_dec(v___y_1351_);
lean_dec_ref(v___y_1350_);
lean_dec(v___y_1349_);
lean_dec_ref(v___y_1348_);
lean_dec(v___y_1347_);
lean_dec(v___y_1346_);
return v_res_1359_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___redArg(lean_object* v_msg_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_){
_start:
{
lean_object* v_ref_1366_; lean_object* v___y_1367_; uint8_t v___y_1368_; lean_object* v___x_1369_; uint8_t v_tag_1370_; 
v_ref_1366_ = lean_ctor_get(v___y_1363_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0_spec__0(v_msg_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_);
v___y_1367_ = _res.v0;
v___y_1368_ = _res.v1;
}
lean_inc(v_ref_1366_);
v___x_1369_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1369_, 0, v_ref_1366_);
lean_ctor_set(v___x_1369_, 1, v___y_1367_);
v_tag_1370_ = 1;
struct lean_results_1 _res = {v___x_1369_, v_tag_1370_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___redArg___boxed(lean_object* v_msg_1371_, lean_object* v___y_1372_, lean_object* v___y_1373_, lean_object* v___y_1374_, lean_object* v___y_1375_, lean_object* v___y_1376_){
_start:
{
lean_object* v_res_1377_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_1371_, v___y_1372_, v___y_1373_, v___y_1374_, v___y_1375_);
v_res_1377_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1377_, 0, _res.v0);
}
lean_dec(v___y_1375_);
lean_dec_ref(v___y_1374_);
lean_dec(v___y_1373_);
lean_dec_ref(v___y_1372_);
return v_res_1377_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(lean_object* v_ref_1378_, lean_object* v_msg_1379_, lean_object* v___y_1380_, lean_object* v___y_1381_, lean_object* v___y_1382_, lean_object* v___y_1383_, lean_object* v___y_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v_toCold_1391_; lean_object* v_currRecDepth_1392_; lean_object* v_ref_1393_; uint16_t v_optionFlags_1394_; uint8_t v_suppressElabErrors_1395_; uint8_t v_checkDeprecated_1396_; uint8_t v_isRecordingDeps_1397_; lean_object* v_ref_1398_; lean_object* v___x_1399_; lean_object* v___y_1400_; uint8_t v___y_1401_; 
v_toCold_1391_ = lean_ctor_get(v___y_1388_, 0);
v_currRecDepth_1392_ = lean_ctor_get(v___y_1388_, 1);
v_ref_1393_ = lean_ctor_get(v___y_1388_, 2);
v_optionFlags_1394_ = lean_ctor_get_uint16(v___y_1388_, sizeof(void*)*3);
v_suppressElabErrors_1395_ = lean_ctor_get_uint8(v___y_1388_, sizeof(void*)*3 + 2);
v_checkDeprecated_1396_ = lean_ctor_get_uint8(v___y_1388_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1397_ = lean_ctor_get_uint8(v___y_1388_, sizeof(void*)*3 + 4);
v_ref_1398_ = l_Lean_replaceRef(v_ref_1378_, v_ref_1393_);
lean_inc(v_currRecDepth_1392_);
lean_inc_ref(v_toCold_1391_);
v___x_1399_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1399_, 0, v_toCold_1391_);
lean_ctor_set(v___x_1399_, 1, v_currRecDepth_1392_);
lean_ctor_set(v___x_1399_, 2, v_ref_1398_);
lean_ctor_set_uint16(v___x_1399_, sizeof(void*)*3, v_optionFlags_1394_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*3 + 2, v_suppressElabErrors_1395_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*3 + 3, v_checkDeprecated_1396_);
lean_ctor_set_uint8(v___x_1399_, sizeof(void*)*3 + 4, v_isRecordingDeps_1397_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_1379_, v___y_1386_, v___y_1387_, v___x_1399_, v___y_1389_);
v___y_1400_ = _res.v0;
v___y_1401_ = _res.v1;
}
lean_dec_ref_known(v___x_1399_, 3);
struct lean_results_1 _res = {v___y_1400_, v___y_1401_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg___boxed(lean_object* v_ref_1402_, lean_object* v_msg_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_, lean_object* v___y_1406_, lean_object* v___y_1407_, lean_object* v___y_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_, lean_object* v___y_1413_, lean_object* v___y_1414_){
_start:
{
lean_object* v_res_1415_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_1402_, v_msg_1403_, v___y_1404_, v___y_1405_, v___y_1406_, v___y_1407_, v___y_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_, v___y_1413_);
v_res_1415_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1415_, 0, _res.v0);
}
lean_dec(v___y_1413_);
lean_dec_ref(v___y_1412_);
lean_dec(v___y_1411_);
lean_dec_ref(v___y_1410_);
lean_dec(v___y_1409_);
lean_dec_ref(v___y_1408_);
lean_dec(v___y_1407_);
lean_dec_ref(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec(v___y_1404_);
lean_dec(v_ref_1402_);
return v_res_1415_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0(void){
_start:
{
lean_object* v___x_1416_; 
v___x_1416_ = l_Lean_PersistentHashMap_mkEmptyEntriesArray___redArg();
return v___x_1416_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1(void){
_start:
{
lean_object* v___x_1417_; lean_object* v___x_1418_; 
v___x_1417_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__0);
v___x_1418_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1418_, 0, v___x_1417_);
return v___x_1418_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2(void){
_start:
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; 
v___x_1419_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_1420_ = lean_unsigned_to_nat(0u);
v___x_1421_ = lean_alloc_ctor(0, 11, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1420_);
lean_ctor_set(v___x_1421_, 1, v___x_1420_);
lean_ctor_set(v___x_1421_, 2, v___x_1420_);
lean_ctor_set(v___x_1421_, 3, v___x_1420_);
lean_ctor_set(v___x_1421_, 4, v___x_1419_);
lean_ctor_set(v___x_1421_, 5, v___x_1419_);
lean_ctor_set(v___x_1421_, 6, v___x_1419_);
lean_ctor_set(v___x_1421_, 7, v___x_1419_);
lean_ctor_set(v___x_1421_, 8, v___x_1419_);
lean_ctor_set(v___x_1421_, 9, v___x_1419_);
lean_ctor_set(v___x_1421_, 10, v___x_1419_);
return v___x_1421_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3(void){
_start:
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; 
v___x_1422_ = lean_unsigned_to_nat(32u);
v___x_1423_ = lean_mk_empty_array_with_capacity(v___x_1422_);
v___x_1424_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1424_, 0, v___x_1423_);
return v___x_1424_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4(void){
_start:
{
size_t v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; lean_object* v___x_1428_; lean_object* v___x_1429_; lean_object* v___x_1430_; 
v___x_1425_ = ((size_t)5ULL);
v___x_1426_ = lean_unsigned_to_nat(0u);
v___x_1427_ = lean_unsigned_to_nat(32u);
v___x_1428_ = lean_mk_empty_array_with_capacity(v___x_1427_);
v___x_1429_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__3);
v___x_1430_ = lean_alloc_ctor(0, 4, sizeof(size_t)*1);
lean_ctor_set(v___x_1430_, 0, v___x_1429_);
lean_ctor_set(v___x_1430_, 1, v___x_1428_);
lean_ctor_set(v___x_1430_, 2, v___x_1426_);
lean_ctor_set(v___x_1430_, 3, v___x_1426_);
lean_ctor_set_usize(v___x_1430_, 4, v___x_1425_);
return v___x_1430_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5(void){
_start:
{
lean_object* v___x_1431_; lean_object* v___x_1432_; lean_object* v___x_1433_; lean_object* v___x_1434_; 
v___x_1431_ = lean_box(1);
v___x_1432_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__4);
v___x_1433_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__1);
v___x_1434_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1434_, 0, v___x_1433_);
lean_ctor_set(v___x_1434_, 1, v___x_1432_);
lean_ctor_set(v___x_1434_, 2, v___x_1431_);
return v___x_1434_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7(void){
_start:
{
lean_object* v___x_1436_; lean_object* v___x_1437_; 
v___x_1436_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__6));
v___x_1437_ = l_Lean_stringToMessageData(v___x_1436_);
return v___x_1437_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9(void){
_start:
{
lean_object* v___x_1439_; lean_object* v___x_1440_; 
v___x_1439_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__8));
v___x_1440_ = l_Lean_stringToMessageData(v___x_1439_);
return v___x_1440_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11(void){
_start:
{
lean_object* v___x_1442_; lean_object* v___x_1443_; 
v___x_1442_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__10));
v___x_1443_ = l_Lean_stringToMessageData(v___x_1442_);
return v___x_1443_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13(void){
_start:
{
lean_object* v___x_1445_; lean_object* v___x_1446_; 
v___x_1445_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__12));
v___x_1446_ = l_Lean_stringToMessageData(v___x_1445_);
return v___x_1446_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15(void){
_start:
{
lean_object* v___x_1448_; lean_object* v___x_1449_; 
v___x_1448_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__14));
v___x_1449_ = l_Lean_stringToMessageData(v___x_1448_);
return v___x_1449_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17(void){
_start:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__16));
v___x_1452_ = l_Lean_stringToMessageData(v___x_1451_);
return v___x_1452_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19(void){
_start:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; 
v___x_1454_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__18));
v___x_1455_ = l_Lean_stringToMessageData(v___x_1454_);
return v___x_1455_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21(void){
_start:
{
lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1457_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__20));
v___x_1458_ = l_Lean_stringToMessageData(v___x_1457_);
return v___x_1458_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23(void){
_start:
{
lean_object* v___x_1460_; lean_object* v___x_1461_; 
v___x_1460_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__22));
v___x_1461_ = l_Lean_stringToMessageData(v___x_1460_);
return v___x_1461_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25(void){
_start:
{
lean_object* v___x_1463_; lean_object* v___x_1464_; 
v___x_1463_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__24));
v___x_1464_ = l_Lean_stringToMessageData(v___x_1463_);
return v___x_1464_;
}
}
static lean_object* _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27(void){
_start:
{
lean_object* v___x_1466_; lean_object* v___x_1467_; 
v___x_1466_ = ((lean_object*)(l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__26));
v___x_1467_ = l_Lean_stringToMessageData(v___x_1466_);
return v___x_1467_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(lean_object* v_msg_1468_, lean_object* v_declHint_1469_, lean_object* v___y_1470_){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; lean_object* v_env_1474_; uint8_t v___x_1475_; 
v___x_1472_ = lean_box(0);
v___x_1473_ = lean_st_ref_get(v___y_1470_);
v_env_1474_ = lean_ctor_get(v___x_1473_, 0);
lean_inc_ref(v_env_1474_);
lean_dec(v___x_1473_);
v___x_1475_ = l_Lean_Name_isAnonymous(v_declHint_1469_);
if (v___x_1475_ == 0)
{
uint8_t v_isExporting_1476_; 
v_isExporting_1476_ = lean_ctor_get_uint8(v_env_1474_, sizeof(void*)*13);
if (v_isExporting_1476_ == 0)
{
uint8_t v_tag_1477_; 
lean_dec_ref(v_env_1474_);
lean_dec(v_declHint_1469_);
v_tag_1477_ = 0;
struct lean_results_1 _res = {v_msg_1468_, v_tag_1477_};
return _res;
}
else
{
lean_object* v___x_1478_; uint8_t v___x_1479_; 
lean_inc_ref(v_env_1474_);
v___x_1478_ = l_Lean_Environment_setExporting(v_env_1474_, v___x_1475_);
v___x_1479_ = l_Lean_Environment_contains(v___x_1478_, v_declHint_1469_, v_isExporting_1476_);
if (v___x_1479_ == 0)
{
uint8_t v_tag_1480_; 
lean_dec_ref(v___x_1478_);
lean_dec_ref(v_env_1474_);
lean_dec(v_declHint_1469_);
v_tag_1480_ = 0;
struct lean_results_1 _res = {v_msg_1468_, v_tag_1480_};
return _res;
}
else
{
lean_object* v___x_1481_; lean_object* v___x_1482_; lean_object* v___x_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v_c_1486_; lean_object* v___x_1487_; 
v___x_1481_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__2);
v___x_1482_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__5);
v___x_1483_ = l_Lean_Options_empty;
lean_inc_ref(v___x_1478_);
v___x_1484_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1484_, 0, v___x_1478_);
lean_ctor_set(v___x_1484_, 1, v___x_1481_);
lean_ctor_set(v___x_1484_, 2, v___x_1482_);
lean_ctor_set(v___x_1484_, 3, v___x_1483_);
lean_inc(v_declHint_1469_);
v___x_1485_ = l_Lean_MessageData_ofConstName(v_declHint_1469_, v___x_1475_);
v_c_1486_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v_c_1486_, 0, v___x_1484_);
lean_ctor_set(v_c_1486_, 1, v___x_1485_);
v___x_1487_ = l_Lean_Environment_getModuleIdxFor_x3f(v___x_1478_, v_declHint_1469_);
lean_dec_ref(v___x_1478_);
if (!lean_is_scalar(v___x_1487_))
{
lean_object* v_val_1495_; lean_object* v___x_1496_; lean_object* v_modules_1497_; lean_object* v_moduleNames_1498_; lean_object* v_mod_1499_; uint8_t v___x_1512_; 
v_val_1495_ = lean_ctor_get(v___x_1487_, 0);
lean_inc(v_val_1495_);
lean_dec_ref_known(v___x_1487_, 1);
v___x_1496_ = l_Lean_Environment_header(v_env_1474_);
lean_dec_ref(v_env_1474_);
v_modules_1497_ = lean_ctor_get(v___x_1496_, 3);
lean_inc_ref(v_modules_1497_);
v_moduleNames_1498_ = lean_ctor_get(v___x_1496_, 4);
lean_inc_ref(v_moduleNames_1498_);
lean_dec_ref(v___x_1496_);
v_mod_1499_ = lean_array_get(v___x_1472_, v_moduleNames_1498_, v_val_1495_);
lean_dec_ref(v_moduleNames_1498_);
v___x_1512_ = l_Lean_isPrivateName(v_declHint_1469_);
lean_dec(v_declHint_1469_);
if (v___x_1512_ == 0)
{
lean_object* v___x_1513_; uint8_t v___x_1514_; 
v___x_1513_ = lean_array_get_size(v_modules_1497_);
v___x_1514_ = lean_nat_dec_lt(v_val_1495_, v___x_1513_);
if (v___x_1514_ == 0)
{
lean_dec_ref(v_modules_1497_);
lean_dec(v_val_1495_);
goto v___jp_1500_;
}
else
{
lean_object* v___x_1515_; lean_object* v_toImport_1516_; uint8_t v_isExported_1517_; 
v___x_1515_ = lean_array_fget(v_modules_1497_, v_val_1495_);
lean_dec(v_val_1495_);
lean_dec_ref(v_modules_1497_);
v_toImport_1516_ = lean_ctor_get(v___x_1515_, 0);
lean_inc_ref(v_toImport_1516_);
lean_dec(v___x_1515_);
v_isExported_1517_ = lean_ctor_get_uint8(v_toImport_1516_, sizeof(void*)*1 + 1);
lean_dec_ref(v_toImport_1516_);
if (v_isExported_1517_ == 0)
{
goto v___jp_1500_;
}
else
{
lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v___x_1525_; lean_object* v___x_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; uint8_t v_tag_1531_; 
v___x_1518_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__17);
v___x_1519_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1519_, 0, v___x_1518_);
lean_ctor_set(v___x_1519_, 1, v_c_1486_);
v___x_1520_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__19);
v___x_1521_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1521_, 0, v___x_1519_);
lean_ctor_set(v___x_1521_, 1, v___x_1520_);
v___x_1522_ = l_Lean_MessageData_ofName(v_mod_1499_);
lean_inc_ref(v___x_1522_);
v___x_1523_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1523_, 0, v___x_1521_);
lean_ctor_set(v___x_1523_, 1, v___x_1522_);
v___x_1524_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__21);
v___x_1525_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1525_, 0, v___x_1523_);
lean_ctor_set(v___x_1525_, 1, v___x_1524_);
v___x_1526_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1525_);
lean_ctor_set(v___x_1526_, 1, v___x_1522_);
v___x_1527_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__23);
v___x_1528_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1526_);
lean_ctor_set(v___x_1528_, 1, v___x_1527_);
v___x_1529_ = l_Lean_MessageData_note(v___x_1528_);
v___x_1530_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1530_, 0, v_msg_1468_);
lean_ctor_set(v___x_1530_, 1, v___x_1529_);
v_tag_1531_ = 0;
struct lean_results_1 _res = {v___x_1530_, v_tag_1531_};
return _res;
}
}
}
else
{
lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v___x_1534_; lean_object* v___x_1535_; lean_object* v___x_1536_; lean_object* v___x_1537_; lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; lean_object* v___x_1541_; uint8_t v_tag_1542_; 
lean_dec_ref(v_modules_1497_);
lean_dec(v_val_1495_);
v___x_1532_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_1533_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1533_, 0, v___x_1532_);
lean_ctor_set(v___x_1533_, 1, v_c_1486_);
v___x_1534_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__25);
v___x_1535_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1535_, 0, v___x_1533_);
lean_ctor_set(v___x_1535_, 1, v___x_1534_);
v___x_1536_ = l_Lean_MessageData_ofName(v_mod_1499_);
v___x_1537_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1537_, 0, v___x_1535_);
lean_ctor_set(v___x_1537_, 1, v___x_1536_);
v___x_1538_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__27);
v___x_1539_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1539_, 0, v___x_1537_);
lean_ctor_set(v___x_1539_, 1, v___x_1538_);
v___x_1540_ = l_Lean_MessageData_note(v___x_1539_);
v___x_1541_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1541_, 0, v_msg_1468_);
lean_ctor_set(v___x_1541_, 1, v___x_1540_);
v_tag_1542_ = 0;
struct lean_results_1 _res = {v___x_1541_, v_tag_1542_};
return _res;
}
v___jp_1500_:
{
lean_object* v___x_1501_; lean_object* v___x_1502_; lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v___x_1509_; lean_object* v___x_1510_; uint8_t v_tag_1511_; 
v___x_1501_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__11);
v___x_1502_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1502_, 0, v___x_1501_);
lean_ctor_set(v___x_1502_, 1, v_c_1486_);
v___x_1503_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__13);
v___x_1504_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1502_);
lean_ctor_set(v___x_1504_, 1, v___x_1503_);
v___x_1505_ = l_Lean_MessageData_ofName(v_mod_1499_);
v___x_1506_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1506_, 0, v___x_1504_);
lean_ctor_set(v___x_1506_, 1, v___x_1505_);
v___x_1507_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__15);
v___x_1508_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1508_, 0, v___x_1506_);
lean_ctor_set(v___x_1508_, 1, v___x_1507_);
v___x_1509_ = l_Lean_MessageData_note(v___x_1508_);
v___x_1510_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1510_, 0, v_msg_1468_);
lean_ctor_set(v___x_1510_, 1, v___x_1509_);
v_tag_1511_ = 0;
struct lean_results_1 _res = {v___x_1510_, v_tag_1511_};
return _res;
}
}
else
{
lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v___x_1492_; lean_object* v___x_1493_; uint8_t v_tag_1494_; 
lean_dec_ref(v_env_1474_);
lean_dec(v_declHint_1469_);
v___x_1488_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__7);
v___x_1489_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
lean_ctor_set(v___x_1489_, 1, v_c_1486_);
v___x_1490_ = lean_obj_once(&l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9, &l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9_once, _init_l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___closed__9);
v___x_1491_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1491_, 0, v___x_1489_);
lean_ctor_set(v___x_1491_, 1, v___x_1490_);
v___x_1492_ = l_Lean_MessageData_note(v___x_1491_);
v___x_1493_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1493_, 0, v_msg_1468_);
lean_ctor_set(v___x_1493_, 1, v___x_1492_);
v_tag_1494_ = 0;
struct lean_results_1 _res = {v___x_1493_, v_tag_1494_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1543_; 
lean_dec_ref(v_env_1474_);
lean_dec(v_declHint_1469_);
v_tag_1543_ = 0;
struct lean_results_1 _res = {v_msg_1468_, v_tag_1543_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg___boxed(lean_object* v_msg_1544_, lean_object* v_declHint_1545_, lean_object* v___y_1546_, lean_object* v___y_1547_){
_start:
{
lean_object* v_res_1548_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1544_, v_declHint_1545_, v___y_1546_);
v_res_1548_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1548_, 0, _res.v0);
}
lean_dec(v___y_1546_);
return v_res_1548_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6(lean_object* v_msg_1549_, lean_object* v_declHint_1550_, lean_object* v___y_1551_, lean_object* v___y_1552_, lean_object* v___y_1553_, lean_object* v___y_1554_, lean_object* v___y_1555_, lean_object* v___y_1556_, lean_object* v___y_1557_, lean_object* v___y_1558_, lean_object* v___y_1559_, lean_object* v___y_1560_){
_start:
{
lean_object* v___y_1562_; uint8_t v___y_1563_; lean_object* v___x_1564_; lean_object* v___x_1565_; uint8_t v_tag_1566_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_1549_, v_declHint_1550_, v___y_1560_);
v___y_1562_ = _res.v0;
v___y_1563_ = _res.v1;
}
v___x_1564_ = l_Lean_unknownIdentifierMessageTag;
v___x_1565_ = lean_alloc_ctor(9, 2, 0);
lean_ctor_set(v___x_1565_, 0, v___x_1564_);
lean_ctor_set(v___x_1565_, 1, v___y_1562_);
v_tag_1566_ = 0;
struct lean_results_1 _res = {v___x_1565_, v_tag_1566_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6___boxed(lean_object* v_msg_1567_, lean_object* v_declHint_1568_, lean_object* v___y_1569_, lean_object* v___y_1570_, lean_object* v___y_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_, lean_object* v___y_1577_, lean_object* v___y_1578_, lean_object* v___y_1579_){
_start:
{
lean_object* v_res_1580_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6(v_msg_1567_, v_declHint_1568_, v___y_1569_, v___y_1570_, v___y_1571_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_, v___y_1576_, v___y_1577_, v___y_1578_);
v_res_1580_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1580_, 0, _res.v0);
}
lean_dec(v___y_1578_);
lean_dec_ref(v___y_1577_);
lean_dec(v___y_1576_);
lean_dec_ref(v___y_1575_);
lean_dec(v___y_1574_);
lean_dec_ref(v___y_1573_);
lean_dec(v___y_1572_);
lean_dec_ref(v___y_1571_);
lean_dec(v___y_1570_);
lean_dec(v___y_1569_);
return v_res_1580_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(lean_object* v_ref_1581_, lean_object* v_msg_1582_, lean_object* v_declHint_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_, lean_object* v___y_1586_, lean_object* v___y_1587_, lean_object* v___y_1588_, lean_object* v___y_1589_, lean_object* v___y_1590_, lean_object* v___y_1591_, lean_object* v___y_1592_, lean_object* v___y_1593_){
_start:
{
lean_object* v___y_1595_; uint8_t v___y_1596_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6(v_msg_1582_, v_declHint_1583_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_);
v___y_1595_ = _res.v0;
v___y_1596_ = _res.v1;
}
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_1581_, v___y_1595_, v___y_1584_, v___y_1585_, v___y_1586_, v___y_1587_, v___y_1588_, v___y_1589_, v___y_1590_, v___y_1591_, v___y_1592_, v___y_1593_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___redArg___boxed(lean_object* v_ref_1599_, lean_object* v_msg_1600_, lean_object* v_declHint_1601_, lean_object* v___y_1602_, lean_object* v___y_1603_, lean_object* v___y_1604_, lean_object* v___y_1605_, lean_object* v___y_1606_, lean_object* v___y_1607_, lean_object* v___y_1608_, lean_object* v___y_1609_, lean_object* v___y_1610_, lean_object* v___y_1611_, lean_object* v___y_1612_){
_start:
{
lean_object* v_res_1613_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_ref_1599_, v_msg_1600_, v_declHint_1601_, v___y_1602_, v___y_1603_, v___y_1604_, v___y_1605_, v___y_1606_, v___y_1607_, v___y_1608_, v___y_1609_, v___y_1610_, v___y_1611_);
v_res_1613_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1613_, 0, _res.v0);
}
lean_dec(v___y_1611_);
lean_dec_ref(v___y_1610_);
lean_dec(v___y_1609_);
lean_dec_ref(v___y_1608_);
lean_dec(v___y_1607_);
lean_dec_ref(v___y_1606_);
lean_dec(v___y_1605_);
lean_dec_ref(v___y_1604_);
lean_dec(v___y_1603_);
lean_dec(v___y_1602_);
lean_dec(v_ref_1599_);
return v_res_1613_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__1(void){
_start:
{
lean_object* v___x_1615_; lean_object* v___x_1616_; 
v___x_1615_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__0));
v___x_1616_ = l_Lean_stringToMessageData(v___x_1615_);
return v___x_1616_;
}
}
static lean_object* _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__3(void){
_start:
{
lean_object* v___x_1618_; lean_object* v___x_1619_; 
v___x_1618_ = ((lean_object*)(l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__2));
v___x_1619_ = l_Lean_stringToMessageData(v___x_1618_);
return v___x_1619_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg(lean_object* v_ref_1620_, lean_object* v_constName_1621_, lean_object* v___y_1622_, lean_object* v___y_1623_, lean_object* v___y_1624_, lean_object* v___y_1625_, lean_object* v___y_1626_, lean_object* v___y_1627_, lean_object* v___y_1628_, lean_object* v___y_1629_, lean_object* v___y_1630_, lean_object* v___y_1631_){
_start:
{
lean_object* v___x_1633_; uint8_t v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v___x_1638_; 
v___x_1633_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__1, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__1_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__1);
v___x_1634_ = 0;
lean_inc(v_constName_1621_);
v___x_1635_ = l_Lean_MessageData_ofConstName(v_constName_1621_, v___x_1634_);
v___x_1636_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1636_, 0, v___x_1633_);
lean_ctor_set(v___x_1636_, 1, v___x_1635_);
v___x_1637_ = lean_obj_once(&l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__3, &l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__3_once, _init_l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___closed__3);
v___x_1638_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1638_, 0, v___x_1636_);
lean_ctor_set(v___x_1638_, 1, v___x_1637_);
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_ref_1620_, v___x_1638_, v_constName_1621_, v___y_1622_, v___y_1623_, v___y_1624_, v___y_1625_, v___y_1626_, v___y_1627_, v___y_1628_, v___y_1629_, v___y_1630_, v___y_1631_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg___boxed(lean_object* v_ref_1641_, lean_object* v_constName_1642_, lean_object* v___y_1643_, lean_object* v___y_1644_, lean_object* v___y_1645_, lean_object* v___y_1646_, lean_object* v___y_1647_, lean_object* v___y_1648_, lean_object* v___y_1649_, lean_object* v___y_1650_, lean_object* v___y_1651_, lean_object* v___y_1652_, lean_object* v___y_1653_){
_start:
{
lean_object* v_res_1654_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_1641_, v_constName_1642_, v___y_1643_, v___y_1644_, v___y_1645_, v___y_1646_, v___y_1647_, v___y_1648_, v___y_1649_, v___y_1650_, v___y_1651_, v___y_1652_);
v_res_1654_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1654_, 0, _res.v0);
}
lean_dec(v___y_1652_);
lean_dec_ref(v___y_1651_);
lean_dec(v___y_1650_);
lean_dec_ref(v___y_1649_);
lean_dec(v___y_1648_);
lean_dec_ref(v___y_1647_);
lean_dec(v___y_1646_);
lean_dec_ref(v___y_1645_);
lean_dec(v___y_1644_);
lean_dec(v___y_1643_);
lean_dec(v_ref_1641_);
return v_res_1654_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___redArg(lean_object* v_constName_1655_, lean_object* v___y_1656_, lean_object* v___y_1657_, lean_object* v___y_1658_, lean_object* v___y_1659_, lean_object* v___y_1660_, lean_object* v___y_1661_, lean_object* v___y_1662_, lean_object* v___y_1663_, lean_object* v___y_1664_, lean_object* v___y_1665_){
_start:
{
lean_object* v_ref_1667_; 
v_ref_1667_ = lean_ctor_get(v___y_1664_, 2);
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_1667_, v_constName_1655_, v___y_1656_, v___y_1657_, v___y_1658_, v___y_1659_, v___y_1660_, v___y_1661_, v___y_1662_, v___y_1663_, v___y_1664_, v___y_1665_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_constName_1670_, lean_object* v___y_1671_, lean_object* v___y_1672_, lean_object* v___y_1673_, lean_object* v___y_1674_, lean_object* v___y_1675_, lean_object* v___y_1676_, lean_object* v___y_1677_, lean_object* v___y_1678_, lean_object* v___y_1679_, lean_object* v___y_1680_, lean_object* v___y_1681_){
_start:
{
lean_object* v_res_1682_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___redArg(v_constName_1670_, v___y_1671_, v___y_1672_, v___y_1673_, v___y_1674_, v___y_1675_, v___y_1676_, v___y_1677_, v___y_1678_, v___y_1679_, v___y_1680_);
v_res_1682_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1682_, 0, _res.v0);
}
lean_dec(v___y_1680_);
lean_dec_ref(v___y_1679_);
lean_dec(v___y_1678_);
lean_dec_ref(v___y_1677_);
lean_dec(v___y_1676_);
lean_dec_ref(v___y_1675_);
lean_dec(v___y_1674_);
lean_dec_ref(v___y_1673_);
lean_dec(v___y_1672_);
lean_dec(v___y_1671_);
return v_res_1682_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0(lean_object* v_constName_1683_, lean_object* v___y_1684_, lean_object* v___y_1685_, lean_object* v___y_1686_, lean_object* v___y_1687_, lean_object* v___y_1688_, lean_object* v___y_1689_, lean_object* v___y_1690_, lean_object* v___y_1691_, lean_object* v___y_1692_, lean_object* v___y_1693_){
_start:
{
lean_object* v___x_1695_; lean_object* v_env_1696_; uint8_t v___x_1697_; lean_object* v___x_1698_; 
v___x_1695_ = lean_st_ref_get(v___y_1693_);
v_env_1696_ = lean_ctor_get(v___x_1695_, 0);
lean_inc_ref(v_env_1696_);
lean_dec(v___x_1695_);
v___x_1697_ = 0;
v___x_1698_ = l_Lean_Environment_find_x3f(v_env_1696_, v_constName_1683_, v___x_1697_);
lean_dec_ref(v_env_1696_);
if (!lean_is_scalar(v___x_1698_))
{
lean_object* v_val_1701_; uint8_t v_tag_1702_; 
lean_dec(v_constName_1683_);
v_val_1701_ = lean_ctor_get(v___x_1698_, 0);
lean_inc(v_val_1701_);
lean_dec_ref_known(v___x_1698_, 1);
v_tag_1702_ = 0;
struct lean_results_1 _res = {v_val_1701_, v_tag_1702_};
return _res;
}
else
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___redArg(v_constName_1683_, v___y_1684_, v___y_1685_, v___y_1686_, v___y_1687_, v___y_1688_, v___y_1689_, v___y_1690_, v___y_1691_, v___y_1692_, v___y_1693_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0___boxed(lean_object* v_constName_1703_, lean_object* v___y_1704_, lean_object* v___y_1705_, lean_object* v___y_1706_, lean_object* v___y_1707_, lean_object* v___y_1708_, lean_object* v___y_1709_, lean_object* v___y_1710_, lean_object* v___y_1711_, lean_object* v___y_1712_, lean_object* v___y_1713_, lean_object* v___y_1714_){
_start:
{
lean_object* v_res_1715_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0(v_constName_1703_, v___y_1704_, v___y_1705_, v___y_1706_, v___y_1707_, v___y_1708_, v___y_1709_, v___y_1710_, v___y_1711_, v___y_1712_, v___y_1713_);
v_res_1715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1715_, 0, _res.v0);
}
lean_dec(v___y_1713_);
lean_dec_ref(v___y_1712_);
lean_dec(v___y_1711_);
lean_dec_ref(v___y_1710_);
lean_dec(v___y_1709_);
lean_dec_ref(v___y_1708_);
lean_dec(v___y_1707_);
lean_dec_ref(v___y_1706_);
lean_dec(v___y_1705_);
lean_dec(v___y_1704_);
return v_res_1715_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0(lean_object* v_declName_1716_, lean_object* v___y_1717_, lean_object* v___y_1718_, lean_object* v___y_1719_, lean_object* v___y_1720_, lean_object* v___y_1721_, lean_object* v___y_1722_, lean_object* v___y_1723_, lean_object* v___y_1724_, lean_object* v___y_1725_, lean_object* v___y_1726_){
_start:
{
lean_object* v___y_1728_; uint8_t v___y_1729_; 
{
struct lean_results_1 _res = l_Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0(v_declName_1716_, v___y_1717_, v___y_1718_, v___y_1719_, v___y_1720_, v___y_1721_, v___y_1722_, v___y_1723_, v___y_1724_, v___y_1725_, v___y_1726_);
v___y_1728_ = _res.v0;
v___y_1729_ = _res.v1;
}
if (v___y_1729_ == 0)
{
if (lean_obj_tag(v___y_1728_) == 5)
{
lean_object* v_val_1730_; uint8_t v_hasLargeElim_1731_; uint8_t v_tag_1732_; lean_object* v___x_1733_; 
v_val_1730_ = lean_ctor_get(v___y_1728_, 0);
lean_inc_ref(v_val_1730_);
lean_dec_ref_known(v___y_1728_, 1);
v_hasLargeElim_1731_ = lean_ctor_get_uint8(v_val_1730_, sizeof(void*)*6 + 6);
lean_dec_ref(v_val_1730_);
v_tag_1732_ = 0;
v___x_1733_ = lean_box(v_hasLargeElim_1731_);
struct lean_results_1 _res = {v___x_1733_, v_tag_1732_};
return _res;
}
else
{
uint8_t v___x_1734_; uint8_t v_tag_1735_; lean_object* v___x_1736_; 
lean_dec(v___y_1728_);
v___x_1734_ = 0;
v_tag_1735_ = 0;
v___x_1736_ = lean_box(v___x_1734_);
struct lean_results_1 _res = {v___x_1736_, v_tag_1735_};
return _res;
}
}
else
{
uint8_t v_tag_1737_; 
v_tag_1737_ = 1;
struct lean_results_1 _res = {v___y_1728_, v_tag_1737_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0___boxed(lean_object* v_declName_1738_, lean_object* v___y_1739_, lean_object* v___y_1740_, lean_object* v___y_1741_, lean_object* v___y_1742_, lean_object* v___y_1743_, lean_object* v___y_1744_, lean_object* v___y_1745_, lean_object* v___y_1746_, lean_object* v___y_1747_, lean_object* v___y_1748_, lean_object* v___y_1749_){
_start:
{
lean_object* v_res_1750_; 
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0(v_declName_1738_, v___y_1739_, v___y_1740_, v___y_1741_, v___y_1742_, v___y_1743_, v___y_1744_, v___y_1745_, v___y_1746_, v___y_1747_, v___y_1748_);
v_res_1750_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1750_, 0, _res.v0);
}
lean_dec(v___y_1748_);
lean_dec_ref(v___y_1747_);
lean_dec(v___y_1746_);
lean_dec_ref(v___y_1745_);
lean_dec(v___y_1744_);
lean_dec_ref(v___y_1743_);
lean_dec(v___y_1742_);
lean_dec_ref(v___y_1741_);
lean_dec(v___y_1740_);
lean_dec(v___y_1739_);
return v_res_1750_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___boxed(lean_object** _args){
lean_object* v_e_1754_ = _args[0];
lean_object* v_name_1755_ = _args[1];
lean_object* v_name_1756_ = _args[2];
lean_object* v_a_1757_ = _args[3];
lean_object* v_a_1758_ = _args[4];
lean_object* v_xs_1759_ = _args[5];
lean_object* v_x_1760_ = _args[6];
lean_object* v___y_1761_ = _args[7];
lean_object* v___y_1762_ = _args[8];
lean_object* v___y_1763_ = _args[9];
lean_object* v___y_1764_ = _args[10];
lean_object* v___y_1765_ = _args[11];
lean_object* v___y_1766_ = _args[12];
lean_object* v___y_1767_ = _args[13];
lean_object* v___y_1768_ = _args[14];
lean_object* v___y_1769_ = _args[15];
lean_object* v___y_1770_ = _args[16];
lean_object* v___y_1771_ = _args[17];
_start:
{
uint8_t v_a_92891__boxed_1772_; lean_object* v_res_1773_; 
v_a_92891__boxed_1772_ = lean_unbox(v_a_1757_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0(v_e_1754_, v_name_1755_, v_name_1756_, v_a_92891__boxed_1772_, v_a_1758_, v_xs_1759_, v_x_1760_, v___y_1761_, v___y_1762_, v___y_1763_, v___y_1764_, v___y_1765_, v___y_1766_, v___y_1767_, v___y_1768_, v___y_1769_, v___y_1770_);
v_res_1773_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1773_, 0, _res.v0);
}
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
lean_dec_ref(v_x_1760_);
lean_dec_ref(v_xs_1759_);
lean_dec(v_name_1756_);
lean_dec(v_name_1755_);
return v_res_1773_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__1(void){
_start:
{
lean_object* v___x_1775_; lean_object* v___x_1776_; 
v___x_1775_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__0));
v___x_1776_ = l_Lean_stringToMessageData(v___x_1775_);
return v___x_1776_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__3(void){
_start:
{
lean_object* v___x_1778_; lean_object* v___x_1779_; 
v___x_1778_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__2));
v___x_1779_ = l_Lean_stringToMessageData(v___x_1778_);
return v___x_1779_;
}
}
static lean_object* _init_l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__5(void){
_start:
{
lean_object* v___x_1781_; lean_object* v___x_1782_; 
v___x_1781_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__4));
v___x_1782_ = l_Lean_stringToMessageData(v___x_1781_);
return v___x_1782_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f(lean_object* v_e_1783_, lean_object* v_h_1784_, lean_object* v_a_1785_, lean_object* v_a_1786_, lean_object* v_a_1787_, lean_object* v_a_1788_, lean_object* v_a_1789_, lean_object* v_a_1790_, lean_object* v_a_1791_, lean_object* v_a_1792_, lean_object* v_a_1793_, lean_object* v_a_1794_){
_start:
{
uint8_t v___y_1800_; lean_object* v___y_1801_; lean_object* v___y_1802_; uint8_t v___y_1803_; uint8_t v___y_1804_; lean_object* v_h_1805_; lean_object* v___y_1806_; lean_object* v___y_1807_; lean_object* v___y_1808_; lean_object* v___y_1809_; lean_object* v___y_1810_; lean_object* v___y_1811_; lean_object* v___y_1812_; lean_object* v___y_1813_; lean_object* v___y_1814_; lean_object* v___y_1815_; lean_object* v___y_1897_; lean_object* v___y_1898_; lean_object* v___y_1899_; lean_object* v___y_1900_; lean_object* v___y_1901_; lean_object* v___y_1902_; lean_object* v___y_1903_; lean_object* v___y_1904_; lean_object* v___y_1905_; lean_object* v___y_1906_; lean_object* v___y_1907_; lean_object* v___y_1908_; lean_object* v___y_1909_; uint8_t v___y_1910_; lean_object* v___y_1941_; lean_object* v___y_1942_; lean_object* v___y_1943_; lean_object* v___y_1944_; lean_object* v___y_1945_; lean_object* v___y_1946_; lean_object* v___y_1947_; lean_object* v___y_1948_; lean_object* v___y_1949_; lean_object* v___y_1950_; lean_object* v_toCold_1999_; lean_object* v_options_2000_; uint8_t v_hasTrace_2001_; 
v_toCold_1999_ = lean_ctor_get(v_a_1793_, 0);
v_options_2000_ = lean_ctor_get(v_toCold_1999_, 2);
v_hasTrace_2001_ = lean_ctor_get_uint8(v_options_2000_, sizeof(void*)*1);
if (v_hasTrace_2001_ == 0)
{
v___y_1941_ = v_a_1785_;
v___y_1942_ = v_a_1786_;
v___y_1943_ = v_a_1787_;
v___y_1944_ = v_a_1788_;
v___y_1945_ = v_a_1789_;
v___y_1946_ = v_a_1790_;
v___y_1947_ = v_a_1791_;
v___y_1948_ = v_a_1792_;
v___y_1949_ = v_a_1793_;
v___y_1950_ = v_a_1794_;
goto v___jp_1940_;
}
else
{
lean_object* v_inheritedTraceOptions_2002_; lean_object* v_cls_2003_; lean_object* v___x_2004_; uint8_t v___x_2005_; 
v_inheritedTraceOptions_2002_ = lean_ctor_get(v_toCold_1999_, 11);
v_cls_2003_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3));
v___x_2004_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6);
v___x_2005_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2002_, v_options_2000_, v___x_2004_);
if (v___x_2005_ == 0)
{
v___y_1941_ = v_a_1785_;
v___y_1942_ = v_a_1786_;
v___y_1943_ = v_a_1787_;
v___y_1944_ = v_a_1788_;
v___y_1945_ = v_a_1789_;
v___y_1946_ = v_a_1790_;
v___y_1947_ = v_a_1791_;
v___y_1948_ = v_a_1792_;
v___y_1949_ = v_a_1793_;
v___y_1950_ = v_a_1794_;
goto v___jp_1940_;
}
else
{
lean_object* v___y_2006_; uint8_t v___y_2007_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_1785_, v_a_1786_, v_a_1787_, v_a_1788_, v_a_1789_, v_a_1790_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_);
v___y_2006_ = _res.v0;
v___y_2007_ = _res.v1;
}
if (v___y_2007_ == 0)
{
lean_object* v___x_2008_; 
lean_dec(v___y_2006_);
lean_inc_ref(v_h_1784_);
v___x_2008_ = lean_infer_type(v_h_1784_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_);
if (lean_ptr_tag(v___x_2008_) == 0)
{
lean_object* v_a_2009_; lean_object* v___x_2010_; lean_object* v___x_2011_; lean_object* v___x_2012_; lean_object* v___y_2013_; uint8_t v___y_2014_; 
v_a_2009_ = lean_ctor_get(v___x_2008_, 0);
lean_inc(v_a_2009_);
lean_dec_ref_known(v___x_2008_, 1);
v___x_2010_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__5, &l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__5_once, _init_l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__5);
v___x_2011_ = l_Lean_MessageData_ofExpr(v_a_2009_);
v___x_2012_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2012_, 0, v___x_2010_);
lean_ctor_set(v___x_2012_, 1, v___x_2011_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v_cls_2003_, v___x_2012_, v_a_1791_, v_a_1792_, v_a_1793_, v_a_1794_);
v___y_2013_ = _res.v0;
v___y_2014_ = _res.v1;
}
if (v___y_2014_ == 0)
{
lean_dec(v___y_2013_);
v___y_1941_ = v_a_1785_;
v___y_1942_ = v_a_1786_;
v___y_1943_ = v_a_1787_;
v___y_1944_ = v_a_1788_;
v___y_1945_ = v_a_1789_;
v___y_1946_ = v_a_1790_;
v___y_1947_ = v_a_1791_;
v___y_1948_ = v_a_1792_;
v___y_1949_ = v_a_1793_;
v___y_1950_ = v_a_1794_;
goto v___jp_1940_;
}
else
{
uint8_t v_tag_2015_; 
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_tag_2015_ = 1;
struct lean_results_1 _res = {v___y_2013_, v_tag_2015_};
return _res;
}
}
else
{
lean_object* v_a_2016_; uint8_t v_tag_2017_; 
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_a_2016_ = lean_ctor_get(v___x_2008_, 0);
lean_inc(v_a_2016_);
lean_dec_ref_known(v___x_2008_, 1);
v_tag_2017_ = 1;
struct lean_results_1 _res = {v_a_2016_, v_tag_2017_};
return _res;
}
}
else
{
uint8_t v_tag_2018_; 
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_tag_2018_ = 1;
struct lean_results_1 _res = {v___y_2006_, v_tag_2018_};
return _res;
}
}
}
v___jp_1796_:
{
lean_object* v___x_1797_; uint8_t v_tag_1798_; 
v___x_1797_ = lean_box(0);
v_tag_1798_ = 0;
struct lean_results_1 _res = {v___x_1797_, v_tag_1798_};
return _res;
}
v___jp_1799_:
{
if (v___y_1803_ == 0)
{
lean_dec_ref(v_e_1783_);
if (v___y_1804_ == 0)
{
lean_object* v___x_1816_; uint8_t v_tag_1817_; 
lean_dec_ref(v_h_1805_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v___y_1801_);
v___x_1816_ = lean_box(0);
v_tag_1817_ = 0;
struct lean_results_1 _res = {v___x_1816_, v_tag_1817_};
return _res;
}
else
{
lean_object* v___y_1818_; uint8_t v___y_1819_; 
lean_inc_ref(v___y_1802_);
{
struct lean_results_1 _res = l_Lean_Meta_isLitValue(v___y_1802_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1818_ = _res.v0;
v___y_1819_ = _res.v1;
}
if (v___y_1819_ == 0)
{
uint8_t v___x_1820_; 
v___x_1820_ = lean_unbox(v___y_1818_);
lean_dec(v___y_1818_);
if (v___x_1820_ == 0)
{
lean_object* v___x_1821_; uint8_t v_tag_1822_; 
lean_dec_ref(v_h_1805_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v___y_1801_);
v___x_1821_ = lean_box(0);
v_tag_1822_ = 0;
struct lean_results_1 _res = {v___x_1821_, v_tag_1822_};
return _res;
}
else
{
lean_object* v___y_1823_; uint8_t v___y_1824_; 
lean_inc_ref(v___y_1801_);
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v___y_1801_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1823_ = _res.v0;
v___y_1824_ = _res.v1;
}
if (v___y_1824_ == 0)
{
lean_object* v___y_1825_; uint8_t v___y_1826_; 
lean_inc_ref(v___y_1802_);
{
struct lean_results_1 _res = l_Lean_Meta_normLitValue(v___y_1802_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1825_ = _res.v0;
v___y_1826_ = _res.v1;
}
if (v___y_1826_ == 0)
{
uint8_t v___x_1827_; 
v___x_1827_ = lean_expr_eqv(v___y_1823_, v___y_1825_);
lean_dec(v___y_1825_);
lean_dec(v___y_1823_);
if (v___x_1827_ == 0)
{
lean_object* v___y_1828_; uint8_t v___y_1829_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEq(v___y_1801_, v___y_1802_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1828_ = _res.v0;
v___y_1829_ = _res.v1;
}
if (v___y_1829_ == 0)
{
lean_object* v___x_1830_; lean_object* v___y_1831_; uint8_t v___y_1832_; 
v___x_1830_ = l_Lean_mkNot(v___y_1828_);
{
struct lean_results_1 _res = l_Lean_Meta_mkDecideProof(v___x_1830_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1831_ = _res.v0;
v___y_1832_ = _res.v1;
}
if (v___y_1832_ == 0)
{
lean_object* v___x_1833_; lean_object* v___x_1834_; uint8_t v_tag_1835_; 
v___x_1833_ = l_Lean_Expr_app___override(v___y_1831_, v_h_1805_);
v___x_1834_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1834_, 0, v___x_1833_);
v_tag_1835_ = 0;
struct lean_results_1 _res = {v___x_1834_, v_tag_1835_};
return _res;
}
else
{
uint8_t v_tag_1836_; 
lean_dec_ref(v_h_1805_);
v_tag_1836_ = 1;
struct lean_results_1 _res = {v___y_1831_, v_tag_1836_};
return _res;
}
}
else
{
uint8_t v_tag_1837_; 
lean_dec_ref(v_h_1805_);
v_tag_1837_ = 1;
struct lean_results_1 _res = {v___y_1828_, v_tag_1837_};
return _res;
}
}
else
{
lean_object* v___x_1838_; uint8_t v_tag_1839_; 
lean_dec_ref(v_h_1805_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v___y_1801_);
v___x_1838_ = lean_box(0);
v_tag_1839_ = 0;
struct lean_results_1 _res = {v___x_1838_, v_tag_1839_};
return _res;
}
}
else
{
uint8_t v_tag_1840_; 
lean_dec(v___y_1823_);
lean_dec_ref(v_h_1805_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v___y_1801_);
v_tag_1840_ = 1;
struct lean_results_1 _res = {v___y_1825_, v_tag_1840_};
return _res;
}
}
else
{
uint8_t v_tag_1841_; 
lean_dec_ref(v_h_1805_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v___y_1801_);
v_tag_1841_ = 1;
struct lean_results_1 _res = {v___y_1823_, v_tag_1841_};
return _res;
}
}
}
else
{
uint8_t v_tag_1842_; 
lean_dec_ref(v_h_1805_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v___y_1801_);
v_tag_1842_ = 1;
struct lean_results_1 _res = {v___y_1818_, v_tag_1842_};
return _res;
}
}
}
else
{
lean_object* v___y_1843_; uint8_t v___y_1844_; 
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v___y_1801_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1843_ = _res.v0;
v___y_1844_ = _res.v1;
}
if (v___y_1844_ == 0)
{
if (lean_obj_tag(v___y_1843_) == 1)
{
lean_object* v_val_1845_; lean_object* v___y_1846_; uint8_t v___y_1847_; 
v_val_1845_ = lean_ctor_get(v___y_1843_, 0);
lean_inc(v_val_1845_);
lean_dec_ref_known(v___y_1843_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v___y_1802_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1846_ = _res.v0;
v___y_1847_ = _res.v1;
}
if (v___y_1847_ == 0)
{
if (lean_obj_tag(v___y_1846_) == 1)
{
lean_object* v_val_1848_; lean_object* v___x_1850_; uint8_t v_isShared_1851_; uint8_t v_isSharedCheck_1889_; 
v_val_1848_ = lean_ctor_get(v___y_1846_, 0);
v_isSharedCheck_1889_ = !lean_is_exclusive(v___y_1846_);
if (v_isSharedCheck_1889_ == 0)
{
v___x_1850_ = v___y_1846_;
v_isShared_1851_ = v_isSharedCheck_1889_;
goto v_resetjp_1849_;
}
else
{
lean_inc(v_val_1848_);
lean_dec(v___y_1846_);
v___x_1850_ = lean_box(0);
v_isShared_1851_ = v_isSharedCheck_1889_;
goto v_resetjp_1849_;
}
v_resetjp_1849_:
{
lean_object* v_toConstantVal_1852_; lean_object* v_induct_1853_; lean_object* v___y_1854_; uint8_t v___y_1855_; 
v_toConstantVal_1852_ = lean_ctor_get(v_val_1845_, 0);
lean_inc_ref(v_toConstantVal_1852_);
v_induct_1853_ = lean_ctor_get(v_val_1845_, 1);
lean_inc(v_induct_1853_);
lean_dec(v_val_1845_);
{
struct lean_results_1 _res = l_Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0(v_induct_1853_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1854_ = _res.v0;
v___y_1855_ = _res.v1;
}
if (v___y_1855_ == 0)
{
uint8_t v___x_1856_; 
v___x_1856_ = lean_unbox(v___y_1854_);
lean_dec(v___y_1854_);
if (v___x_1856_ == 0)
{
lean_object* v___x_1857_; uint8_t v_tag_1858_; 
lean_dec_ref(v_toConstantVal_1852_);
lean_del_object(v___x_1850_);
lean_dec(v_val_1848_);
lean_dec_ref(v_h_1805_);
lean_dec_ref(v_e_1783_);
v___x_1857_ = lean_box(0);
v_tag_1858_ = 0;
struct lean_results_1 _res = {v___x_1857_, v_tag_1858_};
return _res;
}
else
{
lean_object* v___y_1859_; uint8_t v___y_1860_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getFalseExpr___redArg(v___y_1810_);
v___y_1859_ = _res.v0;
v___y_1860_ = _res.v1;
}
if (v___y_1860_ == 0)
{
lean_object* v___y_1861_; uint8_t v___y_1862_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkNoConfusion(v___y_1859_, v_h_1805_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1861_ = _res.v0;
v___y_1862_ = _res.v1;
}
if (v___y_1862_ == 0)
{
lean_object* v_toConstantVal_1863_; lean_object* v_name_1864_; lean_object* v_name_1865_; uint8_t v___x_1866_; 
v_toConstantVal_1863_ = lean_ctor_get(v_val_1848_, 0);
lean_inc_ref(v_toConstantVal_1863_);
lean_dec(v_val_1848_);
v_name_1864_ = lean_ctor_get(v_toConstantVal_1852_, 0);
lean_inc(v_name_1864_);
lean_dec_ref(v_toConstantVal_1852_);
v_name_1865_ = lean_ctor_get(v_toConstantVal_1863_, 0);
lean_inc(v_name_1865_);
lean_dec_ref(v_toConstantVal_1863_);
v___x_1866_ = lean_name_eq(v_name_1864_, v_name_1865_);
if (v___x_1866_ == 0)
{
lean_object* v___x_1868_; 
lean_dec(v_name_1865_);
lean_dec(v_name_1864_);
lean_dec_ref(v_e_1783_);
if (v_isShared_1851_ == 0)
{
lean_ctor_set(v___x_1850_, 0, v___y_1861_);
v___x_1868_ = v___x_1850_;
goto v_reusejp_1867_;
}
else
{
lean_object* v_reuseFailAlloc_1870_; 
v_reuseFailAlloc_1870_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1870_, 0, v___y_1861_);
v___x_1868_ = v_reuseFailAlloc_1870_;
goto v_reusejp_1867_;
}
v_reusejp_1867_:
{
uint8_t v_tag_1869_; 
v_tag_1869_ = 0;
struct lean_results_1 _res = {v___x_1868_, v_tag_1869_};
return _res;
}
}
else
{
lean_object* v___x_1871_; lean_object* v___f_1872_; uint8_t v___x_1873_; lean_object* v___x_1874_; 
lean_del_object(v___x_1850_);
v___x_1871_ = lean_box(v___y_1800_);
lean_inc(v___y_1861_);
v___f_1872_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___boxed), 18, 5);
lean_closure_set(v___f_1872_, 0, v_e_1783_);
lean_closure_set(v___f_1872_, 1, v_name_1864_);
lean_closure_set(v___f_1872_, 2, v_name_1865_);
lean_closure_set(v___f_1872_, 3, v___x_1871_);
lean_closure_set(v___f_1872_, 4, v___y_1861_);
v___x_1873_ = 0;
v___x_1874_ = lean_infer_type(v___y_1861_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
if (lean_ptr_tag(v___x_1874_) == 0)
{
lean_object* v_a_1875_; lean_object* v___y_1876_; uint8_t v___y_1877_; 
v_a_1875_ = lean_ctor_get(v___x_1874_, 0);
lean_inc(v_a_1875_);
lean_dec_ref_known(v___x_1874_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_whnfD(v_a_1875_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
v___y_1876_ = _res.v0;
v___y_1877_ = _res.v1;
}
if (v___y_1877_ == 0)
{
if (lean_obj_tag(v___y_1876_) == 7)
{
lean_object* v_binderType_1878_; 
v_binderType_1878_ = lean_ctor_get(v___y_1876_, 1);
lean_inc_ref(v_binderType_1878_);
lean_dec_ref_known(v___y_1876_, 3);
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg(v_binderType_1878_, v___f_1872_, v___x_1873_, v___x_1873_, v___y_1806_, v___y_1807_, v___y_1808_, v___y_1809_, v___y_1810_, v___y_1811_, v___y_1812_, v___y_1813_, v___y_1814_, v___y_1815_);
}
else
{
lean_object* v___x_1881_; uint8_t v_tag_1882_; 
lean_dec(v___y_1876_);
lean_dec_ref(v___f_1872_);
v___x_1881_ = lean_box(0);
v_tag_1882_ = 0;
struct lean_results_1 _res = {v___x_1881_, v_tag_1882_};
return _res;
}
}
else
{
uint8_t v_tag_1883_; 
lean_dec_ref(v___f_1872_);
v_tag_1883_ = 1;
struct lean_results_1 _res = {v___y_1876_, v_tag_1883_};
return _res;
}
}
else
{
lean_object* v_a_1884_; uint8_t v_tag_1885_; 
lean_dec_ref(v___f_1872_);
v_a_1884_ = lean_ctor_get(v___x_1874_, 0);
lean_inc(v_a_1884_);
lean_dec_ref_known(v___x_1874_, 1);
v_tag_1885_ = 1;
struct lean_results_1 _res = {v_a_1884_, v_tag_1885_};
return _res;
}
}
}
else
{
uint8_t v_tag_1886_; 
lean_dec_ref(v_toConstantVal_1852_);
lean_del_object(v___x_1850_);
lean_dec(v_val_1848_);
lean_dec_ref(v_e_1783_);
v_tag_1886_ = 1;
struct lean_results_1 _res = {v___y_1861_, v_tag_1886_};
return _res;
}
}
else
{
uint8_t v_tag_1887_; 
lean_dec_ref(v_toConstantVal_1852_);
lean_del_object(v___x_1850_);
lean_dec(v_val_1848_);
lean_dec_ref(v_h_1805_);
lean_dec_ref(v_e_1783_);
v_tag_1887_ = 1;
struct lean_results_1 _res = {v___y_1859_, v_tag_1887_};
return _res;
}
}
}
else
{
uint8_t v_tag_1888_; 
lean_dec_ref(v_toConstantVal_1852_);
lean_del_object(v___x_1850_);
lean_dec(v_val_1848_);
lean_dec_ref(v_h_1805_);
lean_dec_ref(v_e_1783_);
v_tag_1888_ = 1;
struct lean_results_1 _res = {v___y_1854_, v_tag_1888_};
return _res;
}
}
}
else
{
lean_object* v___x_1890_; uint8_t v_tag_1891_; 
lean_dec(v___y_1846_);
lean_dec(v_val_1845_);
lean_dec_ref(v_h_1805_);
lean_dec_ref(v_e_1783_);
v___x_1890_ = lean_box(0);
v_tag_1891_ = 0;
struct lean_results_1 _res = {v___x_1890_, v_tag_1891_};
return _res;
}
}
else
{
uint8_t v_tag_1892_; 
lean_dec(v_val_1845_);
lean_dec_ref(v_h_1805_);
lean_dec_ref(v_e_1783_);
v_tag_1892_ = 1;
struct lean_results_1 _res = {v___y_1846_, v_tag_1892_};
return _res;
}
}
else
{
lean_object* v___x_1893_; uint8_t v_tag_1894_; 
lean_dec(v___y_1843_);
lean_dec_ref(v_h_1805_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v_e_1783_);
v___x_1893_ = lean_box(0);
v_tag_1894_ = 0;
struct lean_results_1 _res = {v___x_1893_, v_tag_1894_};
return _res;
}
}
else
{
uint8_t v_tag_1895_; 
lean_dec_ref(v_h_1805_);
lean_dec_ref(v___y_1802_);
lean_dec_ref(v_e_1783_);
v_tag_1895_ = 1;
struct lean_results_1 _res = {v___y_1843_, v_tag_1895_};
return _res;
}
}
}
v___jp_1896_:
{
lean_object* v_self_1911_; uint8_t v_interpreted_1912_; uint8_t v_ctor_1913_; lean_object* v___y_1914_; uint8_t v___y_1915_; 
v_self_1911_ = lean_ctor_get(v___y_1908_, 0);
lean_inc_ref_n(v_self_1911_, 2);
v_interpreted_1912_ = lean_ctor_get_uint8(v___y_1908_, sizeof(void*)*12 + 1);
v_ctor_1913_ = lean_ctor_get_uint8(v___y_1908_, sizeof(void*)*12 + 2);
lean_dec_ref(v___y_1908_);
lean_inc_ref(v___y_1903_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_hasSameType(v_self_1911_, v___y_1903_, v___y_1907_, v___y_1909_, v___y_1900_, v___y_1904_);
v___y_1914_ = _res.v0;
v___y_1915_ = _res.v1;
}
if (v___y_1915_ == 0)
{
uint8_t v___x_1916_; 
v___x_1916_ = lean_unbox(v___y_1914_);
if (v___x_1916_ == 0)
{
lean_object* v___x_1917_; uint8_t v_tag_1918_; 
lean_dec(v___y_1914_);
lean_dec_ref(v_self_1911_);
lean_dec_ref(v___y_1905_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v___x_1917_ = lean_box(0);
v_tag_1918_ = 0;
struct lean_results_1 _res = {v___x_1917_, v_tag_1918_};
return _res;
}
else
{
if (v___y_1910_ == 0)
{
lean_object* v___x_1919_; 
lean_inc_ref(v_self_1911_);
v___x_1919_ = lean_grind_mk_eq_proof(v_self_1911_, v___y_1905_, v___y_1902_, v___y_1898_, v___y_1899_, v___y_1906_, v___y_1901_, v___y_1897_, v___y_1907_, v___y_1909_, v___y_1900_, v___y_1904_);
if (lean_ptr_tag(v___x_1919_) == 0)
{
lean_object* v_a_1920_; lean_object* v___y_1921_; uint8_t v___y_1922_; 
v_a_1920_ = lean_ctor_get(v___x_1919_, 0);
lean_inc(v_a_1920_);
lean_dec_ref_known(v___x_1919_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkEqTrans(v_a_1920_, v_h_1784_, v___y_1907_, v___y_1909_, v___y_1900_, v___y_1904_);
v___y_1921_ = _res.v0;
v___y_1922_ = _res.v1;
}
if (v___y_1922_ == 0)
{
uint8_t v___x_1923_; 
v___x_1923_ = lean_unbox(v___y_1914_);
lean_dec(v___y_1914_);
v___y_1800_ = v___x_1923_;
v___y_1801_ = v_self_1911_;
v___y_1802_ = v___y_1903_;
v___y_1803_ = v_ctor_1913_;
v___y_1804_ = v_interpreted_1912_;
v_h_1805_ = v___y_1921_;
v___y_1806_ = v___y_1902_;
v___y_1807_ = v___y_1898_;
v___y_1808_ = v___y_1899_;
v___y_1809_ = v___y_1906_;
v___y_1810_ = v___y_1901_;
v___y_1811_ = v___y_1897_;
v___y_1812_ = v___y_1907_;
v___y_1813_ = v___y_1909_;
v___y_1814_ = v___y_1900_;
v___y_1815_ = v___y_1904_;
goto v___jp_1799_;
}
else
{
uint8_t v_tag_1924_; 
lean_dec(v___y_1914_);
lean_dec_ref(v_self_1911_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v_e_1783_);
v_tag_1924_ = 1;
struct lean_results_1 _res = {v___y_1921_, v_tag_1924_};
return _res;
}
}
else
{
lean_object* v_a_1925_; uint8_t v_tag_1926_; 
lean_dec(v___y_1914_);
lean_dec_ref(v_self_1911_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_a_1925_ = lean_ctor_get(v___x_1919_, 0);
lean_inc(v_a_1925_);
lean_dec_ref_known(v___x_1919_, 1);
v_tag_1926_ = 1;
struct lean_results_1 _res = {v_a_1925_, v_tag_1926_};
return _res;
}
}
else
{
lean_object* v___x_1927_; 
lean_inc_ref(v_self_1911_);
v___x_1927_ = lean_grind_mk_heq_proof(v_self_1911_, v___y_1905_, v___y_1902_, v___y_1898_, v___y_1899_, v___y_1906_, v___y_1901_, v___y_1897_, v___y_1907_, v___y_1909_, v___y_1900_, v___y_1904_);
if (lean_ptr_tag(v___x_1927_) == 0)
{
lean_object* v_a_1928_; lean_object* v___y_1929_; uint8_t v___y_1930_; 
v_a_1928_ = lean_ctor_get(v___x_1927_, 0);
lean_inc(v_a_1928_);
lean_dec_ref_known(v___x_1927_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_mkHEqTrans(v_a_1928_, v_h_1784_, v___y_1907_, v___y_1909_, v___y_1900_, v___y_1904_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
if (v___y_1930_ == 0)
{
uint8_t v___x_1931_; lean_object* v___y_1932_; uint8_t v___y_1933_; 
v___x_1931_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_mkEqOfHEq(v___y_1929_, v___x_1931_, v___y_1907_, v___y_1909_, v___y_1900_, v___y_1904_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
if (v___y_1933_ == 0)
{
uint8_t v___x_1934_; 
v___x_1934_ = lean_unbox(v___y_1914_);
lean_dec(v___y_1914_);
v___y_1800_ = v___x_1934_;
v___y_1801_ = v_self_1911_;
v___y_1802_ = v___y_1903_;
v___y_1803_ = v_ctor_1913_;
v___y_1804_ = v_interpreted_1912_;
v_h_1805_ = v___y_1932_;
v___y_1806_ = v___y_1902_;
v___y_1807_ = v___y_1898_;
v___y_1808_ = v___y_1899_;
v___y_1809_ = v___y_1906_;
v___y_1810_ = v___y_1901_;
v___y_1811_ = v___y_1897_;
v___y_1812_ = v___y_1907_;
v___y_1813_ = v___y_1909_;
v___y_1814_ = v___y_1900_;
v___y_1815_ = v___y_1904_;
goto v___jp_1799_;
}
else
{
uint8_t v_tag_1935_; 
lean_dec(v___y_1914_);
lean_dec_ref(v_self_1911_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v_e_1783_);
v_tag_1935_ = 1;
struct lean_results_1 _res = {v___y_1932_, v_tag_1935_};
return _res;
}
}
else
{
uint8_t v_tag_1936_; 
lean_dec(v___y_1914_);
lean_dec_ref(v_self_1911_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v_e_1783_);
v_tag_1936_ = 1;
struct lean_results_1 _res = {v___y_1929_, v_tag_1936_};
return _res;
}
}
else
{
lean_object* v_a_1937_; uint8_t v_tag_1938_; 
lean_dec(v___y_1914_);
lean_dec_ref(v_self_1911_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_a_1937_ = lean_ctor_get(v___x_1927_, 0);
lean_inc(v_a_1937_);
lean_dec_ref_known(v___x_1927_, 1);
v_tag_1938_ = 1;
struct lean_results_1 _res = {v_a_1937_, v_tag_1938_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_1939_; 
lean_dec_ref(v_self_1911_);
lean_dec_ref(v___y_1905_);
lean_dec_ref(v___y_1903_);
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_tag_1939_ = 1;
struct lean_results_1 _res = {v___y_1914_, v_tag_1939_};
return _res;
}
}
v___jp_1940_:
{
lean_object* v___x_1951_; 
lean_inc_ref(v_h_1784_);
v___x_1951_ = lean_infer_type(v_h_1784_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
if (lean_ptr_tag(v___x_1951_) == 0)
{
lean_object* v_a_1952_; lean_object* v___x_1953_; 
v_a_1952_ = lean_ctor_get(v___x_1951_, 0);
lean_inc(v_a_1952_);
lean_dec_ref_known(v___x_1951_, 1);
v___x_1953_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f(v_a_1952_);
lean_dec(v_a_1952_);
if (lean_obj_tag(v___x_1953_) == 1)
{
lean_object* v_val_1954_; lean_object* v_snd_1955_; lean_object* v_fst_1956_; lean_object* v___x_1958_; uint8_t v_isShared_1959_; uint8_t v_isSharedCheck_1994_; 
v_val_1954_ = lean_ctor_get(v___x_1953_, 0);
lean_inc(v_val_1954_);
lean_dec_ref_known(v___x_1953_, 1);
v_snd_1955_ = lean_ctor_get(v_val_1954_, 1);
v_fst_1956_ = lean_ctor_get(v_val_1954_, 0);
v_isSharedCheck_1994_ = !lean_is_exclusive(v_val_1954_);
if (v_isSharedCheck_1994_ == 0)
{
v___x_1958_ = v_val_1954_;
v_isShared_1959_ = v_isSharedCheck_1994_;
goto v_resetjp_1957_;
}
else
{
lean_inc(v_snd_1955_);
lean_inc(v_fst_1956_);
lean_dec(v_val_1954_);
v___x_1958_ = lean_box(0);
v_isShared_1959_ = v_isSharedCheck_1994_;
goto v_resetjp_1957_;
}
v_resetjp_1957_:
{
lean_object* v_fst_1960_; lean_object* v_snd_1961_; lean_object* v___x_1963_; uint8_t v_isShared_1964_; uint8_t v_isSharedCheck_1993_; 
v_fst_1960_ = lean_ctor_get(v_snd_1955_, 0);
v_snd_1961_ = lean_ctor_get(v_snd_1955_, 1);
v_isSharedCheck_1993_ = !lean_is_exclusive(v_snd_1955_);
if (v_isSharedCheck_1993_ == 0)
{
v___x_1963_ = v_snd_1955_;
v_isShared_1964_ = v_isSharedCheck_1993_;
goto v_resetjp_1962_;
}
else
{
lean_inc(v_snd_1961_);
lean_inc(v_fst_1960_);
lean_dec(v_snd_1955_);
v___x_1963_ = lean_box(0);
v_isShared_1964_ = v_isSharedCheck_1993_;
goto v_resetjp_1962_;
}
v_resetjp_1962_:
{
lean_object* v___y_1965_; uint8_t v___y_1966_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_shareCommon(v_fst_1960_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
v___y_1965_ = _res.v0;
v___y_1966_ = _res.v1;
}
if (v___y_1966_ == 0)
{
lean_object* v___y_1967_; uint8_t v___y_1968_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode_x3f___redArg(v___y_1965_, v___y_1941_);
v___y_1967_ = _res.v0;
v___y_1968_ = _res.v1;
}
if (v___y_1968_ == 0)
{
if (lean_obj_tag(v___y_1967_) == 1)
{
lean_del_object(v___x_1963_);
lean_del_object(v___x_1958_);
if (!lean_is_scalar(v_fst_1956_))
{
lean_object* v_val_1971_; uint8_t v___x_1972_; 
lean_dec_ref_known(v_fst_1956_, 1);
v_val_1971_ = lean_ctor_get(v___y_1967_, 0);
lean_inc(v_val_1971_);
lean_dec_ref_known(v___y_1967_, 1);
v___x_1972_ = 1;
v___y_1897_ = v___y_1946_;
v___y_1898_ = v___y_1942_;
v___y_1899_ = v___y_1943_;
v___y_1900_ = v___y_1949_;
v___y_1901_ = v___y_1945_;
v___y_1902_ = v___y_1941_;
v___y_1903_ = v_snd_1961_;
v___y_1904_ = v___y_1950_;
v___y_1905_ = v___y_1965_;
v___y_1906_ = v___y_1944_;
v___y_1907_ = v___y_1947_;
v___y_1908_ = v_val_1971_;
v___y_1909_ = v___y_1948_;
v___y_1910_ = v___x_1972_;
goto v___jp_1896_;
}
else
{
lean_object* v_val_1969_; uint8_t v___x_1970_; 
v_val_1969_ = lean_ctor_get(v___y_1967_, 0);
lean_inc(v_val_1969_);
lean_dec_ref_known(v___y_1967_, 1);
v___x_1970_ = 0;
v___y_1897_ = v___y_1946_;
v___y_1898_ = v___y_1942_;
v___y_1899_ = v___y_1943_;
v___y_1900_ = v___y_1949_;
v___y_1901_ = v___y_1945_;
v___y_1902_ = v___y_1941_;
v___y_1903_ = v_snd_1961_;
v___y_1904_ = v___y_1950_;
v___y_1905_ = v___y_1965_;
v___y_1906_ = v___y_1944_;
v___y_1907_ = v___y_1947_;
v___y_1908_ = v_val_1969_;
v___y_1909_ = v___y_1948_;
v___y_1910_ = v___x_1970_;
goto v___jp_1896_;
}
}
else
{
lean_object* v___x_1973_; lean_object* v___x_1974_; lean_object* v___x_1976_; 
lean_dec(v___y_1967_);
lean_dec(v_snd_1961_);
lean_dec(v_fst_1956_);
lean_dec_ref(v_h_1784_);
v___x_1973_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__1, &l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__1_once, _init_l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__1);
v___x_1974_ = l_Lean_indentExpr(v___y_1965_);
if (v_isShared_1964_ == 0)
{
lean_ctor_set_tag(v___x_1963_, 8);
lean_ctor_set(v___x_1963_, 1, v___x_1974_);
lean_ctor_set(v___x_1963_, 0, v___x_1973_);
v___x_1976_ = v___x_1963_;
goto v_reusejp_1975_;
}
else
{
lean_object* v_reuseFailAlloc_1990_; 
v_reuseFailAlloc_1990_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1990_, 0, v___x_1973_);
lean_ctor_set(v_reuseFailAlloc_1990_, 1, v___x_1974_);
v___x_1976_ = v_reuseFailAlloc_1990_;
goto v_reusejp_1975_;
}
v_reusejp_1975_:
{
lean_object* v___x_1977_; lean_object* v___x_1979_; 
v___x_1977_ = lean_obj_once(&l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__3, &l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__3_once, _init_l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___closed__3);
if (v_isShared_1959_ == 0)
{
lean_ctor_set_tag(v___x_1958_, 8);
lean_ctor_set(v___x_1958_, 1, v___x_1977_);
lean_ctor_set(v___x_1958_, 0, v___x_1976_);
v___x_1979_ = v___x_1958_;
goto v_reusejp_1978_;
}
else
{
lean_object* v_reuseFailAlloc_1989_; 
v_reuseFailAlloc_1989_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1989_, 0, v___x_1976_);
lean_ctor_set(v_reuseFailAlloc_1989_, 1, v___x_1977_);
v___x_1979_ = v_reuseFailAlloc_1989_;
goto v_reusejp_1978_;
}
v_reusejp_1978_:
{
lean_object* v___x_1980_; lean_object* v___x_1981_; lean_object* v___y_1982_; uint8_t v___y_1983_; 
v___x_1980_ = l_Lean_indentExpr(v_e_1783_);
v___x_1981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1981_, 0, v___x_1979_);
lean_ctor_set(v___x_1981_, 1, v___x_1980_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_1945_);
v___y_1982_ = _res.v0;
v___y_1983_ = _res.v1;
}
if (v___y_1983_ == 0)
{
uint8_t v_verbose_1984_; 
v_verbose_1984_ = lean_ctor_get_uint8(v___y_1982_, 0);
lean_dec(v___y_1982_);
if (v_verbose_1984_ == 0)
{
lean_dec_ref_known(v___x_1981_, 2);
goto v___jp_1796_;
}
else
{
lean_object* v___y_1985_; uint8_t v___y_1986_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_1981_, v___y_1945_, v___y_1946_, v___y_1947_, v___y_1948_, v___y_1949_, v___y_1950_);
v___y_1985_ = _res.v0;
v___y_1986_ = _res.v1;
}
if (v___y_1986_ == 0)
{
lean_dec(v___y_1985_);
goto v___jp_1796_;
}
else
{
uint8_t v_tag_1987_; 
v_tag_1987_ = 1;
struct lean_results_1 _res = {v___y_1985_, v_tag_1987_};
return _res;
}
}
}
else
{
uint8_t v_tag_1988_; 
lean_dec_ref_known(v___x_1981_, 2);
v_tag_1988_ = 1;
struct lean_results_1 _res = {v___y_1982_, v_tag_1988_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1991_; 
lean_dec(v___y_1965_);
lean_del_object(v___x_1963_);
lean_dec(v_snd_1961_);
lean_del_object(v___x_1958_);
lean_dec(v_fst_1956_);
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_tag_1991_ = 1;
struct lean_results_1 _res = {v___y_1967_, v_tag_1991_};
return _res;
}
}
else
{
uint8_t v_tag_1992_; 
lean_del_object(v___x_1963_);
lean_dec(v_snd_1961_);
lean_del_object(v___x_1958_);
lean_dec(v_fst_1956_);
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_tag_1992_ = 1;
struct lean_results_1 _res = {v___y_1965_, v_tag_1992_};
return _res;
}
}
}
}
else
{
lean_object* v___x_1995_; uint8_t v_tag_1996_; 
lean_dec(v___x_1953_);
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v___x_1995_ = lean_box(0);
v_tag_1996_ = 0;
struct lean_results_1 _res = {v___x_1995_, v_tag_1996_};
return _res;
}
}
else
{
lean_object* v_a_1997_; uint8_t v_tag_1998_; 
lean_dec_ref(v_h_1784_);
lean_dec_ref(v_e_1783_);
v_a_1997_ = lean_ctor_get(v___x_1951_, 0);
lean_inc(v_a_1997_);
lean_dec_ref_known(v___x_1951_, 1);
v_tag_1998_ = 1;
struct lean_results_1 _res = {v_a_1997_, v_tag_1998_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__1(lean_object* v_e_2019_, lean_object* v_xs_2020_, lean_object* v___x_2021_, lean_object* v___x_2022_, uint8_t v_a_2023_, lean_object* v_a_2024_, lean_object* v_as_2025_, size_t v_sz_2026_, size_t v_i_2027_, lean_object* v_b_2028_, lean_object* v___y_2029_, lean_object* v___y_2030_, lean_object* v___y_2031_, lean_object* v___y_2032_, lean_object* v___y_2033_, lean_object* v___y_2034_, lean_object* v___y_2035_, lean_object* v___y_2036_, lean_object* v___y_2037_, lean_object* v___y_2038_){
_start:
{
uint8_t v___y_2041_; uint8_t v___x_2070_; 
v___x_2070_ = lean_name_eq(v___x_2021_, v___x_2022_);
if (v___x_2070_ == 0)
{
uint8_t v___x_2071_; 
v___x_2071_ = 1;
v___y_2041_ = v___x_2071_;
goto v___jp_2040_;
}
else
{
uint8_t v___x_2072_; 
v___x_2072_ = 0;
v___y_2041_ = v___x_2072_;
goto v___jp_2040_;
}
v___jp_2040_:
{
uint8_t v___x_2042_; 
v___x_2042_ = lean_usize_dec_lt(v_i_2027_, v_sz_2026_);
if (v___x_2042_ == 0)
{
uint8_t v_tag_2043_; 
lean_dec_ref(v_a_2024_);
lean_dec_ref(v_e_2019_);
v_tag_2043_ = 0;
struct lean_results_1 _res = {v_b_2028_, v_tag_2043_};
return _res;
}
else
{
lean_object* v___x_2044_; lean_object* v___x_2045_; lean_object* v_a_2046_; lean_object* v___y_2047_; uint8_t v___y_2048_; 
lean_dec_ref(v_b_2028_);
v___x_2044_ = lean_box(0);
v___x_2045_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___closed__0));
v_a_2046_ = lean_array_uget_borrowed(v_as_2025_, v_i_2027_);
lean_inc(v_a_2046_);
lean_inc_ref(v_e_2019_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f(v_e_2019_, v_a_2046_, v___y_2029_, v___y_2030_, v___y_2031_, v___y_2032_, v___y_2033_, v___y_2034_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_);
v___y_2047_ = _res.v0;
v___y_2048_ = _res.v1;
}
if (v___y_2048_ == 0)
{
if (lean_obj_tag(v___y_2047_) == 1)
{
lean_object* v_val_2049_; lean_object* v___x_2051_; uint8_t v_isShared_2052_; uint8_t v_isSharedCheck_2064_; 
lean_dec_ref(v_e_2019_);
v_val_2049_ = lean_ctor_get(v___y_2047_, 0);
v_isSharedCheck_2064_ = !lean_is_exclusive(v___y_2047_);
if (v_isSharedCheck_2064_ == 0)
{
v___x_2051_ = v___y_2047_;
v_isShared_2052_ = v_isSharedCheck_2064_;
goto v_resetjp_2050_;
}
else
{
lean_inc(v_val_2049_);
lean_dec(v___y_2047_);
v___x_2051_ = lean_box(0);
v_isShared_2052_ = v_isSharedCheck_2064_;
goto v_resetjp_2050_;
}
v_resetjp_2050_:
{
uint8_t v___x_2053_; lean_object* v___y_2054_; uint8_t v___y_2055_; 
v___x_2053_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2020_, v_val_2049_, v___y_2041_, v_a_2023_, v___y_2041_, v_a_2023_, v___x_2053_, v___y_2035_, v___y_2036_, v___y_2037_, v___y_2038_);
v___y_2054_ = _res.v0;
v___y_2055_ = _res.v1;
}
if (v___y_2055_ == 0)
{
lean_object* v___x_2056_; lean_object* v___x_2058_; 
v___x_2056_ = l_Lean_Expr_app___override(v_a_2024_, v___y_2054_);
if (v_isShared_2052_ == 0)
{
lean_ctor_set(v___x_2051_, 0, v___x_2056_);
v___x_2058_ = v___x_2051_;
goto v_reusejp_2057_;
}
else
{
lean_object* v_reuseFailAlloc_2062_; 
v_reuseFailAlloc_2062_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2062_, 0, v___x_2056_);
v___x_2058_ = v_reuseFailAlloc_2062_;
goto v_reusejp_2057_;
}
v_reusejp_2057_:
{
lean_object* v___x_2059_; lean_object* v___x_2060_; uint8_t v_tag_2061_; 
v___x_2059_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2059_, 0, v___x_2058_);
v___x_2060_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2060_, 0, v___x_2059_);
lean_ctor_set(v___x_2060_, 1, v___x_2044_);
v_tag_2061_ = 0;
struct lean_results_1 _res = {v___x_2060_, v_tag_2061_};
return _res;
}
}
else
{
uint8_t v_tag_2063_; 
lean_del_object(v___x_2051_);
lean_dec_ref(v_a_2024_);
v_tag_2063_ = 1;
struct lean_results_1 _res = {v___y_2054_, v_tag_2063_};
return _res;
}
}
}
else
{
size_t v___x_2065_; size_t v___x_2066_; 
lean_dec(v___y_2047_);
v___x_2065_ = ((size_t)1ULL);
v___x_2066_ = lean_usize_add(v_i_2027_, v___x_2065_);
v_i_2027_ = v___x_2066_;
v_b_2028_ = v___x_2045_;
goto _start;
}
}
else
{
uint8_t v_tag_2069_; 
lean_dec_ref(v_a_2024_);
lean_dec_ref(v_e_2019_);
v_tag_2069_ = 1;
struct lean_results_1 _res = {v___y_2047_, v_tag_2069_};
return _res;
}
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0(lean_object* v_e_2073_, lean_object* v_name_2074_, lean_object* v_name_2075_, uint8_t v_a_2076_, lean_object* v_a_2077_, lean_object* v_xs_2078_, lean_object* v_x_2079_, lean_object* v___y_2080_, lean_object* v___y_2081_, lean_object* v___y_2082_, lean_object* v___y_2083_, lean_object* v___y_2084_, lean_object* v___y_2085_, lean_object* v___y_2086_, lean_object* v___y_2087_, lean_object* v___y_2088_, lean_object* v___y_2089_){
_start:
{
lean_object* v___x_2091_; lean_object* v___x_2092_; size_t v_sz_2093_; size_t v___x_2094_; lean_object* v___y_2095_; uint8_t v___y_2096_; 
v___x_2091_ = lean_box(0);
v___x_2092_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___closed__0));
v_sz_2093_ = lean_array_size(v_xs_2078_);
v___x_2094_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__1(v_e_2073_, v_xs_2078_, v_name_2074_, v_name_2075_, v_a_2076_, v_a_2077_, v_xs_2078_, v_sz_2093_, v___x_2094_, v___x_2092_, v___y_2080_, v___y_2081_, v___y_2082_, v___y_2083_, v___y_2084_, v___y_2085_, v___y_2086_, v___y_2087_, v___y_2088_, v___y_2089_);
v___y_2095_ = _res.v0;
v___y_2096_ = _res.v1;
}
if (v___y_2096_ == 0)
{
lean_object* v_fst_2097_; 
v_fst_2097_ = lean_ctor_get(v___y_2095_, 0);
lean_inc(v_fst_2097_);
lean_dec(v___y_2095_);
if (!lean_is_scalar(v_fst_2097_))
{
lean_object* v_val_2099_; uint8_t v_tag_2100_; 
v_val_2099_ = lean_ctor_get(v_fst_2097_, 0);
lean_inc(v_val_2099_);
lean_dec_ref_known(v_fst_2097_, 1);
v_tag_2100_ = 0;
struct lean_results_1 _res = {v_val_2099_, v_tag_2100_};
return _res;
}
else
{
uint8_t v_tag_2098_; 
v_tag_2098_ = 0;
struct lean_results_1 _res = {v___x_2091_, v_tag_2098_};
return _res;
}
}
else
{
uint8_t v_tag_2101_; 
v_tag_2101_ = 1;
struct lean_results_1 _res = {v___y_2095_, v_tag_2101_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__1___boxed(lean_object** _args){
lean_object* v_e_2102_ = _args[0];
lean_object* v_xs_2103_ = _args[1];
lean_object* v___x_2104_ = _args[2];
lean_object* v___x_2105_ = _args[3];
lean_object* v_a_2106_ = _args[4];
lean_object* v_a_2107_ = _args[5];
lean_object* v_as_2108_ = _args[6];
lean_object* v_sz_2109_ = _args[7];
lean_object* v_i_2110_ = _args[8];
lean_object* v_b_2111_ = _args[9];
lean_object* v___y_2112_ = _args[10];
lean_object* v___y_2113_ = _args[11];
lean_object* v___y_2114_ = _args[12];
lean_object* v___y_2115_ = _args[13];
lean_object* v___y_2116_ = _args[14];
lean_object* v___y_2117_ = _args[15];
lean_object* v___y_2118_ = _args[16];
lean_object* v___y_2119_ = _args[17];
lean_object* v___y_2120_ = _args[18];
lean_object* v___y_2121_ = _args[19];
lean_object* v___y_2122_ = _args[20];
_start:
{
uint8_t v_a_92916__boxed_2123_; size_t v_sz_boxed_2124_; size_t v_i_boxed_2125_; lean_object* v_res_2126_; 
v_a_92916__boxed_2123_ = lean_unbox(v_a_2106_);
v_sz_boxed_2124_ = lean_unbox_usize(v_sz_2109_);
lean_dec(v_sz_2109_);
v_i_boxed_2125_ = lean_unbox_usize(v_i_2110_);
lean_dec(v_i_2110_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__1(v_e_2102_, v_xs_2103_, v___x_2104_, v___x_2105_, v_a_92916__boxed_2123_, v_a_2107_, v_as_2108_, v_sz_boxed_2124_, v_i_boxed_2125_, v_b_2111_, v___y_2112_, v___y_2113_, v___y_2114_, v___y_2115_, v___y_2116_, v___y_2117_, v___y_2118_, v___y_2119_, v___y_2120_, v___y_2121_);
v_res_2126_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2126_, 0, _res.v0);
}
lean_dec(v___y_2121_);
lean_dec_ref(v___y_2120_);
lean_dec(v___y_2119_);
lean_dec_ref(v___y_2118_);
lean_dec(v___y_2117_);
lean_dec_ref(v___y_2116_);
lean_dec(v___y_2115_);
lean_dec_ref(v___y_2114_);
lean_dec(v___y_2113_);
lean_dec(v___y_2112_);
lean_dec_ref(v_as_2108_);
lean_dec(v___x_2105_);
lean_dec(v___x_2104_);
lean_dec_ref(v_xs_2103_);
return v_res_2126_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___boxed(lean_object* v_e_2127_, lean_object* v_h_2128_, lean_object* v_a_2129_, lean_object* v_a_2130_, lean_object* v_a_2131_, lean_object* v_a_2132_, lean_object* v_a_2133_, lean_object* v_a_2134_, lean_object* v_a_2135_, lean_object* v_a_2136_, lean_object* v_a_2137_, lean_object* v_a_2138_, lean_object* v_a_2139_){
_start:
{
lean_object* v_res_2140_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f(v_e_2127_, v_h_2128_, v_a_2129_, v_a_2130_, v_a_2131_, v_a_2132_, v_a_2133_, v_a_2134_, v_a_2135_, v_a_2136_, v_a_2137_, v_a_2138_);
v_res_2140_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2140_, 0, _res.v0);
}
lean_dec(v_a_2138_);
lean_dec_ref(v_a_2137_);
lean_dec(v_a_2136_);
lean_dec_ref(v_a_2135_);
lean_dec(v_a_2134_);
lean_dec_ref(v_a_2133_);
lean_dec(v_a_2132_);
lean_dec_ref(v_a_2131_);
lean_dec(v_a_2130_);
lean_dec(v_a_2129_);
return v_res_2140_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2(lean_object* v_00_u03b1_2141_, lean_object* v_constName_2142_, lean_object* v___y_2143_, lean_object* v___y_2144_, lean_object* v___y_2145_, lean_object* v___y_2146_, lean_object* v___y_2147_, lean_object* v___y_2148_, lean_object* v___y_2149_, lean_object* v___y_2150_, lean_object* v___y_2151_, lean_object* v___y_2152_){
_start:
{
return l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___redArg(v_constName_2142_, v___y_2143_, v___y_2144_, v___y_2145_, v___y_2146_, v___y_2147_, v___y_2148_, v___y_2149_, v___y_2150_, v___y_2151_, v___y_2152_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2___boxed(lean_object* v_00_u03b1_2156_, lean_object* v_constName_2157_, lean_object* v___y_2158_, lean_object* v___y_2159_, lean_object* v___y_2160_, lean_object* v___y_2161_, lean_object* v___y_2162_, lean_object* v___y_2163_, lean_object* v___y_2164_, lean_object* v___y_2165_, lean_object* v___y_2166_, lean_object* v___y_2167_, lean_object* v___y_2168_){
_start:
{
lean_object* v_res_2169_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2(v_00_u03b1_2156_, v_constName_2157_, v___y_2158_, v___y_2159_, v___y_2160_, v___y_2161_, v___y_2162_, v___y_2163_, v___y_2164_, v___y_2165_, v___y_2166_, v___y_2167_);
v_res_2169_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2169_, 0, _res.v0);
}
lean_dec(v___y_2167_);
lean_dec_ref(v___y_2166_);
lean_dec(v___y_2165_);
lean_dec_ref(v___y_2164_);
lean_dec(v___y_2163_);
lean_dec_ref(v___y_2162_);
lean_dec(v___y_2161_);
lean_dec_ref(v___y_2160_);
lean_dec(v___y_2159_);
lean_dec(v___y_2158_);
return v_res_2169_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4(lean_object* v_00_u03b1_2170_, lean_object* v_ref_2171_, lean_object* v_constName_2172_, lean_object* v___y_2173_, lean_object* v___y_2174_, lean_object* v___y_2175_, lean_object* v___y_2176_, lean_object* v___y_2177_, lean_object* v___y_2178_, lean_object* v___y_2179_, lean_object* v___y_2180_, lean_object* v___y_2181_, lean_object* v___y_2182_){
_start:
{
return l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___redArg(v_ref_2171_, v_constName_2172_, v___y_2173_, v___y_2174_, v___y_2175_, v___y_2176_, v___y_2177_, v___y_2178_, v___y_2179_, v___y_2180_, v___y_2181_, v___y_2182_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_00_u03b1_2186_, lean_object* v_ref_2187_, lean_object* v_constName_2188_, lean_object* v___y_2189_, lean_object* v___y_2190_, lean_object* v___y_2191_, lean_object* v___y_2192_, lean_object* v___y_2193_, lean_object* v___y_2194_, lean_object* v___y_2195_, lean_object* v___y_2196_, lean_object* v___y_2197_, lean_object* v___y_2198_, lean_object* v___y_2199_){
_start:
{
lean_object* v_res_2200_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4(v_00_u03b1_2186_, v_ref_2187_, v_constName_2188_, v___y_2189_, v___y_2190_, v___y_2191_, v___y_2192_, v___y_2193_, v___y_2194_, v___y_2195_, v___y_2196_, v___y_2197_, v___y_2198_);
v_res_2200_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2200_, 0, _res.v0);
}
lean_dec(v___y_2198_);
lean_dec_ref(v___y_2197_);
lean_dec(v___y_2196_);
lean_dec_ref(v___y_2195_);
lean_dec(v___y_2194_);
lean_dec_ref(v___y_2193_);
lean_dec(v___y_2192_);
lean_dec_ref(v___y_2191_);
lean_dec(v___y_2190_);
lean_dec(v___y_2189_);
lean_dec(v_ref_2187_);
return v_res_2200_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5(lean_object* v_00_u03b1_2201_, lean_object* v_ref_2202_, lean_object* v_msg_2203_, lean_object* v_declHint_2204_, lean_object* v___y_2205_, lean_object* v___y_2206_, lean_object* v___y_2207_, lean_object* v___y_2208_, lean_object* v___y_2209_, lean_object* v___y_2210_, lean_object* v___y_2211_, lean_object* v___y_2212_, lean_object* v___y_2213_, lean_object* v___y_2214_){
_start:
{
return l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___redArg(v_ref_2202_, v_msg_2203_, v_declHint_2204_, v___y_2205_, v___y_2206_, v___y_2207_, v___y_2208_, v___y_2209_, v___y_2210_, v___y_2211_, v___y_2212_, v___y_2213_, v___y_2214_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5___boxed(lean_object* v_00_u03b1_2218_, lean_object* v_ref_2219_, lean_object* v_msg_2220_, lean_object* v_declHint_2221_, lean_object* v___y_2222_, lean_object* v___y_2223_, lean_object* v___y_2224_, lean_object* v___y_2225_, lean_object* v___y_2226_, lean_object* v___y_2227_, lean_object* v___y_2228_, lean_object* v___y_2229_, lean_object* v___y_2230_, lean_object* v___y_2231_, lean_object* v___y_2232_){
_start:
{
lean_object* v_res_2233_; 
{
struct lean_results_1 _res = l_Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5(v_00_u03b1_2218_, v_ref_2219_, v_msg_2220_, v_declHint_2221_, v___y_2222_, v___y_2223_, v___y_2224_, v___y_2225_, v___y_2226_, v___y_2227_, v___y_2228_, v___y_2229_, v___y_2230_, v___y_2231_);
v_res_2233_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2233_, 0, _res.v0);
}
lean_dec(v___y_2231_);
lean_dec_ref(v___y_2230_);
lean_dec(v___y_2229_);
lean_dec_ref(v___y_2228_);
lean_dec(v___y_2227_);
lean_dec_ref(v___y_2226_);
lean_dec(v___y_2225_);
lean_dec_ref(v___y_2224_);
lean_dec(v___y_2223_);
lean_dec(v___y_2222_);
lean_dec(v_ref_2219_);
return v_res_2233_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7(lean_object* v_msg_2234_, lean_object* v_declHint_2235_, lean_object* v___y_2236_, lean_object* v___y_2237_, lean_object* v___y_2238_, lean_object* v___y_2239_, lean_object* v___y_2240_, lean_object* v___y_2241_, lean_object* v___y_2242_, lean_object* v___y_2243_, lean_object* v___y_2244_, lean_object* v___y_2245_){
_start:
{
return l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___redArg(v_msg_2234_, v_declHint_2235_, v___y_2245_);
}
}
LEAN_EXPORT lean_object* l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7___boxed(lean_object* v_msg_2249_, lean_object* v_declHint_2250_, lean_object* v___y_2251_, lean_object* v___y_2252_, lean_object* v___y_2253_, lean_object* v___y_2254_, lean_object* v___y_2255_, lean_object* v___y_2256_, lean_object* v___y_2257_, lean_object* v___y_2258_, lean_object* v___y_2259_, lean_object* v___y_2260_, lean_object* v___y_2261_){
_start:
{
lean_object* v_res_2262_; 
{
struct lean_results_1 _res = l_Lean_mkUnknownIdentifierMessageCore___at___00Lean_mkUnknownIdentifierMessage___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__6_spec__7(v_msg_2249_, v_declHint_2250_, v___y_2251_, v___y_2252_, v___y_2253_, v___y_2254_, v___y_2255_, v___y_2256_, v___y_2257_, v___y_2258_, v___y_2259_, v___y_2260_);
v_res_2262_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2262_, 0, _res.v0);
}
lean_dec(v___y_2260_);
lean_dec_ref(v___y_2259_);
lean_dec(v___y_2258_);
lean_dec_ref(v___y_2257_);
lean_dec(v___y_2256_);
lean_dec_ref(v___y_2255_);
lean_dec(v___y_2254_);
lean_dec_ref(v___y_2253_);
lean_dec(v___y_2252_);
lean_dec(v___y_2251_);
return v_res_2262_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7(lean_object* v_00_u03b1_2263_, lean_object* v_ref_2264_, lean_object* v_msg_2265_, lean_object* v___y_2266_, lean_object* v___y_2267_, lean_object* v___y_2268_, lean_object* v___y_2269_, lean_object* v___y_2270_, lean_object* v___y_2271_, lean_object* v___y_2272_, lean_object* v___y_2273_, lean_object* v___y_2274_, lean_object* v___y_2275_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___redArg(v_ref_2264_, v_msg_2265_, v___y_2266_, v___y_2267_, v___y_2268_, v___y_2269_, v___y_2270_, v___y_2271_, v___y_2272_, v___y_2273_, v___y_2274_, v___y_2275_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7___boxed(lean_object* v_00_u03b1_2279_, lean_object* v_ref_2280_, lean_object* v_msg_2281_, lean_object* v___y_2282_, lean_object* v___y_2283_, lean_object* v___y_2284_, lean_object* v___y_2285_, lean_object* v___y_2286_, lean_object* v___y_2287_, lean_object* v___y_2288_, lean_object* v___y_2289_, lean_object* v___y_2290_, lean_object* v___y_2291_, lean_object* v___y_2292_){
_start:
{
lean_object* v_res_2293_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7(v_00_u03b1_2279_, v_ref_2280_, v_msg_2281_, v___y_2282_, v___y_2283_, v___y_2284_, v___y_2285_, v___y_2286_, v___y_2287_, v___y_2288_, v___y_2289_, v___y_2290_, v___y_2291_);
v_res_2293_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2293_, 0, _res.v0);
}
lean_dec(v___y_2291_);
lean_dec_ref(v___y_2290_);
lean_dec(v___y_2289_);
lean_dec_ref(v___y_2288_);
lean_dec(v___y_2287_);
lean_dec_ref(v___y_2286_);
lean_dec(v___y_2285_);
lean_dec_ref(v___y_2284_);
lean_dec(v___y_2283_);
lean_dec(v___y_2282_);
lean_dec(v_ref_2280_);
return v_res_2293_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9(lean_object* v_00_u03b1_2294_, lean_object* v_msg_2295_, lean_object* v___y_2296_, lean_object* v___y_2297_, lean_object* v___y_2298_, lean_object* v___y_2299_, lean_object* v___y_2300_, lean_object* v___y_2301_, lean_object* v___y_2302_, lean_object* v___y_2303_, lean_object* v___y_2304_, lean_object* v___y_2305_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___redArg(v_msg_2295_, v___y_2302_, v___y_2303_, v___y_2304_, v___y_2305_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9___boxed(lean_object* v_00_u03b1_2309_, lean_object* v_msg_2310_, lean_object* v___y_2311_, lean_object* v___y_2312_, lean_object* v___y_2313_, lean_object* v___y_2314_, lean_object* v___y_2315_, lean_object* v___y_2316_, lean_object* v___y_2317_, lean_object* v___y_2318_, lean_object* v___y_2319_, lean_object* v___y_2320_, lean_object* v___y_2321_){
_start:
{
lean_object* v_res_2322_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_throwUnknownIdentifierAt___at___00Lean_throwUnknownConstantAt___at___00Lean_throwUnknownConstant___at___00Lean_getConstInfo___at___00Lean_isLargeEliminating___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__0_spec__0_spec__2_spec__4_spec__5_spec__7_spec__9(v_00_u03b1_2309_, v_msg_2310_, v___y_2311_, v___y_2312_, v___y_2313_, v___y_2314_, v___y_2315_, v___y_2316_, v___y_2317_, v___y_2318_, v___y_2319_, v___y_2320_);
v_res_2322_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2322_, 0, _res.v0);
}
lean_dec(v___y_2320_);
lean_dec_ref(v___y_2319_);
lean_dec(v___y_2318_);
lean_dec_ref(v___y_2317_);
lean_dec(v___y_2316_);
lean_dec_ref(v___y_2315_);
lean_dec(v___y_2314_);
lean_dec_ref(v___y_2313_);
lean_dec(v___y_2312_);
lean_dec(v___y_2311_);
return v_res_2322_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__1(void){
_start:
{
lean_object* v___x_2324_; lean_object* v___x_2325_; 
v___x_2324_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__0));
v___x_2325_ = l_Lean_stringToMessageData(v___x_2324_);
return v___x_2325_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0(lean_object* v_e_2326_, lean_object* v_xs_2327_, uint8_t v___x_2328_, lean_object* v_as_2329_, size_t v_sz_2330_, size_t v_i_2331_, lean_object* v_b_2332_, lean_object* v___y_2333_, lean_object* v___y_2334_, lean_object* v___y_2335_, lean_object* v___y_2336_, lean_object* v___y_2337_, lean_object* v___y_2338_, lean_object* v___y_2339_, lean_object* v___y_2340_, lean_object* v___y_2341_, lean_object* v___y_2342_){
_start:
{
lean_object* v_a_2345_; uint8_t v___x_2350_; 
v___x_2350_ = lean_usize_dec_lt(v_i_2331_, v_sz_2330_);
if (v___x_2350_ == 0)
{
uint8_t v_tag_2351_; 
lean_dec_ref(v_e_2326_);
v_tag_2351_ = 0;
struct lean_results_1 _res = {v_b_2332_, v_tag_2351_};
return _res;
}
else
{
lean_object* v___x_2352_; lean_object* v___x_2353_; lean_object* v___x_2354_; lean_object* v_a_2355_; lean_object* v___y_2357_; lean_object* v___y_2358_; lean_object* v___y_2359_; lean_object* v___y_2360_; lean_object* v___y_2361_; lean_object* v___y_2362_; lean_object* v___y_2363_; lean_object* v___y_2364_; lean_object* v___y_2365_; lean_object* v___y_2366_; lean_object* v___x_2386_; 
lean_dec_ref(v_b_2332_);
v___x_2352_ = lean_box(0);
v___x_2353_ = lean_box(0);
v___x_2354_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___closed__0));
v_a_2355_ = lean_array_uget_borrowed(v_as_2329_, v_i_2331_);
lean_inc(v_a_2355_);
v___x_2386_ = lean_infer_type(v_a_2355_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_);
if (lean_ptr_tag(v___x_2386_) == 0)
{
lean_object* v_a_2387_; lean_object* v___y_2388_; uint8_t v___y_2389_; 
v_a_2387_ = lean_ctor_get(v___x_2386_, 0);
lean_inc(v_a_2387_);
lean_dec_ref_known(v___x_2386_, 1);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isMatchCondFalseHyp(v_a_2387_, v___x_2353_, v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_);
v___y_2388_ = _res.v0;
v___y_2389_ = _res.v1;
}
if (v___y_2389_ == 0)
{
uint8_t v___x_2390_; 
v___x_2390_ = lean_unbox(v___y_2388_);
lean_dec(v___y_2388_);
if (v___x_2390_ == 0)
{
lean_dec(v_a_2387_);
v_a_2345_ = v___x_2354_;
goto v___jp_2344_;
}
else
{
lean_object* v_toCold_2391_; lean_object* v_options_2392_; uint8_t v_hasTrace_2393_; 
v_toCold_2391_ = lean_ctor_get(v___y_2341_, 0);
v_options_2392_ = lean_ctor_get(v_toCold_2391_, 2);
v_hasTrace_2393_ = lean_ctor_get_uint8(v_options_2392_, sizeof(void*)*1);
if (v_hasTrace_2393_ == 0)
{
lean_dec(v_a_2387_);
v___y_2357_ = v___y_2333_;
v___y_2358_ = v___y_2334_;
v___y_2359_ = v___y_2335_;
v___y_2360_ = v___y_2336_;
v___y_2361_ = v___y_2337_;
v___y_2362_ = v___y_2338_;
v___y_2363_ = v___y_2339_;
v___y_2364_ = v___y_2340_;
v___y_2365_ = v___y_2341_;
v___y_2366_ = v___y_2342_;
goto v___jp_2356_;
}
else
{
lean_object* v_inheritedTraceOptions_2394_; lean_object* v___x_2395_; lean_object* v___x_2396_; uint8_t v___x_2397_; 
v_inheritedTraceOptions_2394_ = lean_ctor_get(v_toCold_2391_, 11);
v___x_2395_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3));
v___x_2396_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6);
v___x_2397_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_2394_, v_options_2392_, v___x_2396_);
if (v___x_2397_ == 0)
{
lean_dec(v_a_2387_);
v___y_2357_ = v___y_2333_;
v___y_2358_ = v___y_2334_;
v___y_2359_ = v___y_2335_;
v___y_2360_ = v___y_2336_;
v___y_2361_ = v___y_2337_;
v___y_2362_ = v___y_2338_;
v___y_2363_ = v___y_2339_;
v___y_2364_ = v___y_2340_;
v___y_2365_ = v___y_2341_;
v___y_2366_ = v___y_2342_;
goto v___jp_2356_;
}
else
{
lean_object* v___y_2398_; uint8_t v___y_2399_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_2333_, v___y_2334_, v___y_2335_, v___y_2336_, v___y_2337_, v___y_2338_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_);
v___y_2398_ = _res.v0;
v___y_2399_ = _res.v1;
}
if (v___y_2399_ == 0)
{
lean_object* v___x_2400_; lean_object* v___x_2401_; lean_object* v___x_2402_; lean_object* v___y_2403_; uint8_t v___y_2404_; 
lean_dec(v___y_2398_);
v___x_2400_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___closed__1);
v___x_2401_ = l_Lean_MessageData_ofExpr(v_a_2387_);
v___x_2402_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_2402_, 0, v___x_2400_);
lean_ctor_set(v___x_2402_, 1, v___x_2401_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v___x_2395_, v___x_2402_, v___y_2339_, v___y_2340_, v___y_2341_, v___y_2342_);
v___y_2403_ = _res.v0;
v___y_2404_ = _res.v1;
}
if (v___y_2404_ == 0)
{
lean_dec(v___y_2403_);
v___y_2357_ = v___y_2333_;
v___y_2358_ = v___y_2334_;
v___y_2359_ = v___y_2335_;
v___y_2360_ = v___y_2336_;
v___y_2361_ = v___y_2337_;
v___y_2362_ = v___y_2338_;
v___y_2363_ = v___y_2339_;
v___y_2364_ = v___y_2340_;
v___y_2365_ = v___y_2341_;
v___y_2366_ = v___y_2342_;
goto v___jp_2356_;
}
else
{
uint8_t v_tag_2405_; 
lean_dec_ref(v_e_2326_);
v_tag_2405_ = 1;
struct lean_results_1 _res = {v___y_2403_, v_tag_2405_};
return _res;
}
}
else
{
uint8_t v_tag_2406_; 
lean_dec(v_a_2387_);
lean_dec_ref(v_e_2326_);
v_tag_2406_ = 1;
struct lean_results_1 _res = {v___y_2398_, v_tag_2406_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_2407_; 
lean_dec(v_a_2387_);
lean_dec_ref(v_e_2326_);
v_tag_2407_ = 1;
struct lean_results_1 _res = {v___y_2388_, v_tag_2407_};
return _res;
}
}
else
{
lean_object* v_a_2408_; uint8_t v_tag_2409_; 
lean_dec_ref(v_e_2326_);
v_a_2408_ = lean_ctor_get(v___x_2386_, 0);
lean_inc(v_a_2408_);
lean_dec_ref_known(v___x_2386_, 1);
v_tag_2409_ = 1;
struct lean_results_1 _res = {v_a_2408_, v_tag_2409_};
return _res;
}
v___jp_2356_:
{
lean_object* v___y_2367_; uint8_t v___y_2368_; 
lean_inc(v_a_2355_);
lean_inc_ref(v_e_2326_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f(v_e_2326_, v_a_2355_, v___y_2357_, v___y_2358_, v___y_2359_, v___y_2360_, v___y_2361_, v___y_2362_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_);
v___y_2367_ = _res.v0;
v___y_2368_ = _res.v1;
}
if (v___y_2368_ == 0)
{
if (lean_obj_tag(v___y_2367_) == 1)
{
lean_object* v_val_2369_; lean_object* v___x_2371_; uint8_t v_isShared_2372_; uint8_t v_isSharedCheck_2384_; 
lean_dec_ref(v_e_2326_);
v_val_2369_ = lean_ctor_get(v___y_2367_, 0);
v_isSharedCheck_2384_ = !lean_is_exclusive(v___y_2367_);
if (v_isSharedCheck_2384_ == 0)
{
v___x_2371_ = v___y_2367_;
v_isShared_2372_ = v_isSharedCheck_2384_;
goto v_resetjp_2370_;
}
else
{
lean_inc(v_val_2369_);
lean_dec(v___y_2367_);
v___x_2371_ = lean_box(0);
v_isShared_2372_ = v_isSharedCheck_2384_;
goto v_resetjp_2370_;
}
v_resetjp_2370_:
{
uint8_t v___x_2373_; uint8_t v___x_2374_; lean_object* v___y_2375_; uint8_t v___y_2376_; 
v___x_2373_ = 0;
v___x_2374_ = 1;
{
struct lean_results_1 _res = l_Lean_Meta_mkLambdaFVars(v_xs_2327_, v_val_2369_, v___x_2373_, v___x_2328_, v___x_2373_, v___x_2328_, v___x_2374_, v___y_2363_, v___y_2364_, v___y_2365_, v___y_2366_);
v___y_2375_ = _res.v0;
v___y_2376_ = _res.v1;
}
if (v___y_2376_ == 0)
{
lean_object* v___x_2378_; 
if (v_isShared_2372_ == 0)
{
lean_ctor_set(v___x_2371_, 0, v___y_2375_);
v___x_2378_ = v___x_2371_;
goto v_reusejp_2377_;
}
else
{
lean_object* v_reuseFailAlloc_2382_; 
v_reuseFailAlloc_2382_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_2382_, 0, v___y_2375_);
v___x_2378_ = v_reuseFailAlloc_2382_;
goto v_reusejp_2377_;
}
v_reusejp_2377_:
{
lean_object* v___x_2379_; lean_object* v___x_2380_; uint8_t v_tag_2381_; 
v___x_2379_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_2379_, 0, v___x_2378_);
v___x_2380_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2380_, 0, v___x_2379_);
lean_ctor_set(v___x_2380_, 1, v___x_2352_);
v_tag_2381_ = 0;
struct lean_results_1 _res = {v___x_2380_, v_tag_2381_};
return _res;
}
}
else
{
uint8_t v_tag_2383_; 
lean_del_object(v___x_2371_);
v_tag_2383_ = 1;
struct lean_results_1 _res = {v___y_2375_, v_tag_2383_};
return _res;
}
}
}
else
{
lean_dec(v___y_2367_);
v_a_2345_ = v___x_2354_;
goto v___jp_2344_;
}
}
else
{
uint8_t v_tag_2385_; 
lean_dec_ref(v_e_2326_);
v_tag_2385_ = 1;
struct lean_results_1 _res = {v___y_2367_, v_tag_2385_};
return _res;
}
}
}
v___jp_2344_:
{
size_t v___x_2346_; size_t v___x_2347_; 
v___x_2346_ = ((size_t)1ULL);
v___x_2347_ = lean_usize_add(v_i_2331_, v___x_2346_);
lean_inc_ref(v_a_2345_);
v_i_2331_ = v___x_2347_;
v_b_2332_ = v_a_2345_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0___boxed(lean_object** _args){
lean_object* v_e_2410_ = _args[0];
lean_object* v_xs_2411_ = _args[1];
lean_object* v___x_2412_ = _args[2];
lean_object* v_as_2413_ = _args[3];
lean_object* v_sz_2414_ = _args[4];
lean_object* v_i_2415_ = _args[5];
lean_object* v_b_2416_ = _args[6];
lean_object* v___y_2417_ = _args[7];
lean_object* v___y_2418_ = _args[8];
lean_object* v___y_2419_ = _args[9];
lean_object* v___y_2420_ = _args[10];
lean_object* v___y_2421_ = _args[11];
lean_object* v___y_2422_ = _args[12];
lean_object* v___y_2423_ = _args[13];
lean_object* v___y_2424_ = _args[14];
lean_object* v___y_2425_ = _args[15];
lean_object* v___y_2426_ = _args[16];
lean_object* v___y_2427_ = _args[17];
_start:
{
uint8_t v___x_18521__boxed_2428_; size_t v_sz_boxed_2429_; size_t v_i_boxed_2430_; lean_object* v_res_2431_; 
v___x_18521__boxed_2428_ = lean_unbox(v___x_2412_);
v_sz_boxed_2429_ = lean_unbox_usize(v_sz_2414_);
lean_dec(v_sz_2414_);
v_i_boxed_2430_ = lean_unbox_usize(v_i_2415_);
lean_dec(v_i_2415_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0(v_e_2410_, v_xs_2411_, v___x_18521__boxed_2428_, v_as_2413_, v_sz_boxed_2429_, v_i_boxed_2430_, v_b_2416_, v___y_2417_, v___y_2418_, v___y_2419_, v___y_2420_, v___y_2421_, v___y_2422_, v___y_2423_, v___y_2424_, v___y_2425_, v___y_2426_);
v_res_2431_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2431_, 0, _res.v0);
}
lean_dec(v___y_2426_);
lean_dec_ref(v___y_2425_);
lean_dec(v___y_2424_);
lean_dec_ref(v___y_2423_);
lean_dec(v___y_2422_);
lean_dec_ref(v___y_2421_);
lean_dec(v___y_2420_);
lean_dec_ref(v___y_2419_);
lean_dec(v___y_2418_);
lean_dec(v___y_2417_);
lean_dec_ref(v_as_2413_);
lean_dec_ref(v_xs_2411_);
return v_res_2431_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f___lam__0(lean_object* v_e_2432_, uint8_t v___x_2433_, lean_object* v_xs_2434_, lean_object* v_x_2435_, lean_object* v___y_2436_, lean_object* v___y_2437_, lean_object* v___y_2438_, lean_object* v___y_2439_, lean_object* v___y_2440_, lean_object* v___y_2441_, lean_object* v___y_2442_, lean_object* v___y_2443_, lean_object* v___y_2444_, lean_object* v___y_2445_){
_start:
{
lean_object* v___x_2447_; lean_object* v___x_2448_; size_t v_sz_2449_; size_t v___x_2450_; lean_object* v___y_2451_; uint8_t v___y_2452_; 
v___x_2447_ = lean_box(0);
v___x_2448_ = ((lean_object*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f___lam__0___closed__0));
v_sz_2449_ = lean_array_size(v_xs_2434_);
v___x_2450_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_spec__0(v_e_2432_, v_xs_2434_, v___x_2433_, v_xs_2434_, v_sz_2449_, v___x_2450_, v___x_2448_, v___y_2436_, v___y_2437_, v___y_2438_, v___y_2439_, v___y_2440_, v___y_2441_, v___y_2442_, v___y_2443_, v___y_2444_, v___y_2445_);
v___y_2451_ = _res.v0;
v___y_2452_ = _res.v1;
}
if (v___y_2452_ == 0)
{
lean_object* v_fst_2453_; 
v_fst_2453_ = lean_ctor_get(v___y_2451_, 0);
lean_inc(v_fst_2453_);
lean_dec(v___y_2451_);
if (!lean_is_scalar(v_fst_2453_))
{
lean_object* v_val_2455_; uint8_t v_tag_2456_; 
v_val_2455_ = lean_ctor_get(v_fst_2453_, 0);
lean_inc(v_val_2455_);
lean_dec_ref_known(v_fst_2453_, 1);
v_tag_2456_ = 0;
struct lean_results_1 _res = {v_val_2455_, v_tag_2456_};
return _res;
}
else
{
uint8_t v_tag_2454_; 
v_tag_2454_ = 0;
struct lean_results_1 _res = {v___x_2447_, v_tag_2454_};
return _res;
}
}
else
{
uint8_t v_tag_2457_; 
v_tag_2457_ = 1;
struct lean_results_1 _res = {v___y_2451_, v_tag_2457_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f___lam__0___boxed(lean_object* v_e_2458_, lean_object* v___x_2459_, lean_object* v_xs_2460_, lean_object* v_x_2461_, lean_object* v___y_2462_, lean_object* v___y_2463_, lean_object* v___y_2464_, lean_object* v___y_2465_, lean_object* v___y_2466_, lean_object* v___y_2467_, lean_object* v___y_2468_, lean_object* v___y_2469_, lean_object* v___y_2470_, lean_object* v___y_2471_, lean_object* v___y_2472_){
_start:
{
uint8_t v___x_18690__boxed_2473_; lean_object* v_res_2474_; 
v___x_18690__boxed_2473_ = lean_unbox(v___x_2459_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f___lam__0(v_e_2458_, v___x_18690__boxed_2473_, v_xs_2460_, v_x_2461_, v___y_2462_, v___y_2463_, v___y_2464_, v___y_2465_, v___y_2466_, v___y_2467_, v___y_2468_, v___y_2469_, v___y_2470_, v___y_2471_);
v_res_2474_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2474_, 0, _res.v0);
}
lean_dec(v___y_2471_);
lean_dec_ref(v___y_2470_);
lean_dec(v___y_2469_);
lean_dec_ref(v___y_2468_);
lean_dec(v___y_2467_);
lean_dec_ref(v___y_2466_);
lean_dec(v___y_2465_);
lean_dec_ref(v___y_2464_);
lean_dec(v___y_2463_);
lean_dec(v___y_2462_);
lean_dec_ref(v_x_2461_);
lean_dec_ref(v_xs_2460_);
return v_res_2474_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f(lean_object* v_e_2475_, lean_object* v_a_2476_, lean_object* v_a_2477_, lean_object* v_a_2478_, lean_object* v_a_2479_, lean_object* v_a_2480_, lean_object* v_a_2481_, lean_object* v_a_2482_, lean_object* v_a_2483_, lean_object* v_a_2484_, lean_object* v_a_2485_){
_start:
{
lean_object* v___y_2490_; uint8_t v___y_2491_; 
lean_inc_ref(v_e_2475_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_2475_, v_a_2483_);
v___y_2490_ = _res.v0;
v___y_2491_ = _res.v1;
}
if (v___y_2491_ == 0)
{
lean_object* v___x_2492_; uint8_t v___x_2493_; 
v___x_2492_ = l_Lean_Expr_cleanupAnnotations(v___y_2490_);
lean_dec(v___y_2490_);
v___x_2493_ = l_Lean_Expr_isApp(v___x_2492_);
if (v___x_2493_ == 0)
{
lean_dec_ref(v___x_2492_);
lean_dec_ref(v_e_2475_);
goto v___jp_2487_;
}
else
{
lean_object* v___x_2494_; lean_object* v___x_2495_; uint8_t v___x_2496_; 
v___x_2494_ = l_Lean_Expr_appFnCleanup___redArg(v___x_2492_);
v___x_2495_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4));
v___x_2496_ = l_Lean_Expr_isConstOf(v___x_2494_, v___x_2495_);
lean_dec_ref(v___x_2494_);
if (v___x_2496_ == 0)
{
lean_dec_ref(v___x_2492_);
lean_dec_ref(v_e_2475_);
goto v___jp_2487_;
}
else
{
lean_object* v_arg_2497_; lean_object* v___x_2498_; lean_object* v___f_2499_; uint8_t v___x_2500_; 
v_arg_2497_ = lean_ctor_get(v___x_2492_, 1);
lean_inc_ref(v_arg_2497_);
lean_dec_ref(v___x_2492_);
v___x_2498_ = lean_box(v___x_2496_);
v___f_2499_ = lean_alloc_closure((void*)(l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f___lam__0___boxed), 15, 2);
lean_closure_set(v___f_2499_, 0, v_e_2475_);
lean_closure_set(v___f_2499_, 1, v___x_2498_);
v___x_2500_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f_go_x3f_spec__2___redArg(v_arg_2497_, v___f_2499_, v___x_2500_, v___x_2500_, v_a_2476_, v_a_2477_, v_a_2478_, v_a_2479_, v_a_2480_, v_a_2481_, v_a_2482_, v_a_2483_, v_a_2484_, v_a_2485_);
}
}
}
else
{
uint8_t v_tag_2503_; 
lean_dec_ref(v_e_2475_);
v_tag_2503_ = 1;
struct lean_results_1 _res = {v___y_2490_, v_tag_2503_};
return _res;
}
v___jp_2487_:
{
lean_object* v___x_2488_; uint8_t v_tag_2489_; 
v___x_2488_ = lean_box(0);
v_tag_2489_ = 0;
struct lean_results_1 _res = {v___x_2488_, v_tag_2489_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f___boxed(lean_object* v_e_2504_, lean_object* v_a_2505_, lean_object* v_a_2506_, lean_object* v_a_2507_, lean_object* v_a_2508_, lean_object* v_a_2509_, lean_object* v_a_2510_, lean_object* v_a_2511_, lean_object* v_a_2512_, lean_object* v_a_2513_, lean_object* v_a_2514_, lean_object* v_a_2515_){
_start:
{
lean_object* v_res_2516_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f(v_e_2504_, v_a_2505_, v_a_2506_, v_a_2507_, v_a_2508_, v_a_2509_, v_a_2510_, v_a_2511_, v_a_2512_, v_a_2513_, v_a_2514_);
v_res_2516_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2516_, 0, _res.v0);
}
lean_dec(v_a_2514_);
lean_dec_ref(v_a_2513_);
lean_dec(v_a_2512_);
lean_dec_ref(v_a_2511_);
lean_dec(v_a_2510_);
lean_dec_ref(v_a_2509_);
lean_dec(v_a_2508_);
lean_dec_ref(v_a_2507_);
lean_dec(v_a_2506_);
lean_dec(v_a_2505_);
return v_res_2516_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___redArg(lean_object* v_e_2517_, lean_object* v_a_2518_, lean_object* v_a_2519_, lean_object* v_a_2520_, lean_object* v_a_2521_){
_start:
{
lean_object* v___x_2523_; uint8_t v___x_2524_; uint8_t v___x_2525_; 
v___x_2523_ = l_Lean_Expr_getAppFn(v_e_2517_);
v___x_2524_ = l_Lean_Expr_isMVar(v___x_2523_);
lean_dec_ref(v___x_2523_);
v___x_2525_ = 1;
if (v___x_2524_ == 0)
{
lean_object* v___y_2526_; uint8_t v___y_2527_; 
lean_inc_ref(v_e_2517_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_e_2517_, v_a_2518_, v_a_2519_, v_a_2520_, v_a_2521_);
v___y_2526_ = _res.v0;
v___y_2527_ = _res.v1;
}
if (v___y_2527_ == 0)
{
if (!lean_is_scalar(v___y_2526_))
{
uint8_t v_tag_2530_; lean_object* v___x_2531_; 
lean_dec_ref_known(v___y_2526_, 1);
lean_dec_ref(v_e_2517_);
v_tag_2530_ = 0;
v___x_2531_ = lean_box(v___x_2525_);
struct lean_results_1 _res = {v___x_2531_, v_tag_2530_};
return _res;
}
else
{
return l_Lean_Meta_isLitValue(v_e_2517_, v_a_2518_, v_a_2519_, v_a_2520_, v_a_2521_);
}
}
else
{
uint8_t v_tag_2532_; 
lean_dec_ref(v_e_2517_);
v_tag_2532_ = 1;
struct lean_results_1 _res = {v___y_2526_, v_tag_2532_};
return _res;
}
}
else
{
uint8_t v_tag_2533_; lean_object* v___x_2534_; 
lean_dec_ref(v_e_2517_);
v_tag_2533_ = 0;
v___x_2534_ = lean_box(v___x_2525_);
struct lean_results_1 _res = {v___x_2534_, v_tag_2533_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___redArg___boxed(lean_object* v_e_2535_, lean_object* v_a_2536_, lean_object* v_a_2537_, lean_object* v_a_2538_, lean_object* v_a_2539_, lean_object* v_a_2540_){
_start:
{
lean_object* v_res_2541_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___redArg(v_e_2535_, v_a_2536_, v_a_2537_, v_a_2538_, v_a_2539_);
v_res_2541_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2541_, 0, _res.v0);
}
lean_dec(v_a_2539_);
lean_dec_ref(v_a_2538_);
lean_dec(v_a_2537_);
lean_dec_ref(v_a_2536_);
return v_res_2541_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike(lean_object* v_e_2542_, lean_object* v_a_2543_, lean_object* v_a_2544_, lean_object* v_a_2545_, lean_object* v_a_2546_, lean_object* v_a_2547_, lean_object* v_a_2548_, lean_object* v_a_2549_, lean_object* v_a_2550_, lean_object* v_a_2551_, lean_object* v_a_2552_){
_start:
{
return l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___redArg(v_e_2542_, v_a_2549_, v_a_2550_, v_a_2551_, v_a_2552_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___boxed(lean_object* v_e_2556_, lean_object* v_a_2557_, lean_object* v_a_2558_, lean_object* v_a_2559_, lean_object* v_a_2560_, lean_object* v_a_2561_, lean_object* v_a_2562_, lean_object* v_a_2563_, lean_object* v_a_2564_, lean_object* v_a_2565_, lean_object* v_a_2566_, lean_object* v_a_2567_){
_start:
{
lean_object* v_res_2568_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike(v_e_2556_, v_a_2557_, v_a_2558_, v_a_2559_, v_a_2560_, v_a_2561_, v_a_2562_, v_a_2563_, v_a_2564_, v_a_2565_, v_a_2566_);
v_res_2568_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2568_, 0, _res.v0);
}
lean_dec(v_a_2566_);
lean_dec_ref(v_a_2565_);
lean_dec(v_a_2564_);
lean_dec_ref(v_a_2563_);
lean_dec(v_a_2562_);
lean_dec_ref(v_a_2561_);
lean_dec(v_a_2560_);
lean_dec_ref(v_a_2559_);
lean_dec(v_a_2558_);
lean_dec(v_a_2557_);
return v_res_2568_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go(lean_object* v_e_2569_, lean_object* v_pat_2570_, lean_object* v_a_2571_, lean_object* v_a_2572_, lean_object* v_a_2573_, lean_object* v_a_2574_, lean_object* v_a_2575_, lean_object* v_a_2576_, lean_object* v_a_2577_, lean_object* v_a_2578_, lean_object* v_a_2579_, lean_object* v_a_2580_){
_start:
{
lean_object* v___x_2582_; uint8_t v_modified_2583_; 
v___x_2582_ = l_Lean_Expr_getAppFn(v_pat_2570_);
v_modified_2583_ = l_Lean_Expr_isMVar(v___x_2582_);
lean_dec_ref(v___x_2582_);
if (v_modified_2583_ == 0)
{
lean_object* v___y_2584_; uint8_t v___y_2585_; 
lean_inc_ref(v_e_2569_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_getRootENode___redArg(v_e_2569_, v_a_2571_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_);
v___y_2584_ = _res.v0;
v___y_2585_ = _res.v1;
}
if (v___y_2585_ == 0)
{
uint8_t v_ctor_2586_; 
v_ctor_2586_ = lean_ctor_get_uint8(v___y_2584_, sizeof(void*)*12 + 2);
if (v_ctor_2586_ == 0)
{
uint8_t v_interpreted_2587_; 
lean_dec_ref(v_pat_2570_);
v_interpreted_2587_ = lean_ctor_get_uint8(v___y_2584_, sizeof(void*)*12 + 1);
if (v_interpreted_2587_ == 0)
{
uint8_t v_tag_2588_; 
lean_dec(v___y_2584_);
v_tag_2588_ = 0;
struct lean_results_1 _res = {v_e_2569_, v_tag_2588_};
return _res;
}
else
{
lean_object* v_self_2589_; uint8_t v_tag_2590_; 
lean_dec_ref(v_e_2569_);
v_self_2589_ = lean_ctor_get(v___y_2584_, 0);
lean_inc_ref(v_self_2589_);
lean_dec(v___y_2584_);
v_tag_2590_ = 0;
struct lean_results_1 _res = {v_self_2589_, v_tag_2590_};
return _res;
}
}
else
{
lean_object* v_self_2591_; lean_object* v___y_2592_; uint8_t v___y_2593_; 
lean_dec_ref(v_e_2569_);
v_self_2591_ = lean_ctor_get(v___y_2584_, 0);
lean_inc_ref_n(v_self_2591_, 2);
lean_dec(v___y_2584_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_self_2591_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_);
v___y_2592_ = _res.v0;
v___y_2593_ = _res.v1;
}
if (v___y_2593_ == 0)
{
if (lean_obj_tag(v___y_2592_) == 1)
{
lean_object* v_val_2594_; lean_object* v___y_2595_; uint8_t v___y_2596_; 
v_val_2594_ = lean_ctor_get(v___y_2592_, 0);
lean_inc(v_val_2594_);
lean_dec_ref_known(v___y_2592_, 1);
lean_inc_ref(v_pat_2570_);
{
struct lean_results_1 _res = l_Lean_Meta_isConstructorApp_x3f(v_pat_2570_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_);
v___y_2595_ = _res.v0;
v___y_2596_ = _res.v1;
}
if (v___y_2596_ == 0)
{
if (lean_obj_tag(v___y_2595_) == 1)
{
lean_object* v_toConstantVal_2597_; lean_object* v_val_2598_; lean_object* v_toConstantVal_2599_; lean_object* v_numParams_2600_; lean_object* v_numFields_2601_; lean_object* v_name_2602_; lean_object* v_name_2603_; uint8_t v___x_2604_; 
v_toConstantVal_2597_ = lean_ctor_get(v_val_2594_, 0);
lean_inc_ref(v_toConstantVal_2597_);
v_val_2598_ = lean_ctor_get(v___y_2595_, 0);
lean_inc(v_val_2598_);
lean_dec_ref_known(v___y_2595_, 1);
v_toConstantVal_2599_ = lean_ctor_get(v_val_2598_, 0);
lean_inc_ref(v_toConstantVal_2599_);
lean_dec(v_val_2598_);
v_numParams_2600_ = lean_ctor_get(v_val_2594_, 3);
lean_inc(v_numParams_2600_);
v_numFields_2601_ = lean_ctor_get(v_val_2594_, 4);
lean_inc(v_numFields_2601_);
lean_dec(v_val_2594_);
v_name_2602_ = lean_ctor_get(v_toConstantVal_2597_, 0);
lean_inc(v_name_2602_);
lean_dec_ref(v_toConstantVal_2597_);
v_name_2603_ = lean_ctor_get(v_toConstantVal_2599_, 0);
lean_inc(v_name_2603_);
lean_dec_ref(v_toConstantVal_2599_);
v___x_2604_ = lean_name_eq(v_name_2602_, v_name_2603_);
lean_dec(v_name_2603_);
lean_dec(v_name_2602_);
if (v___x_2604_ == 0)
{
uint8_t v_tag_2605_; 
lean_dec(v_numFields_2601_);
lean_dec(v_numParams_2600_);
lean_dec_ref(v_pat_2570_);
v_tag_2605_ = 0;
struct lean_results_1 _res = {v_self_2591_, v_tag_2605_};
return _res;
}
else
{
lean_object* v___x_2606_; lean_object* v___y_2608_; lean_object* v___y_2609_; lean_object* v___y_2624_; lean_object* v___x_2629_; uint8_t v___x_2630_; 
v___x_2606_ = lean_nat_add(v_numParams_2600_, v_numFields_2601_);
lean_dec(v_numFields_2601_);
v___x_2629_ = l_Lean_Expr_getAppNumArgs(v_pat_2570_);
v___x_2630_ = lean_nat_dec_eq(v___x_2629_, v___x_2606_);
if (v___x_2630_ == 0)
{
uint8_t v_tag_2631_; 
lean_dec(v___x_2629_);
lean_dec(v___x_2606_);
lean_dec(v_numParams_2600_);
lean_dec_ref(v_pat_2570_);
v_tag_2631_ = 0;
struct lean_results_1 _res = {v_self_2591_, v_tag_2631_};
return _res;
}
else
{
uint8_t v___x_2632_; 
v___x_2632_ = l_Lean_Expr_isApp(v_pat_2570_);
if (v___x_2632_ == 0)
{
lean_object* v___x_2633_; 
lean_dec(v___x_2629_);
lean_dec_ref(v_pat_2570_);
v___x_2633_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0));
v___y_2624_ = v___x_2633_;
goto v___jp_2623_;
}
else
{
lean_object* v___x_2634_; 
v___x_2634_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2629_, v_pat_2570_);
lean_dec_ref(v_pat_2570_);
lean_dec(v___x_2629_);
v___y_2624_ = v___x_2634_;
goto v___jp_2623_;
}
}
v___jp_2607_:
{
lean_object* v___x_2610_; lean_object* v___x_2611_; lean_object* v___y_2612_; uint8_t v___y_2613_; 
v___x_2610_ = lean_box(v_modified_2583_);
v___x_2611_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_2611_, 0, v___y_2609_);
lean_ctor_set(v___x_2611_, 1, v___x_2610_);
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___redArg(v___x_2606_, v___y_2608_, v_numParams_2600_, v___x_2611_, v_a_2571_, v_a_2572_, v_a_2573_, v_a_2574_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_);
v___y_2612_ = _res.v0;
v___y_2613_ = _res.v1;
}
lean_dec_ref(v___y_2608_);
lean_dec(v___x_2606_);
if (v___y_2613_ == 0)
{
lean_object* v_snd_2614_; uint8_t v___x_2615_; 
v_snd_2614_ = lean_ctor_get(v___y_2612_, 1);
v___x_2615_ = lean_unbox(v_snd_2614_);
if (v___x_2615_ == 0)
{
uint8_t v_tag_2616_; 
lean_dec(v___y_2612_);
v_tag_2616_ = 0;
struct lean_results_1 _res = {v_self_2591_, v_tag_2616_};
return _res;
}
else
{
lean_object* v_fst_2617_; lean_object* v___x_2618_; lean_object* v___x_2619_; 
v_fst_2617_ = lean_ctor_get(v___y_2612_, 0);
lean_inc(v_fst_2617_);
lean_dec(v___y_2612_);
v___x_2618_ = l_Lean_Expr_getAppFn(v_self_2591_);
lean_dec_ref(v_self_2591_);
v___x_2619_ = l_Lean_mkAppN(v___x_2618_, v_fst_2617_);
lean_dec(v_fst_2617_);
return l_Lean_Meta_Sym_shareCommon(v___x_2619_, v_a_2575_, v_a_2576_, v_a_2577_, v_a_2578_, v_a_2579_, v_a_2580_);
}
}
else
{
uint8_t v_tag_2622_; 
lean_dec_ref(v_self_2591_);
v_tag_2622_ = 1;
struct lean_results_1 _res = {v___y_2612_, v_tag_2622_};
return _res;
}
}
v___jp_2623_:
{
uint8_t v___x_2625_; 
v___x_2625_ = l_Lean_Expr_isApp(v_self_2591_);
if (v___x_2625_ == 0)
{
lean_object* v___x_2626_; 
v___x_2626_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__0));
v___y_2608_ = v___y_2624_;
v___y_2609_ = v___x_2626_;
goto v___jp_2607_;
}
else
{
lean_object* v___x_2627_; lean_object* v___x_2628_; 
v___x_2627_ = l_Lean_Expr_getAppNumArgs(v_self_2591_);
v___x_2628_ = l___private_Lean_Expr_0__Lean_Expr_getAppArgsAux(v___x_2627_, v_self_2591_);
lean_dec(v___x_2627_);
v___y_2608_ = v___y_2624_;
v___y_2609_ = v___x_2628_;
goto v___jp_2607_;
}
}
}
}
else
{
uint8_t v_tag_2635_; 
lean_dec(v___y_2595_);
lean_dec(v_val_2594_);
lean_dec_ref(v_pat_2570_);
v_tag_2635_ = 0;
struct lean_results_1 _res = {v_self_2591_, v_tag_2635_};
return _res;
}
}
else
{
uint8_t v_tag_2636_; 
lean_dec(v_val_2594_);
lean_dec_ref(v_self_2591_);
lean_dec_ref(v_pat_2570_);
v_tag_2636_ = 1;
struct lean_results_1 _res = {v___y_2595_, v_tag_2636_};
return _res;
}
}
else
{
uint8_t v_tag_2637_; 
lean_dec(v___y_2592_);
lean_dec_ref(v_pat_2570_);
v_tag_2637_ = 0;
struct lean_results_1 _res = {v_self_2591_, v_tag_2637_};
return _res;
}
}
else
{
uint8_t v_tag_2638_; 
lean_dec_ref(v_self_2591_);
lean_dec_ref(v_pat_2570_);
v_tag_2638_ = 1;
struct lean_results_1 _res = {v___y_2592_, v_tag_2638_};
return _res;
}
}
}
else
{
uint8_t v_tag_2639_; 
lean_dec_ref(v_pat_2570_);
lean_dec_ref(v_e_2569_);
v_tag_2639_ = 1;
struct lean_results_1 _res = {v___y_2584_, v_tag_2639_};
return _res;
}
}
else
{
uint8_t v_tag_2640_; 
lean_dec_ref(v_pat_2570_);
v_tag_2640_ = 0;
struct lean_results_1 _res = {v_e_2569_, v_tag_2640_};
return _res;
}
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___redArg(lean_object* v_upperBound_2641_, lean_object* v___y_2642_, lean_object* v_a_2643_, lean_object* v_b_2644_, lean_object* v___y_2645_, lean_object* v___y_2646_, lean_object* v___y_2647_, lean_object* v___y_2648_, lean_object* v___y_2649_, lean_object* v___y_2650_, lean_object* v___y_2651_, lean_object* v___y_2652_, lean_object* v___y_2653_, lean_object* v___y_2654_){
_start:
{
lean_object* v_a_2657_; uint8_t v_modified_2662_; 
v_modified_2662_ = lean_nat_dec_lt(v_a_2643_, v_upperBound_2641_);
if (v_modified_2662_ == 0)
{
uint8_t v_tag_2663_; 
lean_dec(v_a_2643_);
v_tag_2663_ = 0;
struct lean_results_1 _res = {v_b_2644_, v_tag_2663_};
return _res;
}
else
{
lean_object* v_fst_2664_; lean_object* v_snd_2665_; lean_object* v___x_2667_; uint8_t v_isShared_2668_; uint8_t v_isSharedCheck_2686_; 
v_fst_2664_ = lean_ctor_get(v_b_2644_, 0);
v_snd_2665_ = lean_ctor_get(v_b_2644_, 1);
v_isSharedCheck_2686_ = !lean_is_exclusive(v_b_2644_);
if (v_isSharedCheck_2686_ == 0)
{
v___x_2667_ = v_b_2644_;
v_isShared_2668_ = v_isSharedCheck_2686_;
goto v_resetjp_2666_;
}
else
{
lean_inc(v_snd_2665_);
lean_inc(v_fst_2664_);
lean_dec(v_b_2644_);
v___x_2667_ = lean_box(0);
v_isShared_2668_ = v_isSharedCheck_2686_;
goto v_resetjp_2666_;
}
v_resetjp_2666_:
{
lean_object* v___x_2669_; lean_object* v___x_2670_; lean_object* v___x_2671_; lean_object* v___y_2672_; uint8_t v___y_2673_; 
v___x_2669_ = l_Lean_instInhabitedExpr;
v___x_2670_ = lean_array_get_borrowed(v___x_2669_, v_fst_2664_, v_a_2643_);
v___x_2671_ = lean_array_get_borrowed(v___x_2669_, v___y_2642_, v_a_2643_);
lean_inc(v___x_2671_);
lean_inc(v___x_2670_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go(v___x_2670_, v___x_2671_, v___y_2645_, v___y_2646_, v___y_2647_, v___y_2648_, v___y_2649_, v___y_2650_, v___y_2651_, v___y_2652_, v___y_2653_, v___y_2654_);
v___y_2672_ = _res.v0;
v___y_2673_ = _res.v1;
}
if (v___y_2673_ == 0)
{
size_t v___x_2674_; size_t v___x_2675_; uint8_t v___x_2676_; 
v___x_2674_ = lean_ptr_addr(v___x_2670_);
v___x_2675_ = lean_ptr_addr(v___y_2672_);
v___x_2676_ = lean_usize_dec_eq(v___x_2674_, v___x_2675_);
if (v___x_2676_ == 0)
{
lean_object* v___x_2677_; lean_object* v___x_2678_; lean_object* v___x_2680_; 
lean_dec(v_snd_2665_);
v___x_2677_ = lean_array_set(v_fst_2664_, v_a_2643_, v___y_2672_);
v___x_2678_ = lean_box(v_modified_2662_);
if (v_isShared_2668_ == 0)
{
lean_ctor_set(v___x_2667_, 1, v___x_2678_);
lean_ctor_set(v___x_2667_, 0, v___x_2677_);
v___x_2680_ = v___x_2667_;
goto v_reusejp_2679_;
}
else
{
lean_object* v_reuseFailAlloc_2681_; 
v_reuseFailAlloc_2681_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2681_, 0, v___x_2677_);
lean_ctor_set(v_reuseFailAlloc_2681_, 1, v___x_2678_);
v___x_2680_ = v_reuseFailAlloc_2681_;
goto v_reusejp_2679_;
}
v_reusejp_2679_:
{
v_a_2657_ = v___x_2680_;
goto v___jp_2656_;
}
}
else
{
lean_object* v___x_2683_; 
lean_dec(v___y_2672_);
if (v_isShared_2668_ == 0)
{
v___x_2683_ = v___x_2667_;
goto v_reusejp_2682_;
}
else
{
lean_object* v_reuseFailAlloc_2684_; 
v_reuseFailAlloc_2684_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2684_, 0, v_fst_2664_);
lean_ctor_set(v_reuseFailAlloc_2684_, 1, v_snd_2665_);
v___x_2683_ = v_reuseFailAlloc_2684_;
goto v_reusejp_2682_;
}
v_reusejp_2682_:
{
v_a_2657_ = v___x_2683_;
goto v___jp_2656_;
}
}
}
else
{
uint8_t v_tag_2685_; 
lean_del_object(v___x_2667_);
lean_dec(v_snd_2665_);
lean_dec(v_fst_2664_);
lean_dec(v_a_2643_);
v_tag_2685_ = 1;
struct lean_results_1 _res = {v___y_2672_, v_tag_2685_};
return _res;
}
}
}
v___jp_2656_:
{
lean_object* v___x_2658_; lean_object* v___x_2659_; 
v___x_2658_ = lean_unsigned_to_nat(1u);
v___x_2659_ = lean_nat_add(v_a_2643_, v___x_2658_);
lean_dec(v_a_2643_);
v_a_2643_ = v___x_2659_;
v_b_2644_ = v_a_2657_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___redArg___boxed(lean_object* v_upperBound_2687_, lean_object* v___y_2688_, lean_object* v_a_2689_, lean_object* v_b_2690_, lean_object* v___y_2691_, lean_object* v___y_2692_, lean_object* v___y_2693_, lean_object* v___y_2694_, lean_object* v___y_2695_, lean_object* v___y_2696_, lean_object* v___y_2697_, lean_object* v___y_2698_, lean_object* v___y_2699_, lean_object* v___y_2700_, lean_object* v___y_2701_){
_start:
{
lean_object* v_res_2702_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___redArg(v_upperBound_2687_, v___y_2688_, v_a_2689_, v_b_2690_, v___y_2691_, v___y_2692_, v___y_2693_, v___y_2694_, v___y_2695_, v___y_2696_, v___y_2697_, v___y_2698_, v___y_2699_, v___y_2700_);
v_res_2702_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2702_, 0, _res.v0);
}
lean_dec(v___y_2700_);
lean_dec_ref(v___y_2699_);
lean_dec(v___y_2698_);
lean_dec_ref(v___y_2697_);
lean_dec(v___y_2696_);
lean_dec_ref(v___y_2695_);
lean_dec(v___y_2694_);
lean_dec_ref(v___y_2693_);
lean_dec(v___y_2692_);
lean_dec(v___y_2691_);
lean_dec_ref(v___y_2688_);
lean_dec(v_upperBound_2687_);
return v_res_2702_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go___boxed(lean_object* v_e_2703_, lean_object* v_pat_2704_, lean_object* v_a_2705_, lean_object* v_a_2706_, lean_object* v_a_2707_, lean_object* v_a_2708_, lean_object* v_a_2709_, lean_object* v_a_2710_, lean_object* v_a_2711_, lean_object* v_a_2712_, lean_object* v_a_2713_, lean_object* v_a_2714_, lean_object* v_a_2715_){
_start:
{
lean_object* v_res_2716_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go(v_e_2703_, v_pat_2704_, v_a_2705_, v_a_2706_, v_a_2707_, v_a_2708_, v_a_2709_, v_a_2710_, v_a_2711_, v_a_2712_, v_a_2713_, v_a_2714_);
v_res_2716_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2716_, 0, _res.v0);
}
lean_dec(v_a_2714_);
lean_dec_ref(v_a_2713_);
lean_dec(v_a_2712_);
lean_dec_ref(v_a_2711_);
lean_dec(v_a_2710_);
lean_dec_ref(v_a_2709_);
lean_dec(v_a_2708_);
lean_dec_ref(v_a_2707_);
lean_dec(v_a_2706_);
lean_dec(v_a_2705_);
return v_res_2716_;
}
}
LEAN_EXPORT struct lean_results_1 l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0(lean_object* v_upperBound_2717_, lean_object* v___y_2718_, lean_object* v_inst_2719_, lean_object* v_R_2720_, lean_object* v_a_2721_, lean_object* v_b_2722_, lean_object* v_c_2723_, lean_object* v___y_2724_, lean_object* v___y_2725_, lean_object* v___y_2726_, lean_object* v___y_2727_, lean_object* v___y_2728_, lean_object* v___y_2729_, lean_object* v___y_2730_, lean_object* v___y_2731_, lean_object* v___y_2732_, lean_object* v___y_2733_){
_start:
{
return l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___redArg(v_upperBound_2717_, v___y_2718_, v_a_2721_, v_b_2722_, v___y_2724_, v___y_2725_, v___y_2726_, v___y_2727_, v___y_2728_, v___y_2729_, v___y_2730_, v___y_2731_, v___y_2732_, v___y_2733_);
}
}
LEAN_EXPORT lean_object* l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0___boxed(lean_object** _args){
lean_object* v_upperBound_2737_ = _args[0];
lean_object* v___y_2738_ = _args[1];
lean_object* v_inst_2739_ = _args[2];
lean_object* v_R_2740_ = _args[3];
lean_object* v_a_2741_ = _args[4];
lean_object* v_b_2742_ = _args[5];
lean_object* v_c_2743_ = _args[6];
lean_object* v___y_2744_ = _args[7];
lean_object* v___y_2745_ = _args[8];
lean_object* v___y_2746_ = _args[9];
lean_object* v___y_2747_ = _args[10];
lean_object* v___y_2748_ = _args[11];
lean_object* v___y_2749_ = _args[12];
lean_object* v___y_2750_ = _args[13];
lean_object* v___y_2751_ = _args[14];
lean_object* v___y_2752_ = _args[15];
lean_object* v___y_2753_ = _args[16];
lean_object* v___y_2754_ = _args[17];
_start:
{
lean_object* v_res_2755_; 
{
struct lean_results_1 _res = l_WellFounded_opaqueFix_u2083___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go_spec__0(v_upperBound_2737_, v___y_2738_, v_inst_2739_, v_R_2740_, v_a_2741_, v_b_2742_, v_c_2743_, v___y_2744_, v___y_2745_, v___y_2746_, v___y_2747_, v___y_2748_, v___y_2749_, v___y_2750_, v___y_2751_, v___y_2752_, v___y_2753_);
v_res_2755_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2755_, 0, _res.v0);
}
lean_dec(v___y_2753_);
lean_dec_ref(v___y_2752_);
lean_dec(v___y_2751_);
lean_dec_ref(v___y_2750_);
lean_dec(v___y_2749_);
lean_dec_ref(v___y_2748_);
lean_dec(v___y_2747_);
lean_dec_ref(v___y_2746_);
lean_dec(v___y_2745_);
lean_dec(v___y_2744_);
lean_dec_ref(v___y_2738_);
lean_dec(v_upperBound_2737_);
return v_res_2755_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___redArg(lean_object* v_e_2756_, lean_object* v___y_2757_){
_start:
{
uint8_t v___x_2759_; 
v___x_2759_ = l_Lean_Expr_hasMVar(v_e_2756_);
if (v___x_2759_ == 0)
{
uint8_t v_tag_2760_; 
v_tag_2760_ = 0;
struct lean_results_1 _res = {v_e_2756_, v_tag_2760_};
return _res;
}
else
{
lean_object* v___x_2761_; lean_object* v_mctx_2762_; lean_object* v___x_2763_; lean_object* v_fst_2764_; lean_object* v_snd_2765_; lean_object* v___x_2766_; lean_object* v_cache_2767_; lean_object* v_zetaDeltaFVarIds_2768_; lean_object* v_postponed_2769_; lean_object* v_diag_2770_; lean_object* v___x_2772_; uint8_t v_isShared_2773_; uint8_t v_isSharedCheck_2779_; 
v___x_2761_ = lean_st_ref_get(v___y_2757_);
v_mctx_2762_ = lean_ctor_get(v___x_2761_, 0);
lean_inc_ref(v_mctx_2762_);
lean_dec(v___x_2761_);
v___x_2763_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_2756_, v_mctx_2762_);
v_fst_2764_ = lean_ctor_get(v___x_2763_, 0);
lean_inc(v_fst_2764_);
v_snd_2765_ = lean_ctor_get(v___x_2763_, 1);
lean_inc(v_snd_2765_);
lean_dec_ref(v___x_2763_);
v___x_2766_ = lean_st_ref_take(v___y_2757_);
v_cache_2767_ = lean_ctor_get(v___x_2766_, 1);
v_zetaDeltaFVarIds_2768_ = lean_ctor_get(v___x_2766_, 2);
v_postponed_2769_ = lean_ctor_get(v___x_2766_, 3);
v_diag_2770_ = lean_ctor_get(v___x_2766_, 4);
v_isSharedCheck_2779_ = !lean_is_exclusive(v___x_2766_);
if (v_isSharedCheck_2779_ == 0)
{
lean_object* v_unused_2780_; 
v_unused_2780_ = lean_ctor_get(v___x_2766_, 0);
lean_dec(v_unused_2780_);
v___x_2772_ = v___x_2766_;
v_isShared_2773_ = v_isSharedCheck_2779_;
goto v_resetjp_2771_;
}
else
{
lean_inc(v_diag_2770_);
lean_inc(v_postponed_2769_);
lean_inc(v_zetaDeltaFVarIds_2768_);
lean_inc(v_cache_2767_);
lean_dec(v___x_2766_);
v___x_2772_ = lean_box(0);
v_isShared_2773_ = v_isSharedCheck_2779_;
goto v_resetjp_2771_;
}
v_resetjp_2771_:
{
lean_object* v___x_2775_; 
if (v_isShared_2773_ == 0)
{
lean_ctor_set(v___x_2772_, 0, v_snd_2765_);
v___x_2775_ = v___x_2772_;
goto v_reusejp_2774_;
}
else
{
lean_object* v_reuseFailAlloc_2778_; 
v_reuseFailAlloc_2778_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_2778_, 0, v_snd_2765_);
lean_ctor_set(v_reuseFailAlloc_2778_, 1, v_cache_2767_);
lean_ctor_set(v_reuseFailAlloc_2778_, 2, v_zetaDeltaFVarIds_2768_);
lean_ctor_set(v_reuseFailAlloc_2778_, 3, v_postponed_2769_);
lean_ctor_set(v_reuseFailAlloc_2778_, 4, v_diag_2770_);
v___x_2775_ = v_reuseFailAlloc_2778_;
goto v_reusejp_2774_;
}
v_reusejp_2774_:
{
lean_object* v___x_2776_; uint8_t v_tag_2777_; 
v___x_2776_ = lean_st_ref_put(v___y_2757_, v___x_2775_);
v_tag_2777_ = 0;
struct lean_results_1 _res = {v_fst_2764_, v_tag_2777_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___redArg___boxed(lean_object* v_e_2781_, lean_object* v___y_2782_, lean_object* v___y_2783_){
_start:
{
lean_object* v_res_2784_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___redArg(v_e_2781_, v___y_2782_);
v_res_2784_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2784_, 0, _res.v0);
}
lean_dec(v___y_2782_);
return v_res_2784_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0(lean_object* v_e_2785_, lean_object* v___y_2786_, lean_object* v___y_2787_, lean_object* v___y_2788_, lean_object* v___y_2789_, lean_object* v___y_2790_, lean_object* v___y_2791_, lean_object* v___y_2792_, lean_object* v___y_2793_, lean_object* v___y_2794_, lean_object* v___y_2795_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___redArg(v_e_2785_, v___y_2793_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___boxed(lean_object* v_e_2799_, lean_object* v___y_2800_, lean_object* v___y_2801_, lean_object* v___y_2802_, lean_object* v___y_2803_, lean_object* v___y_2804_, lean_object* v___y_2805_, lean_object* v___y_2806_, lean_object* v___y_2807_, lean_object* v___y_2808_, lean_object* v___y_2809_, lean_object* v___y_2810_){
_start:
{
lean_object* v_res_2811_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0(v_e_2799_, v___y_2800_, v___y_2801_, v___y_2802_, v___y_2803_, v___y_2804_, v___y_2805_, v___y_2806_, v___y_2807_, v___y_2808_, v___y_2809_);
v_res_2811_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2811_, 0, _res.v0);
}
lean_dec(v___y_2809_);
lean_dec_ref(v___y_2808_);
lean_dec(v___y_2807_);
lean_dec_ref(v___y_2806_);
lean_dec(v___y_2805_);
lean_dec_ref(v___y_2804_);
lean_dec(v___y_2803_);
lean_dec_ref(v___y_2802_);
lean_dec(v___y_2801_);
lean_dec(v___y_2800_);
return v_res_2811_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg___lam__0(lean_object* v_k_2812_, lean_object* v___y_2813_, lean_object* v___y_2814_, lean_object* v___y_2815_, lean_object* v___y_2816_, lean_object* v___y_2817_, lean_object* v___y_2818_, lean_object* v___y_2819_, lean_object* v___y_2820_, lean_object* v___y_2821_, lean_object* v___y_2822_){
_start:
{
lean_object* v___x_2824_; 
lean_inc(v___y_2818_);
lean_inc_ref(v___y_2817_);
lean_inc(v___y_2816_);
lean_inc_ref(v___y_2815_);
lean_inc(v___y_2814_);
lean_inc(v___y_2813_);
v___x_2824_ = lean_apply_11(v_k_2812_, v___y_2813_, v___y_2814_, v___y_2815_, v___y_2816_, v___y_2817_, v___y_2818_, v___y_2819_, v___y_2820_, v___y_2821_, v___y_2822_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_2824_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_2824_);
lean_dec_ref(v___x_2824_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg___lam__0___boxed(lean_object* v_k_2825_, lean_object* v___y_2826_, lean_object* v___y_2827_, lean_object* v___y_2828_, lean_object* v___y_2829_, lean_object* v___y_2830_, lean_object* v___y_2831_, lean_object* v___y_2832_, lean_object* v___y_2833_, lean_object* v___y_2834_, lean_object* v___y_2835_, lean_object* v___y_2836_){
_start:
{
lean_object* v_res_2837_; 
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg___lam__0(v_k_2825_, v___y_2826_, v___y_2827_, v___y_2828_, v___y_2829_, v___y_2830_, v___y_2831_, v___y_2832_, v___y_2833_, v___y_2834_, v___y_2835_);
v_res_2837_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2837_, 0, _res.v0);
}
lean_dec(v___y_2831_);
lean_dec_ref(v___y_2830_);
lean_dec(v___y_2829_);
lean_dec_ref(v___y_2828_);
lean_dec(v___y_2827_);
lean_dec(v___y_2826_);
return v_res_2837_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg(lean_object* v_k_2838_, uint8_t v_allowLevelAssignments_2839_, lean_object* v___y_2840_, lean_object* v___y_2841_, lean_object* v___y_2842_, lean_object* v___y_2843_, lean_object* v___y_2844_, lean_object* v___y_2845_, lean_object* v___y_2846_, lean_object* v___y_2847_, lean_object* v___y_2848_, lean_object* v___y_2849_){
_start:
{
lean_object* v___f_2851_; lean_object* v___y_2852_; uint8_t v___y_2853_; 
lean_inc(v___y_2845_);
lean_inc_ref(v___y_2844_);
lean_inc(v___y_2843_);
lean_inc_ref(v___y_2842_);
lean_inc(v___y_2841_);
lean_inc(v___y_2840_);
v___f_2851_ = lean_alloc_closure((void*)(l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg___lam__0___boxed), 12, 7);
lean_closure_set(v___f_2851_, 0, v_k_2838_);
lean_closure_set(v___f_2851_, 1, v___y_2840_);
lean_closure_set(v___f_2851_, 2, v___y_2841_);
lean_closure_set(v___f_2851_, 3, v___y_2842_);
lean_closure_set(v___f_2851_, 4, v___y_2843_);
lean_closure_set(v___f_2851_, 5, v___y_2844_);
lean_closure_set(v___f_2851_, 6, v___y_2845_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withNewMCtxDepthImp(lean_box(0), v_allowLevelAssignments_2839_, v___f_2851_, v___y_2846_, v___y_2847_, v___y_2848_, v___y_2849_);
v___y_2852_ = _res.v0;
v___y_2853_ = _res.v1;
}
if (v___y_2853_ == 0)
{
struct lean_results_1 _res = {v___y_2852_, v___y_2853_};
return _res;
}
else
{
uint8_t v_tag_2854_; 
v_tag_2854_ = 1;
struct lean_results_1 _res = {v___y_2852_, v_tag_2854_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg___boxed(lean_object* v_k_2855_, lean_object* v_allowLevelAssignments_2856_, lean_object* v___y_2857_, lean_object* v___y_2858_, lean_object* v___y_2859_, lean_object* v___y_2860_, lean_object* v___y_2861_, lean_object* v___y_2862_, lean_object* v___y_2863_, lean_object* v___y_2864_, lean_object* v___y_2865_, lean_object* v___y_2866_, lean_object* v___y_2867_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2868_; lean_object* v_res_2869_; 
v_allowLevelAssignments_boxed_2868_ = lean_unbox(v_allowLevelAssignments_2856_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg(v_k_2855_, v_allowLevelAssignments_boxed_2868_, v___y_2857_, v___y_2858_, v___y_2859_, v___y_2860_, v___y_2861_, v___y_2862_, v___y_2863_, v___y_2864_, v___y_2865_, v___y_2866_);
v_res_2869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2869_, 0, _res.v0);
}
lean_dec(v___y_2866_);
lean_dec_ref(v___y_2865_);
lean_dec(v___y_2864_);
lean_dec_ref(v___y_2863_);
lean_dec(v___y_2862_);
lean_dec_ref(v___y_2861_);
lean_dec(v___y_2860_);
lean_dec_ref(v___y_2859_);
lean_dec(v___y_2858_);
lean_dec(v___y_2857_);
return v_res_2869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2(lean_object* v_00_u03b1_2870_, lean_object* v_k_2871_, uint8_t v_allowLevelAssignments_2872_, lean_object* v___y_2873_, lean_object* v___y_2874_, lean_object* v___y_2875_, lean_object* v___y_2876_, lean_object* v___y_2877_, lean_object* v___y_2878_, lean_object* v___y_2879_, lean_object* v___y_2880_, lean_object* v___y_2881_, lean_object* v___y_2882_){
_start:
{
return l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg(v_k_2871_, v_allowLevelAssignments_2872_, v___y_2873_, v___y_2874_, v___y_2875_, v___y_2876_, v___y_2877_, v___y_2878_, v___y_2879_, v___y_2880_, v___y_2881_, v___y_2882_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___boxed(lean_object* v_00_u03b1_2886_, lean_object* v_k_2887_, lean_object* v_allowLevelAssignments_2888_, lean_object* v___y_2889_, lean_object* v___y_2890_, lean_object* v___y_2891_, lean_object* v___y_2892_, lean_object* v___y_2893_, lean_object* v___y_2894_, lean_object* v___y_2895_, lean_object* v___y_2896_, lean_object* v___y_2897_, lean_object* v___y_2898_, lean_object* v___y_2899_){
_start:
{
uint8_t v_allowLevelAssignments_boxed_2900_; lean_object* v_res_2901_; 
v_allowLevelAssignments_boxed_2900_ = lean_unbox(v_allowLevelAssignments_2888_);
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2(v_00_u03b1_2886_, v_k_2887_, v_allowLevelAssignments_boxed_2900_, v___y_2889_, v___y_2890_, v___y_2891_, v___y_2892_, v___y_2893_, v___y_2894_, v___y_2895_, v___y_2896_, v___y_2897_, v___y_2898_);
v_res_2901_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2901_, 0, _res.v0);
}
lean_dec(v___y_2898_);
lean_dec_ref(v___y_2897_);
lean_dec(v___y_2896_);
lean_dec_ref(v___y_2895_);
lean_dec(v___y_2894_);
lean_dec_ref(v___y_2893_);
lean_dec(v___y_2892_);
lean_dec_ref(v___y_2891_);
lean_dec(v___y_2890_);
lean_dec(v___y_2889_);
return v_res_2901_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_tryToProveFalse___lam__0(lean_object* v_cls_2902_, lean_object* v_____do__lift_2903_, lean_object* v___y_2904_, lean_object* v___y_2905_, lean_object* v___y_2906_, lean_object* v___y_2907_, lean_object* v___y_2908_, lean_object* v___y_2909_, lean_object* v___y_2910_, lean_object* v___y_2911_, lean_object* v___y_2912_, lean_object* v___y_2913_){
_start:
{
lean_object* v_toCold_2915_; lean_object* v_options_2916_; uint8_t v_hasTrace_2917_; 
v_toCold_2915_ = lean_ctor_get(v___y_2912_, 0);
v_options_2916_ = lean_ctor_get(v_toCold_2915_, 2);
v_hasTrace_2917_ = lean_ctor_get_uint8(v_options_2916_, sizeof(void*)*1);
if (v_hasTrace_2917_ == 0)
{
uint8_t v_tag_2918_; lean_object* v___x_2919_; 
lean_dec(v_cls_2902_);
v_tag_2918_ = 0;
v___x_2919_ = lean_box(v_hasTrace_2917_);
struct lean_results_1 _res = {v___x_2919_, v_tag_2918_};
return _res;
}
else
{
lean_object* v___x_2920_; lean_object* v___x_2921_; uint8_t v___x_2922_; uint8_t v_tag_2923_; lean_object* v___x_2924_; 
v___x_2920_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__5));
v___x_2921_ = l_Lean_Name_append(v___x_2920_, v_cls_2902_);
v___x_2922_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_____do__lift_2903_, v_options_2916_, v___x_2921_);
lean_dec(v___x_2921_);
v_tag_2923_ = 0;
v___x_2924_ = lean_box(v___x_2922_);
struct lean_results_1 _res = {v___x_2924_, v_tag_2923_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_tryToProveFalse___lam__0___boxed(lean_object* v_cls_2925_, lean_object* v_____do__lift_2926_, lean_object* v___y_2927_, lean_object* v___y_2928_, lean_object* v___y_2929_, lean_object* v___y_2930_, lean_object* v___y_2931_, lean_object* v___y_2932_, lean_object* v___y_2933_, lean_object* v___y_2934_, lean_object* v___y_2935_, lean_object* v___y_2936_, lean_object* v___y_2937_){
_start:
{
lean_object* v_res_2938_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_tryToProveFalse___lam__0(v_cls_2925_, v_____do__lift_2926_, v___y_2927_, v___y_2928_, v___y_2929_, v___y_2930_, v___y_2931_, v___y_2932_, v___y_2933_, v___y_2934_, v___y_2935_, v___y_2936_);
v_res_2938_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2938_, 0, _res.v0);
}
lean_dec(v___y_2936_);
lean_dec_ref(v___y_2935_);
lean_dec(v___y_2934_);
lean_dec_ref(v___y_2933_);
lean_dec(v___y_2932_);
lean_dec_ref(v___y_2931_);
lean_dec(v___y_2930_);
lean_dec_ref(v___y_2929_);
lean_dec(v___y_2928_);
lean_dec(v___y_2927_);
lean_dec_ref(v_____do__lift_2926_);
return v_res_2938_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__3(void){
_start:
{
lean_object* v_cls_2947_; lean_object* v___x_2948_; lean_object* v___x_2949_; 
v_cls_2947_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1));
v___x_2948_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__5));
v___x_2949_ = l_Lean_Name_append(v___x_2948_, v_cls_2947_);
return v___x_2949_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__5(void){
_start:
{
lean_object* v___x_2951_; lean_object* v___x_2952_; 
v___x_2951_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__4));
v___x_2952_ = l_Lean_stringToMessageData(v___x_2951_);
return v___x_2952_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1(lean_object* v_as_2953_, size_t v_sz_2954_, size_t v_i_2955_, lean_object* v_b_2956_, lean_object* v___y_2957_, lean_object* v___y_2958_, lean_object* v___y_2959_, lean_object* v___y_2960_, lean_object* v___y_2961_, lean_object* v___y_2962_, lean_object* v___y_2963_, lean_object* v___y_2964_, lean_object* v___y_2965_, lean_object* v___y_2966_){
_start:
{
lean_object* v_a_2969_; uint8_t v___x_2974_; 
v___x_2974_ = lean_usize_dec_lt(v_i_2955_, v_sz_2954_);
if (v___x_2974_ == 0)
{
uint8_t v_tag_2975_; 
v_tag_2975_ = 0;
struct lean_results_1 _res = {v_b_2956_, v_tag_2975_};
return _res;
}
else
{
lean_object* v_snd_2976_; lean_object* v___x_2978_; uint8_t v_isShared_2979_; uint8_t v_isSharedCheck_3138_; 
v_snd_2976_ = lean_ctor_get(v_b_2956_, 1);
v_isSharedCheck_3138_ = !lean_is_exclusive(v_b_2956_);
if (v_isSharedCheck_3138_ == 0)
{
lean_object* v_unused_3139_; 
v_unused_3139_ = lean_ctor_get(v_b_2956_, 0);
lean_dec(v_unused_3139_);
v___x_2978_ = v_b_2956_;
v_isShared_2979_ = v_isSharedCheck_3138_;
goto v_resetjp_2977_;
}
else
{
lean_inc(v_snd_2976_);
lean_dec(v_b_2956_);
v___x_2978_ = lean_box(0);
v_isShared_2979_ = v_isSharedCheck_3138_;
goto v_resetjp_2977_;
}
v_resetjp_2977_:
{
lean_object* v_array_2980_; lean_object* v_start_2981_; lean_object* v_stop_2982_; lean_object* v___x_2983_; uint8_t v___x_2984_; 
v_array_2980_ = lean_ctor_get(v_snd_2976_, 0);
v_start_2981_ = lean_ctor_get(v_snd_2976_, 1);
v_stop_2982_ = lean_ctor_get(v_snd_2976_, 2);
v___x_2983_ = lean_box(0);
v___x_2984_ = lean_nat_dec_lt(v_start_2981_, v_stop_2982_);
if (v___x_2984_ == 0)
{
lean_object* v___x_2986_; 
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 0, v___x_2983_);
v___x_2986_ = v___x_2978_;
goto v_reusejp_2985_;
}
else
{
lean_object* v_reuseFailAlloc_2988_; 
v_reuseFailAlloc_2988_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_2988_, 0, v___x_2983_);
lean_ctor_set(v_reuseFailAlloc_2988_, 1, v_snd_2976_);
v___x_2986_ = v_reuseFailAlloc_2988_;
goto v_reusejp_2985_;
}
v_reusejp_2985_:
{
uint8_t v_tag_2987_; 
v_tag_2987_ = 0;
struct lean_results_1 _res = {v___x_2986_, v_tag_2987_};
return _res;
}
}
else
{
lean_object* v___x_2990_; uint8_t v_isShared_2991_; uint8_t v_isSharedCheck_3134_; 
lean_inc(v_stop_2982_);
lean_inc(v_start_2981_);
lean_inc_ref(v_array_2980_);
v_isSharedCheck_3134_ = !lean_is_exclusive(v_snd_2976_);
if (v_isSharedCheck_3134_ == 0)
{
lean_object* v_unused_3135_; lean_object* v_unused_3136_; lean_object* v_unused_3137_; 
v_unused_3135_ = lean_ctor_get(v_snd_2976_, 2);
lean_dec(v_unused_3135_);
v_unused_3136_ = lean_ctor_get(v_snd_2976_, 1);
lean_dec(v_unused_3136_);
v_unused_3137_ = lean_ctor_get(v_snd_2976_, 0);
lean_dec(v_unused_3137_);
v___x_2990_ = v_snd_2976_;
v_isShared_2991_ = v_isSharedCheck_3134_;
goto v_resetjp_2989_;
}
else
{
lean_dec(v_snd_2976_);
v___x_2990_ = lean_box(0);
v_isShared_2991_ = v_isSharedCheck_3134_;
goto v_resetjp_2989_;
}
v_resetjp_2989_:
{
lean_object* v___x_2992_; lean_object* v___x_2993_; lean_object* v___x_2994_; lean_object* v___x_2996_; 
v___x_2992_ = lean_array_fget(v_array_2980_, v_start_2981_);
v___x_2993_ = lean_unsigned_to_nat(1u);
v___x_2994_ = lean_nat_add(v_start_2981_, v___x_2993_);
lean_dec(v_start_2981_);
if (v_isShared_2991_ == 0)
{
lean_ctor_set(v___x_2990_, 1, v___x_2994_);
v___x_2996_ = v___x_2990_;
goto v_reusejp_2995_;
}
else
{
lean_object* v_reuseFailAlloc_3133_; 
v_reuseFailAlloc_3133_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_3133_, 0, v_array_2980_);
lean_ctor_set(v_reuseFailAlloc_3133_, 1, v___x_2994_);
lean_ctor_set(v_reuseFailAlloc_3133_, 2, v_stop_2982_);
v___x_2996_ = v_reuseFailAlloc_3133_;
goto v_reusejp_2995_;
}
v_reusejp_2995_:
{
uint8_t v___x_2997_; 
v___x_2997_ = lean_unbox(v___x_2992_);
if (v___x_2997_ == 0)
{
lean_object* v___x_2999_; 
lean_dec(v___x_2992_);
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 1, v___x_2996_);
lean_ctor_set(v___x_2978_, 0, v___x_2983_);
v___x_2999_ = v___x_2978_;
goto v_reusejp_2998_;
}
else
{
lean_object* v_reuseFailAlloc_3000_; 
v_reuseFailAlloc_3000_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3000_, 0, v___x_2983_);
lean_ctor_set(v_reuseFailAlloc_3000_, 1, v___x_2996_);
v___x_2999_ = v_reuseFailAlloc_3000_;
goto v_reusejp_2998_;
}
v_reusejp_2998_:
{
v_a_2969_ = v___x_2999_;
goto v___jp_2968_;
}
}
else
{
lean_object* v_cls_3001_; lean_object* v_a_3002_; lean_object* v_____x_3004_; lean_object* v___y_3005_; lean_object* v___y_3006_; lean_object* v___y_3007_; lean_object* v___y_3008_; lean_object* v___x_3027_; 
v_cls_3001_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1));
v_a_3002_ = lean_array_uget_borrowed(v_as_2953_, v_i_2955_);
lean_inc(v_a_3002_);
v___x_3027_ = lean_infer_type(v_a_3002_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_);
if (lean_ptr_tag(v___x_3027_) == 0)
{
lean_object* v_a_3028_; lean_object* v___x_3029_; 
v_a_3028_ = lean_ctor_get(v___x_3027_, 0);
lean_inc(v_a_3028_);
lean_dec_ref_known(v___x_3027_, 1);
v___x_3029_ = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isEqHEq_x3f(v_a_3028_);
lean_dec(v_a_3028_);
if (lean_obj_tag(v___x_3029_) == 1)
{
lean_object* v_val_3030_; lean_object* v_snd_3031_; lean_object* v_fst_3032_; lean_object* v___x_3034_; uint8_t v_isShared_3035_; uint8_t v_isSharedCheck_3127_; 
v_val_3030_ = lean_ctor_get(v___x_3029_, 0);
lean_inc(v_val_3030_);
lean_dec_ref_known(v___x_3029_, 1);
v_snd_3031_ = lean_ctor_get(v_val_3030_, 1);
v_fst_3032_ = lean_ctor_get(v_val_3030_, 0);
v_isSharedCheck_3127_ = !lean_is_exclusive(v_val_3030_);
if (v_isSharedCheck_3127_ == 0)
{
v___x_3034_ = v_val_3030_;
v_isShared_3035_ = v_isSharedCheck_3127_;
goto v_resetjp_3033_;
}
else
{
lean_inc(v_snd_3031_);
lean_inc(v_fst_3032_);
lean_dec(v_val_3030_);
v___x_3034_ = lean_box(0);
v_isShared_3035_ = v_isSharedCheck_3127_;
goto v_resetjp_3033_;
}
v_resetjp_3033_:
{
lean_object* v_fst_3036_; lean_object* v_snd_3037_; lean_object* v___x_3039_; uint8_t v_isShared_3040_; uint8_t v_isSharedCheck_3126_; 
v_fst_3036_ = lean_ctor_get(v_snd_3031_, 0);
v_snd_3037_ = lean_ctor_get(v_snd_3031_, 1);
v_isSharedCheck_3126_ = !lean_is_exclusive(v_snd_3031_);
if (v_isSharedCheck_3126_ == 0)
{
v___x_3039_ = v_snd_3031_;
v_isShared_3040_ = v_isSharedCheck_3126_;
goto v_resetjp_3038_;
}
else
{
lean_inc(v_snd_3037_);
lean_inc(v_fst_3036_);
lean_dec(v_snd_3031_);
v___x_3039_ = lean_box(0);
v_isShared_3040_ = v_isSharedCheck_3126_;
goto v_resetjp_3038_;
}
v_resetjp_3038_:
{
uint8_t v___y_3042_; lean_object* v_lhs_x27_3043_; lean_object* v___y_3044_; lean_object* v___y_3045_; lean_object* v___y_3046_; lean_object* v___y_3047_; lean_object* v___y_3048_; lean_object* v___y_3049_; lean_object* v___y_3050_; lean_object* v___y_3051_; lean_object* v___y_3052_; lean_object* v___y_3053_; uint8_t v___y_3061_; lean_object* v___y_3062_; lean_object* v___y_3063_; lean_object* v___y_3064_; lean_object* v___y_3065_; lean_object* v___y_3066_; lean_object* v___y_3067_; lean_object* v___y_3068_; lean_object* v___y_3069_; lean_object* v___y_3070_; lean_object* v___y_3071_; lean_object* v___y_3072_; lean_object* v___y_3073_; uint8_t v___y_3093_; lean_object* v___y_3094_; uint8_t v___y_3115_; 
if (!lean_is_scalar(v_fst_3032_))
{
uint8_t v___x_3125_; 
lean_dec_ref_known(v_fst_3032_, 1);
v___x_3125_ = lean_unbox(v___x_2992_);
lean_dec(v___x_2992_);
v___y_3115_ = v___x_3125_;
goto v___jp_3114_;
}
else
{
uint8_t v___x_3124_; 
lean_dec(v___x_2992_);
v___x_3124_ = 0;
v___y_3115_ = v___x_3124_;
goto v___jp_3114_;
}
v___jp_3041_:
{
if (v___y_3042_ == 0)
{
lean_object* v___y_3054_; uint8_t v___y_3055_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_proveEq_x3f(v_fst_3036_, v_lhs_x27_3043_, v___y_3042_, v___y_3044_, v___y_3045_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_);
v___y_3054_ = _res.v0;
v___y_3055_ = _res.v1;
}
if (v___y_3055_ == 0)
{
v_____x_3004_ = v___y_3054_;
v___y_3005_ = v___y_3050_;
v___y_3006_ = v___y_3051_;
v___y_3007_ = v___y_3052_;
v___y_3008_ = v___y_3053_;
goto v___jp_3003_;
}
else
{
uint8_t v_tag_3056_; 
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3056_ = 1;
struct lean_results_1 _res = {v___y_3054_, v_tag_3056_};
return _res;
}
}
else
{
lean_object* v___y_3057_; uint8_t v___y_3058_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_proveHEq_x3f(v_fst_3036_, v_lhs_x27_3043_, v___y_3044_, v___y_3045_, v___y_3046_, v___y_3047_, v___y_3048_, v___y_3049_, v___y_3050_, v___y_3051_, v___y_3052_, v___y_3053_);
v___y_3057_ = _res.v0;
v___y_3058_ = _res.v1;
}
if (v___y_3058_ == 0)
{
v_____x_3004_ = v___y_3057_;
v___y_3005_ = v___y_3050_;
v___y_3006_ = v___y_3051_;
v___y_3007_ = v___y_3052_;
v___y_3008_ = v___y_3053_;
goto v___jp_3003_;
}
else
{
uint8_t v_tag_3059_; 
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3059_ = 1;
struct lean_results_1 _res = {v___y_3057_, v_tag_3059_};
return _res;
}
}
}
v___jp_3060_:
{
lean_object* v___y_3074_; uint8_t v___y_3075_; 
lean_inc_ref(v___y_3063_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isPatternLike___redArg(v___y_3063_, v___y_3070_, v___y_3071_, v___y_3072_, v___y_3073_);
v___y_3074_ = _res.v0;
v___y_3075_ = _res.v1;
}
if (v___y_3075_ == 0)
{
uint8_t v___x_3076_; 
v___x_3076_ = lean_unbox(v___y_3074_);
lean_dec(v___y_3074_);
if (v___x_3076_ == 0)
{
lean_object* v___x_3077_; lean_object* v___x_3079_; 
lean_dec_ref(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_dec(v_fst_3036_);
lean_del_object(v___x_2978_);
v___x_3077_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__2));
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 1, v___x_2996_);
lean_ctor_set(v___x_3039_, 0, v___x_3077_);
v___x_3079_ = v___x_3039_;
goto v_reusejp_3078_;
}
else
{
lean_object* v_reuseFailAlloc_3081_; 
v_reuseFailAlloc_3081_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3081_, 0, v___x_3077_);
lean_ctor_set(v_reuseFailAlloc_3081_, 1, v___x_2996_);
v___x_3079_ = v_reuseFailAlloc_3081_;
goto v_reusejp_3078_;
}
v_reusejp_3078_:
{
uint8_t v_tag_3080_; 
v_tag_3080_ = 0;
struct lean_results_1 _res = {v___x_3079_, v_tag_3080_};
return _res;
}
}
else
{
lean_object* v___y_3082_; uint8_t v___y_3083_; 
lean_inc_ref(v___y_3062_);
{
struct lean_results_1 _res = l_Lean_Meta_isDefEqD(v___y_3062_, v___y_3063_, v___y_3070_, v___y_3071_, v___y_3072_, v___y_3073_);
v___y_3082_ = _res.v0;
v___y_3083_ = _res.v1;
}
if (v___y_3083_ == 0)
{
uint8_t v___x_3084_; 
v___x_3084_ = lean_unbox(v___y_3082_);
lean_dec(v___y_3082_);
if (v___x_3084_ == 0)
{
lean_object* v___x_3085_; lean_object* v___x_3087_; 
lean_dec_ref(v___y_3062_);
lean_dec(v_fst_3036_);
lean_del_object(v___x_2978_);
v___x_3085_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__2));
if (v_isShared_3040_ == 0)
{
lean_ctor_set(v___x_3039_, 1, v___x_2996_);
lean_ctor_set(v___x_3039_, 0, v___x_3085_);
v___x_3087_ = v___x_3039_;
goto v_reusejp_3086_;
}
else
{
lean_object* v_reuseFailAlloc_3089_; 
v_reuseFailAlloc_3089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3089_, 0, v___x_3085_);
lean_ctor_set(v_reuseFailAlloc_3089_, 1, v___x_2996_);
v___x_3087_ = v_reuseFailAlloc_3089_;
goto v_reusejp_3086_;
}
v_reusejp_3086_:
{
uint8_t v_tag_3088_; 
v_tag_3088_ = 0;
struct lean_results_1 _res = {v___x_3087_, v_tag_3088_};
return _res;
}
}
else
{
lean_del_object(v___x_3039_);
v___y_3042_ = v___y_3061_;
v_lhs_x27_3043_ = v___y_3062_;
v___y_3044_ = v___y_3064_;
v___y_3045_ = v___y_3065_;
v___y_3046_ = v___y_3066_;
v___y_3047_ = v___y_3067_;
v___y_3048_ = v___y_3068_;
v___y_3049_ = v___y_3069_;
v___y_3050_ = v___y_3070_;
v___y_3051_ = v___y_3071_;
v___y_3052_ = v___y_3072_;
v___y_3053_ = v___y_3073_;
goto v___jp_3041_;
}
}
else
{
uint8_t v_tag_3090_; 
lean_dec_ref(v___y_3062_);
lean_del_object(v___x_3039_);
lean_dec(v_fst_3036_);
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3090_ = 1;
struct lean_results_1 _res = {v___y_3082_, v_tag_3090_};
return _res;
}
}
}
else
{
uint8_t v_tag_3091_; 
lean_dec_ref(v___y_3063_);
lean_dec_ref(v___y_3062_);
lean_del_object(v___x_3039_);
lean_dec(v_fst_3036_);
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3091_ = 1;
struct lean_results_1 _res = {v___y_3074_, v_tag_3091_};
return _res;
}
}
v___jp_3092_:
{
lean_object* v___y_3095_; uint8_t v___y_3096_; 
lean_inc_ref(v___y_3094_);
lean_inc(v_fst_3036_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_tryToProveFalse_go(v_fst_3036_, v___y_3094_, v___y_2957_, v___y_2958_, v___y_2959_, v___y_2960_, v___y_2961_, v___y_2962_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_);
v___y_3095_ = _res.v0;
v___y_3096_ = _res.v1;
}
if (v___y_3096_ == 0)
{
lean_object* v_toCold_3097_; lean_object* v_options_3098_; uint8_t v_hasTrace_3099_; 
v_toCold_3097_ = lean_ctor_get(v___y_2965_, 0);
v_options_3098_ = lean_ctor_get(v_toCold_3097_, 2);
v_hasTrace_3099_ = lean_ctor_get_uint8(v_options_3098_, sizeof(void*)*1);
if (v_hasTrace_3099_ == 0)
{
lean_del_object(v___x_3034_);
v___y_3061_ = v___y_3093_;
v___y_3062_ = v___y_3095_;
v___y_3063_ = v___y_3094_;
v___y_3064_ = v___y_2957_;
v___y_3065_ = v___y_2958_;
v___y_3066_ = v___y_2959_;
v___y_3067_ = v___y_2960_;
v___y_3068_ = v___y_2961_;
v___y_3069_ = v___y_2962_;
v___y_3070_ = v___y_2963_;
v___y_3071_ = v___y_2964_;
v___y_3072_ = v___y_2965_;
v___y_3073_ = v___y_2966_;
goto v___jp_3060_;
}
else
{
lean_object* v_inheritedTraceOptions_3100_; lean_object* v___x_3101_; uint8_t v___x_3102_; 
v_inheritedTraceOptions_3100_ = lean_ctor_get(v_toCold_3097_, 11);
v___x_3101_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__3);
v___x_3102_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3100_, v_options_3098_, v___x_3101_);
if (v___x_3102_ == 0)
{
lean_del_object(v___x_3034_);
v___y_3061_ = v___y_3093_;
v___y_3062_ = v___y_3095_;
v___y_3063_ = v___y_3094_;
v___y_3064_ = v___y_2957_;
v___y_3065_ = v___y_2958_;
v___y_3066_ = v___y_2959_;
v___y_3067_ = v___y_2960_;
v___y_3068_ = v___y_2961_;
v___y_3069_ = v___y_2962_;
v___y_3070_ = v___y_2963_;
v___y_3071_ = v___y_2964_;
v___y_3072_ = v___y_2965_;
v___y_3073_ = v___y_2966_;
goto v___jp_3060_;
}
else
{
lean_object* v___x_3103_; lean_object* v___x_3104_; lean_object* v___x_3106_; 
lean_inc(v___y_3095_);
v___x_3103_ = l_Lean_MessageData_ofExpr(v___y_3095_);
v___x_3104_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__5);
if (v_isShared_3035_ == 0)
{
lean_ctor_set_tag(v___x_3034_, 8);
lean_ctor_set(v___x_3034_, 1, v___x_3104_);
lean_ctor_set(v___x_3034_, 0, v___x_3103_);
v___x_3106_ = v___x_3034_;
goto v_reusejp_3105_;
}
else
{
lean_object* v_reuseFailAlloc_3112_; 
v_reuseFailAlloc_3112_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3112_, 0, v___x_3103_);
lean_ctor_set(v_reuseFailAlloc_3112_, 1, v___x_3104_);
v___x_3106_ = v_reuseFailAlloc_3112_;
goto v_reusejp_3105_;
}
v_reusejp_3105_:
{
lean_object* v___x_3107_; lean_object* v___x_3108_; lean_object* v___y_3109_; uint8_t v___y_3110_; 
lean_inc_ref(v___y_3094_);
v___x_3107_ = l_Lean_MessageData_ofExpr(v___y_3094_);
v___x_3108_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3108_, 0, v___x_3106_);
lean_ctor_set(v___x_3108_, 1, v___x_3107_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v_cls_3001_, v___x_3108_, v___y_2963_, v___y_2964_, v___y_2965_, v___y_2966_);
v___y_3109_ = _res.v0;
v___y_3110_ = _res.v1;
}
if (v___y_3110_ == 0)
{
lean_dec(v___y_3109_);
v___y_3061_ = v___y_3093_;
v___y_3062_ = v___y_3095_;
v___y_3063_ = v___y_3094_;
v___y_3064_ = v___y_2957_;
v___y_3065_ = v___y_2958_;
v___y_3066_ = v___y_2959_;
v___y_3067_ = v___y_2960_;
v___y_3068_ = v___y_2961_;
v___y_3069_ = v___y_2962_;
v___y_3070_ = v___y_2963_;
v___y_3071_ = v___y_2964_;
v___y_3072_ = v___y_2965_;
v___y_3073_ = v___y_2966_;
goto v___jp_3060_;
}
else
{
uint8_t v_tag_3111_; 
lean_dec(v___y_3095_);
lean_dec_ref(v___y_3094_);
lean_del_object(v___x_3039_);
lean_dec(v_fst_3036_);
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3111_ = 1;
struct lean_results_1 _res = {v___y_3109_, v_tag_3111_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_3113_; 
lean_dec_ref(v___y_3094_);
lean_del_object(v___x_3039_);
lean_dec(v_fst_3036_);
lean_del_object(v___x_3034_);
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3113_ = 1;
struct lean_results_1 _res = {v___y_3095_, v_tag_3113_};
return _res;
}
}
v___jp_3114_:
{
lean_object* v___y_3116_; uint8_t v___y_3117_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___redArg(v_snd_3037_, v___y_2964_);
v___y_3116_ = _res.v0;
v___y_3117_ = _res.v1;
}
if (v___y_3117_ == 0)
{
uint8_t v___x_3118_; 
v___x_3118_ = l_Lean_Expr_hasExprMVar(v___y_3116_);
if (v___x_3118_ == 0)
{
lean_object* v___y_3119_; uint8_t v___y_3120_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqv___redArg(v_fst_3036_, v___y_3116_, v___y_2957_);
v___y_3119_ = _res.v0;
v___y_3120_ = _res.v1;
}
if (v___y_3120_ == 0)
{
uint8_t v___x_3121_; 
v___x_3121_ = lean_unbox(v___y_3119_);
lean_dec(v___y_3119_);
if (v___x_3121_ == 0)
{
v___y_3093_ = v___y_3115_;
v___y_3094_ = v___y_3116_;
goto v___jp_3092_;
}
else
{
lean_del_object(v___x_3039_);
lean_del_object(v___x_3034_);
v___y_3042_ = v___y_3115_;
v_lhs_x27_3043_ = v___y_3116_;
v___y_3044_ = v___y_2957_;
v___y_3045_ = v___y_2958_;
v___y_3046_ = v___y_2959_;
v___y_3047_ = v___y_2960_;
v___y_3048_ = v___y_2961_;
v___y_3049_ = v___y_2962_;
v___y_3050_ = v___y_2963_;
v___y_3051_ = v___y_2964_;
v___y_3052_ = v___y_2965_;
v___y_3053_ = v___y_2966_;
goto v___jp_3041_;
}
}
else
{
uint8_t v_tag_3122_; 
lean_dec(v___y_3116_);
lean_del_object(v___x_3039_);
lean_dec(v_fst_3036_);
lean_del_object(v___x_3034_);
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3122_ = 1;
struct lean_results_1 _res = {v___y_3119_, v_tag_3122_};
return _res;
}
}
else
{
v___y_3093_ = v___y_3115_;
v___y_3094_ = v___y_3116_;
goto v___jp_3092_;
}
}
else
{
uint8_t v_tag_3123_; 
lean_del_object(v___x_3039_);
lean_dec(v_fst_3036_);
lean_del_object(v___x_3034_);
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3123_ = 1;
struct lean_results_1 _res = {v___y_3116_, v_tag_3123_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_3128_; lean_object* v___x_3129_; uint8_t v_tag_3130_; 
lean_dec(v___x_3029_);
lean_dec(v___x_2992_);
lean_del_object(v___x_2978_);
v___x_3128_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__2));
v___x_3129_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_3129_, 0, v___x_3128_);
lean_ctor_set(v___x_3129_, 1, v___x_2996_);
v_tag_3130_ = 0;
struct lean_results_1 _res = {v___x_3129_, v_tag_3130_};
return _res;
}
}
else
{
lean_object* v_a_3131_; uint8_t v_tag_3132_; 
lean_dec_ref(v___x_2996_);
lean_dec(v___x_2992_);
lean_del_object(v___x_2978_);
v_a_3131_ = lean_ctor_get(v___x_3027_, 0);
lean_inc(v_a_3131_);
lean_dec_ref_known(v___x_3027_, 1);
v_tag_3132_ = 1;
struct lean_results_1 _res = {v_a_3131_, v_tag_3132_};
return _res;
}
v___jp_3003_:
{
if (lean_obj_tag(v_____x_3004_) == 1)
{
lean_object* v_val_3009_; lean_object* v___y_3010_; uint8_t v___y_3011_; 
v_val_3009_ = lean_ctor_get(v_____x_3004_, 0);
lean_inc(v_val_3009_);
lean_dec_ref_known(v_____x_3004_, 1);
lean_inc(v_a_3002_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEq(v_a_3002_, v_val_3009_, v___y_3005_, v___y_3006_, v___y_3007_, v___y_3008_);
v___y_3010_ = _res.v0;
v___y_3011_ = _res.v1;
}
if (v___y_3011_ == 0)
{
uint8_t v___x_3012_; 
v___x_3012_ = lean_unbox(v___y_3010_);
lean_dec(v___y_3010_);
if (v___x_3012_ == 0)
{
lean_object* v___x_3013_; lean_object* v___x_3015_; 
v___x_3013_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__2));
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 1, v___x_2996_);
lean_ctor_set(v___x_2978_, 0, v___x_3013_);
v___x_3015_ = v___x_2978_;
goto v_reusejp_3014_;
}
else
{
lean_object* v_reuseFailAlloc_3017_; 
v_reuseFailAlloc_3017_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3017_, 0, v___x_3013_);
lean_ctor_set(v_reuseFailAlloc_3017_, 1, v___x_2996_);
v___x_3015_ = v_reuseFailAlloc_3017_;
goto v_reusejp_3014_;
}
v_reusejp_3014_:
{
uint8_t v_tag_3016_; 
v_tag_3016_ = 0;
struct lean_results_1 _res = {v___x_3015_, v_tag_3016_};
return _res;
}
}
else
{
lean_object* v___x_3019_; 
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 1, v___x_2996_);
lean_ctor_set(v___x_2978_, 0, v___x_2983_);
v___x_3019_ = v___x_2978_;
goto v_reusejp_3018_;
}
else
{
lean_object* v_reuseFailAlloc_3020_; 
v_reuseFailAlloc_3020_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3020_, 0, v___x_2983_);
lean_ctor_set(v_reuseFailAlloc_3020_, 1, v___x_2996_);
v___x_3019_ = v_reuseFailAlloc_3020_;
goto v_reusejp_3018_;
}
v_reusejp_3018_:
{
v_a_2969_ = v___x_3019_;
goto v___jp_2968_;
}
}
}
else
{
uint8_t v_tag_3021_; 
lean_dec_ref(v___x_2996_);
lean_del_object(v___x_2978_);
v_tag_3021_ = 1;
struct lean_results_1 _res = {v___y_3010_, v_tag_3021_};
return _res;
}
}
else
{
lean_object* v___x_3022_; lean_object* v___x_3024_; 
lean_dec(v_____x_3004_);
v___x_3022_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__2));
if (v_isShared_2979_ == 0)
{
lean_ctor_set(v___x_2978_, 1, v___x_2996_);
lean_ctor_set(v___x_2978_, 0, v___x_3022_);
v___x_3024_ = v___x_2978_;
goto v_reusejp_3023_;
}
else
{
lean_object* v_reuseFailAlloc_3026_; 
v_reuseFailAlloc_3026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3026_, 0, v___x_3022_);
lean_ctor_set(v_reuseFailAlloc_3026_, 1, v___x_2996_);
v___x_3024_ = v_reuseFailAlloc_3026_;
goto v_reusejp_3023_;
}
v_reusejp_3023_:
{
uint8_t v_tag_3025_; 
v_tag_3025_ = 0;
struct lean_results_1 _res = {v___x_3024_, v_tag_3025_};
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
v___jp_2968_:
{
size_t v___x_2970_; size_t v___x_2971_; 
v___x_2970_ = ((size_t)1ULL);
v___x_2971_ = lean_usize_add(v_i_2955_, v___x_2970_);
v_i_2955_ = v___x_2971_;
v_b_2956_ = v_a_2969_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___boxed(lean_object* v_as_3140_, lean_object* v_sz_3141_, lean_object* v_i_3142_, lean_object* v_b_3143_, lean_object* v___y_3144_, lean_object* v___y_3145_, lean_object* v___y_3146_, lean_object* v___y_3147_, lean_object* v___y_3148_, lean_object* v___y_3149_, lean_object* v___y_3150_, lean_object* v___y_3151_, lean_object* v___y_3152_, lean_object* v___y_3153_, lean_object* v___y_3154_){
_start:
{
size_t v_sz_boxed_3155_; size_t v_i_boxed_3156_; lean_object* v_res_3157_; 
v_sz_boxed_3155_ = lean_unbox_usize(v_sz_3141_);
lean_dec(v_sz_3141_);
v_i_boxed_3156_ = lean_unbox_usize(v_i_3142_);
lean_dec(v_i_3142_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1(v_as_3140_, v_sz_boxed_3155_, v_i_boxed_3156_, v_b_3143_, v___y_3144_, v___y_3145_, v___y_3146_, v___y_3147_, v___y_3148_, v___y_3149_, v___y_3150_, v___y_3151_, v___y_3152_, v___y_3153_);
v_res_3157_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3157_, 0, _res.v0);
}
lean_dec(v___y_3153_);
lean_dec_ref(v___y_3152_);
lean_dec(v___y_3151_);
lean_dec_ref(v___y_3150_);
lean_dec(v___y_3149_);
lean_dec_ref(v___y_3148_);
lean_dec(v___y_3147_);
lean_dec_ref(v___y_3146_);
lean_dec(v___y_3145_);
lean_dec(v___y_3144_);
lean_dec_ref(v_as_3140_);
return v_res_3157_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__1(void){
_start:
{
lean_object* v___x_3159_; lean_object* v___x_3160_; 
v___x_3159_ = ((lean_object*)(l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__0));
v___x_3160_ = l_Lean_stringToMessageData(v___x_3159_);
return v___x_3160_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_tryToProveFalse___lam__1(lean_object* v_arg_3161_, uint8_t v___x_3162_, lean_object* v_e_3163_, lean_object* v___f_3164_, lean_object* v_cls_3165_, lean_object* v___y_3166_, lean_object* v___y_3167_, lean_object* v___y_3168_, lean_object* v___y_3169_, lean_object* v___y_3170_, lean_object* v___y_3171_, lean_object* v___y_3172_, lean_object* v___y_3173_, lean_object* v___y_3174_, lean_object* v___y_3175_){
_start:
{
lean_object* v___y_3177_; uint8_t v___y_3178_; 
lean_inc_ref(v_arg_3161_);
{
struct lean_results_1 _res = l_Lean_Meta_forallMetaTelescope(v_arg_3161_, v___x_3162_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v___y_3177_ = _res.v0;
v___y_3178_ = _res.v1;
}
if (v___y_3178_ == 0)
{
lean_object* v_fst_3179_; lean_object* v___x_3181_; uint8_t v_isShared_3182_; uint8_t v_isSharedCheck_3240_; 
v_fst_3179_ = lean_ctor_get(v___y_3177_, 0);
v_isSharedCheck_3240_ = !lean_is_exclusive(v___y_3177_);
if (v_isSharedCheck_3240_ == 0)
{
lean_object* v_unused_3241_; 
v_unused_3241_ = lean_ctor_get(v___y_3177_, 1);
lean_dec(v_unused_3241_);
v___x_3181_ = v___y_3177_;
v_isShared_3182_ = v_isSharedCheck_3240_;
goto v_resetjp_3180_;
}
else
{
lean_inc(v_fst_3179_);
lean_dec(v___y_3177_);
v___x_3181_ = lean_box(0);
v_isShared_3182_ = v_isSharedCheck_3240_;
goto v_resetjp_3180_;
}
v_resetjp_3180_:
{
lean_object* v___x_3183_; lean_object* v___x_3184_; lean_object* v___x_3185_; lean_object* v___x_3186_; lean_object* v___x_3187_; lean_object* v___x_3189_; 
v___x_3183_ = l_Lean_Meta_mkGenDiseqMask(v_arg_3161_);
lean_dec_ref(v_arg_3161_);
v___x_3184_ = lean_unsigned_to_nat(0u);
v___x_3185_ = lean_array_get_size(v___x_3183_);
v___x_3186_ = l_Array_toSubarray___redArg(v___x_3183_, v___x_3184_, v___x_3185_);
v___x_3187_ = lean_box(0);
if (v_isShared_3182_ == 0)
{
lean_ctor_set(v___x_3181_, 1, v___x_3186_);
lean_ctor_set(v___x_3181_, 0, v___x_3187_);
v___x_3189_ = v___x_3181_;
goto v_reusejp_3188_;
}
else
{
lean_object* v_reuseFailAlloc_3239_; 
v_reuseFailAlloc_3239_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3239_, 0, v___x_3187_);
lean_ctor_set(v_reuseFailAlloc_3239_, 1, v___x_3186_);
v___x_3189_ = v_reuseFailAlloc_3239_;
goto v_reusejp_3188_;
}
v_reusejp_3188_:
{
size_t v_sz_3190_; size_t v___x_3191_; lean_object* v___y_3192_; uint8_t v___y_3193_; 
v_sz_3190_ = lean_array_size(v_fst_3179_);
v___x_3191_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1(v_fst_3179_, v_sz_3190_, v___x_3191_, v___x_3189_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v___y_3192_ = _res.v0;
v___y_3193_ = _res.v1;
}
if (v___y_3193_ == 0)
{
lean_object* v_fst_3194_; lean_object* v___x_3196_; uint8_t v_isShared_3197_; uint8_t v_isSharedCheck_3236_; 
v_fst_3194_ = lean_ctor_get(v___y_3192_, 0);
v_isSharedCheck_3236_ = !lean_is_exclusive(v___y_3192_);
if (v_isSharedCheck_3236_ == 0)
{
lean_object* v_unused_3237_; 
v_unused_3237_ = lean_ctor_get(v___y_3192_, 1);
lean_dec(v_unused_3237_);
v___x_3196_ = v___y_3192_;
v_isShared_3197_ = v_isSharedCheck_3236_;
goto v_resetjp_3195_;
}
else
{
lean_inc(v_fst_3194_);
lean_dec(v___y_3192_);
v___x_3196_ = lean_box(0);
v_isShared_3197_ = v_isSharedCheck_3236_;
goto v_resetjp_3195_;
}
v_resetjp_3195_:
{
if (!lean_is_scalar(v_fst_3194_))
{
lean_object* v_val_3234_; uint8_t v_tag_3235_; 
lean_del_object(v___x_3196_);
lean_dec(v_fst_3179_);
lean_dec(v_cls_3165_);
lean_dec_ref(v___f_3164_);
lean_dec_ref(v_e_3163_);
v_val_3234_ = lean_ctor_get(v_fst_3194_, 0);
lean_inc(v_val_3234_);
lean_dec_ref_known(v_fst_3194_, 1);
v_tag_3235_ = 0;
struct lean_results_1 _res = {v_val_3234_, v_tag_3235_};
return _res;
}
else
{
lean_object* v___y_3198_; uint8_t v___y_3199_; 
lean_inc_ref(v_e_3163_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_mkEqTrueProof(v_e_3163_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v___y_3198_ = _res.v0;
v___y_3199_ = _res.v1;
}
if (v___y_3199_ == 0)
{
lean_object* v___x_3200_; lean_object* v___x_3201_; lean_object* v___y_3202_; uint8_t v___y_3203_; lean_object* v___y_3207_; uint8_t v___y_3208_; 
v___x_3200_ = l_Lean_Meta_mkOfEqTrueCore(v_e_3163_, v___y_3198_);
v___x_3201_ = l_Lean_mkAppN(v___x_3200_, v_fst_3179_);
lean_dec(v_fst_3179_);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Meta_Grind_tryToProveFalse_spec__0___redArg(v___x_3201_, v___y_3173_);
v___y_3202_ = _res.v0;
v___y_3203_ = _res.v1;
}
lean_inc(v___y_3202_);
{
struct lean_results_1 _res = l_Lean_Meta_hasAssignableMVar(v___y_3202_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v___y_3207_ = _res.v0;
v___y_3208_ = _res.v1;
}
if (v___y_3208_ == 0)
{
uint8_t v___x_3209_; 
v___x_3209_ = lean_unbox(v___y_3207_);
lean_dec(v___y_3207_);
if (v___x_3209_ == 0)
{
lean_object* v_toCold_3210_; lean_object* v_inheritedTraceOptions_3211_; lean_object* v___x_3212_; 
v_toCold_3210_ = lean_ctor_get(v___y_3174_, 0);
v_inheritedTraceOptions_3211_ = lean_ctor_get(v_toCold_3210_, 11);
lean_inc(v___y_3175_);
lean_inc_ref(v___y_3174_);
lean_inc(v___y_3173_);
lean_inc_ref(v___y_3172_);
lean_inc(v___y_3171_);
lean_inc_ref(v___y_3170_);
lean_inc(v___y_3169_);
lean_inc_ref(v___y_3168_);
lean_inc(v___y_3167_);
lean_inc(v___y_3166_);
lean_inc_ref(v_inheritedTraceOptions_3211_);
v___x_3212_ = lean_apply_12(v___f_3164_, v_inheritedTraceOptions_3211_, v___y_3166_, v___y_3167_, v___y_3168_, v___y_3169_, v___y_3170_, v___y_3171_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_, lean_box(0));
if (lean_ptr_tag(v___x_3212_) == 0)
{
lean_object* v_a_3213_; uint8_t v___x_3214_; 
v_a_3213_ = lean_ctor_get(v___x_3212_, 0);
lean_inc(v_a_3213_);
lean_dec_ref_known(v___x_3212_, 1);
v___x_3214_ = lean_unbox(v_a_3213_);
lean_dec(v_a_3213_);
if (v___x_3214_ == 0)
{
lean_del_object(v___x_3196_);
lean_dec(v_cls_3165_);
goto v___jp_3204_;
}
else
{
lean_object* v___x_3215_; 
lean_inc(v___y_3202_);
v___x_3215_ = lean_infer_type(v___y_3202_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
if (lean_ptr_tag(v___x_3215_) == 0)
{
lean_object* v_a_3216_; lean_object* v___x_3217_; lean_object* v___x_3218_; lean_object* v___x_3220_; 
v_a_3216_ = lean_ctor_get(v___x_3215_, 0);
lean_inc(v_a_3216_);
lean_dec_ref_known(v___x_3215_, 1);
lean_inc(v___y_3202_);
v___x_3217_ = l_Lean_MessageData_ofExpr(v___y_3202_);
v___x_3218_ = lean_obj_once(&l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__1, &l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__1_once, _init_l_Lean_Meta_Grind_tryToProveFalse___lam__1___closed__1);
if (v_isShared_3197_ == 0)
{
lean_ctor_set_tag(v___x_3196_, 8);
lean_ctor_set(v___x_3196_, 1, v___x_3218_);
lean_ctor_set(v___x_3196_, 0, v___x_3217_);
v___x_3220_ = v___x_3196_;
goto v_reusejp_3219_;
}
else
{
lean_object* v_reuseFailAlloc_3226_; 
v_reuseFailAlloc_3226_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_3226_, 0, v___x_3217_);
lean_ctor_set(v_reuseFailAlloc_3226_, 1, v___x_3218_);
v___x_3220_ = v_reuseFailAlloc_3226_;
goto v_reusejp_3219_;
}
v_reusejp_3219_:
{
lean_object* v___x_3221_; lean_object* v___x_3222_; lean_object* v___y_3223_; uint8_t v___y_3224_; 
v___x_3221_ = l_Lean_MessageData_ofExpr(v_a_3216_);
v___x_3222_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3222_, 0, v___x_3220_);
lean_ctor_set(v___x_3222_, 1, v___x_3221_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v_cls_3165_, v___x_3222_, v___y_3172_, v___y_3173_, v___y_3174_, v___y_3175_);
v___y_3223_ = _res.v0;
v___y_3224_ = _res.v1;
}
if (v___y_3224_ == 0)
{
lean_dec(v___y_3223_);
goto v___jp_3204_;
}
else
{
uint8_t v_tag_3225_; 
lean_dec(v___y_3202_);
v_tag_3225_ = 1;
struct lean_results_1 _res = {v___y_3223_, v_tag_3225_};
return _res;
}
}
}
else
{
lean_object* v_a_3227_; uint8_t v_tag_3228_; 
lean_dec(v___y_3202_);
lean_del_object(v___x_3196_);
lean_dec(v_cls_3165_);
v_a_3227_ = lean_ctor_get(v___x_3215_, 0);
lean_inc(v_a_3227_);
lean_dec_ref_known(v___x_3215_, 1);
v_tag_3228_ = 1;
struct lean_results_1 _res = {v_a_3227_, v_tag_3228_};
return _res;
}
}
}
else
{
lean_object* v_a_3229_; uint8_t v_tag_3230_; 
lean_dec(v___y_3202_);
lean_del_object(v___x_3196_);
lean_dec(v_cls_3165_);
v_a_3229_ = lean_ctor_get(v___x_3212_, 0);
lean_inc(v_a_3229_);
lean_dec_ref_known(v___x_3212_, 1);
v_tag_3230_ = 1;
struct lean_results_1 _res = {v_a_3229_, v_tag_3230_};
return _res;
}
}
else
{
uint8_t v_tag_3231_; 
lean_dec(v___y_3202_);
lean_del_object(v___x_3196_);
lean_dec(v_cls_3165_);
lean_dec_ref(v___f_3164_);
v_tag_3231_ = 0;
struct lean_results_1 _res = {v___x_3187_, v_tag_3231_};
return _res;
}
}
else
{
uint8_t v_tag_3232_; 
lean_dec(v___y_3202_);
lean_del_object(v___x_3196_);
lean_dec(v_cls_3165_);
lean_dec_ref(v___f_3164_);
v_tag_3232_ = 1;
struct lean_results_1 _res = {v___y_3207_, v_tag_3232_};
return _res;
}
v___jp_3204_:
{
lean_object* v___x_3205_; uint8_t v_tag_3206_; 
v___x_3205_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_3205_, 0, v___y_3202_);
v_tag_3206_ = 0;
struct lean_results_1 _res = {v___x_3205_, v_tag_3206_};
return _res;
}
}
else
{
uint8_t v_tag_3233_; 
lean_del_object(v___x_3196_);
lean_dec(v_fst_3179_);
lean_dec(v_cls_3165_);
lean_dec_ref(v___f_3164_);
lean_dec_ref(v_e_3163_);
v_tag_3233_ = 1;
struct lean_results_1 _res = {v___y_3198_, v_tag_3233_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3238_; 
lean_dec(v_fst_3179_);
lean_dec(v_cls_3165_);
lean_dec_ref(v___f_3164_);
lean_dec_ref(v_e_3163_);
v_tag_3238_ = 1;
struct lean_results_1 _res = {v___y_3192_, v_tag_3238_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3242_; 
lean_dec(v_cls_3165_);
lean_dec_ref(v___f_3164_);
lean_dec_ref(v_e_3163_);
lean_dec_ref(v_arg_3161_);
v_tag_3242_ = 1;
struct lean_results_1 _res = {v___y_3177_, v_tag_3242_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_tryToProveFalse___lam__1___boxed(lean_object* v_arg_3243_, lean_object* v___x_3244_, lean_object* v_e_3245_, lean_object* v___f_3246_, lean_object* v_cls_3247_, lean_object* v___y_3248_, lean_object* v___y_3249_, lean_object* v___y_3250_, lean_object* v___y_3251_, lean_object* v___y_3252_, lean_object* v___y_3253_, lean_object* v___y_3254_, lean_object* v___y_3255_, lean_object* v___y_3256_, lean_object* v___y_3257_, lean_object* v___y_3258_){
_start:
{
uint8_t v___x_70973__boxed_3259_; lean_object* v_res_3260_; 
v___x_70973__boxed_3259_ = lean_unbox(v___x_3244_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_tryToProveFalse___lam__1(v_arg_3243_, v___x_70973__boxed_3259_, v_e_3245_, v___f_3246_, v_cls_3247_, v___y_3248_, v___y_3249_, v___y_3250_, v___y_3251_, v___y_3252_, v___y_3253_, v___y_3254_, v___y_3255_, v___y_3256_, v___y_3257_);
v_res_3260_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3260_, 0, _res.v0);
}
lean_dec(v___y_3257_);
lean_dec_ref(v___y_3256_);
lean_dec(v___y_3255_);
lean_dec_ref(v___y_3254_);
lean_dec(v___y_3253_);
lean_dec_ref(v___y_3252_);
lean_dec(v___y_3251_);
lean_dec_ref(v___y_3250_);
lean_dec(v___y_3249_);
lean_dec(v___y_3248_);
return v_res_3260_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_tryToProveFalse(lean_object* v_e_3263_, lean_object* v_a_3264_, lean_object* v_a_3265_, lean_object* v_a_3266_, lean_object* v_a_3267_, lean_object* v_a_3268_, lean_object* v_a_3269_, lean_object* v_a_3270_, lean_object* v_a_3271_, lean_object* v_a_3272_, lean_object* v_a_3273_){
_start:
{
lean_object* v_toCold_3278_; lean_object* v_inheritedTraceOptions_3279_; lean_object* v_cls_3280_; lean_object* v___f_3281_; lean_object* v___y_3283_; lean_object* v___y_3284_; lean_object* v___y_3285_; lean_object* v___y_3286_; lean_object* v___y_3287_; lean_object* v___y_3288_; lean_object* v___y_3289_; lean_object* v___y_3290_; lean_object* v___y_3291_; lean_object* v___y_3292_; lean_object* v___y_3314_; uint8_t v___y_3315_; uint8_t v___x_3316_; 
v_toCold_3278_ = lean_ctor_get(v_a_3272_, 0);
v_inheritedTraceOptions_3279_ = lean_ctor_get(v_toCold_3278_, 11);
v_cls_3280_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Meta_Grind_tryToProveFalse_spec__1___closed__1));
v___f_3281_ = ((lean_object*)(l_Lean_Meta_Grind_tryToProveFalse___closed__0));
{
struct lean_results_1 _res = l_Lean_Meta_Grind_tryToProveFalse___lam__0(v_cls_3280_, v_inheritedTraceOptions_3279_, v_a_3264_, v_a_3265_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_);
v___y_3314_ = _res.v0;
v___y_3315_ = _res.v1;
}
v___x_3316_ = lean_unbox(v___y_3314_);
lean_dec(v___y_3314_);
if (v___x_3316_ == 0)
{
v___y_3283_ = v_a_3264_;
v___y_3284_ = v_a_3265_;
v___y_3285_ = v_a_3266_;
v___y_3286_ = v_a_3267_;
v___y_3287_ = v_a_3268_;
v___y_3288_ = v_a_3269_;
v___y_3289_ = v_a_3270_;
v___y_3290_ = v_a_3271_;
v___y_3291_ = v_a_3272_;
v___y_3292_ = v_a_3273_;
goto v___jp_3282_;
}
else
{
lean_object* v___y_3317_; uint8_t v___y_3318_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_3264_, v_a_3265_, v_a_3266_, v_a_3267_, v_a_3268_, v_a_3269_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_);
v___y_3317_ = _res.v0;
v___y_3318_ = _res.v1;
}
if (v___y_3318_ == 0)
{
lean_object* v___x_3319_; lean_object* v___y_3320_; uint8_t v___y_3321_; 
lean_dec(v___y_3317_);
lean_inc_ref(v_e_3263_);
v___x_3319_ = l_Lean_MessageData_ofExpr(v_e_3263_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v_cls_3280_, v___x_3319_, v_a_3270_, v_a_3271_, v_a_3272_, v_a_3273_);
v___y_3320_ = _res.v0;
v___y_3321_ = _res.v1;
}
if (v___y_3321_ == 0)
{
lean_dec(v___y_3320_);
v___y_3283_ = v_a_3264_;
v___y_3284_ = v_a_3265_;
v___y_3285_ = v_a_3266_;
v___y_3286_ = v_a_3267_;
v___y_3287_ = v_a_3268_;
v___y_3288_ = v_a_3269_;
v___y_3289_ = v_a_3270_;
v___y_3290_ = v_a_3271_;
v___y_3291_ = v_a_3272_;
v___y_3292_ = v_a_3273_;
goto v___jp_3282_;
}
else
{
lean_dec_ref(v_e_3263_);
struct lean_results_1 _res = {v___y_3320_, v___y_3321_};
return _res;
}
}
else
{
lean_dec_ref(v_e_3263_);
struct lean_results_1 _res = {v___y_3317_, v___y_3318_};
return _res;
}
}
v___jp_3275_:
{
lean_object* v___x_3276_; uint8_t v_tag_3277_; 
v___x_3276_ = lean_box(0);
v_tag_3277_ = 0;
struct lean_results_1 _res = {v___x_3276_, v_tag_3277_};
return _res;
}
v___jp_3282_:
{
lean_object* v___y_3293_; uint8_t v___y_3294_; 
lean_inc_ref(v_e_3263_);
{
struct lean_results_1 _res = l_Lean_Meta_instantiateMVarsIfMVarApp___redArg(v_e_3263_, v___y_3290_);
v___y_3293_ = _res.v0;
v___y_3294_ = _res.v1;
}
if (v___y_3294_ == 0)
{
lean_object* v___x_3295_; uint8_t v___x_3296_; 
v___x_3295_ = l_Lean_Expr_cleanupAnnotations(v___y_3293_);
lean_dec(v___y_3293_);
v___x_3296_ = l_Lean_Expr_isApp(v___x_3295_);
if (v___x_3296_ == 0)
{
lean_dec_ref(v___x_3295_);
lean_dec_ref(v_e_3263_);
goto v___jp_3275_;
}
else
{
lean_object* v___x_3297_; lean_object* v___x_3298_; uint8_t v___x_3299_; 
v___x_3297_ = l_Lean_Expr_appFnCleanup___redArg(v___x_3295_);
v___x_3298_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4));
v___x_3299_ = l_Lean_Expr_isConstOf(v___x_3297_, v___x_3298_);
lean_dec_ref(v___x_3297_);
if (v___x_3299_ == 0)
{
lean_dec_ref(v___x_3295_);
lean_dec_ref(v_e_3263_);
goto v___jp_3275_;
}
else
{
lean_object* v_arg_3300_; uint8_t v___x_3301_; lean_object* v___x_3302_; lean_object* v___f_3303_; uint8_t v___x_3304_; lean_object* v___y_3305_; uint8_t v___y_3306_; 
v_arg_3300_ = lean_ctor_get(v___x_3295_, 1);
lean_inc_ref(v_arg_3300_);
lean_dec_ref(v___x_3295_);
v___x_3301_ = 0;
v___x_3302_ = lean_box(v___x_3301_);
v___f_3303_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_tryToProveFalse___lam__1___boxed), 16, 5);
lean_closure_set(v___f_3303_, 0, v_arg_3300_);
lean_closure_set(v___f_3303_, 1, v___x_3302_);
lean_closure_set(v___f_3303_, 2, v_e_3263_);
lean_closure_set(v___f_3303_, 3, v___f_3281_);
lean_closure_set(v___f_3303_, 4, v_cls_3280_);
v___x_3304_ = 0;
{
struct lean_results_1 _res = l_Lean_Meta_withNewMCtxDepth___at___00Lean_Meta_Grind_tryToProveFalse_spec__2___redArg(v___f_3303_, v___x_3304_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
v___y_3305_ = _res.v0;
v___y_3306_ = _res.v1;
}
if (v___y_3306_ == 0)
{
if (lean_obj_tag(v___y_3305_) == 1)
{
lean_object* v_val_3307_; 
v_val_3307_ = lean_ctor_get(v___y_3305_, 0);
lean_inc(v_val_3307_);
lean_dec_ref_known(v___y_3305_, 1);
return l_Lean_Meta_Grind_closeGoal(v_val_3307_, v___y_3283_, v___y_3284_, v___y_3285_, v___y_3286_, v___y_3287_, v___y_3288_, v___y_3289_, v___y_3290_, v___y_3291_, v___y_3292_);
}
else
{
lean_object* v___x_3310_; uint8_t v_tag_3311_; 
lean_dec(v___y_3305_);
v___x_3310_ = lean_box(0);
v_tag_3311_ = 0;
struct lean_results_1 _res = {v___x_3310_, v_tag_3311_};
return _res;
}
}
else
{
uint8_t v_tag_3312_; 
v_tag_3312_ = 1;
struct lean_results_1 _res = {v___y_3305_, v_tag_3312_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_3313_; 
lean_dec_ref(v_e_3263_);
v_tag_3313_ = 1;
struct lean_results_1 _res = {v___y_3293_, v_tag_3313_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_tryToProveFalse___boxed(lean_object* v_e_3322_, lean_object* v_a_3323_, lean_object* v_a_3324_, lean_object* v_a_3325_, lean_object* v_a_3326_, lean_object* v_a_3327_, lean_object* v_a_3328_, lean_object* v_a_3329_, lean_object* v_a_3330_, lean_object* v_a_3331_, lean_object* v_a_3332_, lean_object* v_a_3333_){
_start:
{
lean_object* v_res_3334_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_tryToProveFalse(v_e_3322_, v_a_3323_, v_a_3324_, v_a_3325_, v_a_3326_, v_a_3327_, v_a_3328_, v_a_3329_, v_a_3330_, v_a_3331_, v_a_3332_);
v_res_3334_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3334_, 0, _res.v0);
}
lean_dec(v_a_3332_);
lean_dec_ref(v_a_3331_);
lean_dec(v_a_3330_);
lean_dec_ref(v_a_3329_);
lean_dec(v_a_3328_);
lean_dec_ref(v_a_3327_);
lean_dec(v_a_3326_);
lean_dec_ref(v_a_3325_);
lean_dec(v_a_3324_);
lean_dec(v_a_3323_);
return v_res_3334_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateMatchCondUp___closed__1(void){
_start:
{
lean_object* v___x_3336_; lean_object* v___x_3337_; 
v___x_3336_ = ((lean_object*)(l_Lean_Meta_Grind_propagateMatchCondUp___closed__0));
v___x_3337_ = l_Lean_stringToMessageData(v___x_3336_);
return v___x_3337_;
}
}
static lean_object* _init_l_Lean_Meta_Grind_propagateMatchCondUp___closed__3(void){
_start:
{
lean_object* v___x_3339_; lean_object* v___x_3340_; 
v___x_3339_ = ((lean_object*)(l_Lean_Meta_Grind_propagateMatchCondUp___closed__2));
v___x_3340_ = l_Lean_stringToMessageData(v___x_3339_);
return v___x_3340_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateMatchCondUp(lean_object* v_e_3341_, lean_object* v_a_3342_, lean_object* v_a_3343_, lean_object* v_a_3344_, lean_object* v_a_3345_, lean_object* v_a_3346_, lean_object* v_a_3347_, lean_object* v_a_3348_, lean_object* v_a_3349_, lean_object* v_a_3350_, lean_object* v_a_3351_){
_start:
{
lean_object* v___y_3357_; lean_object* v___y_3358_; lean_object* v___y_3359_; lean_object* v___y_3360_; lean_object* v___y_3361_; lean_object* v___y_3362_; lean_object* v___y_3363_; lean_object* v___y_3364_; lean_object* v_toCold_3368_; lean_object* v_options_3369_; lean_object* v_inheritedTraceOptions_3370_; uint8_t v_hasTrace_3371_; lean_object* v_cls_3372_; lean_object* v___y_3374_; lean_object* v___y_3375_; lean_object* v___y_3376_; lean_object* v___y_3377_; lean_object* v___y_3378_; lean_object* v___y_3379_; lean_object* v___y_3380_; lean_object* v___y_3381_; lean_object* v___y_3382_; lean_object* v___y_3383_; 
v_toCold_3368_ = lean_ctor_get(v_a_3350_, 0);
v_options_3369_ = lean_ctor_get(v_toCold_3368_, 2);
v_inheritedTraceOptions_3370_ = lean_ctor_get(v_toCold_3368_, 11);
v_hasTrace_3371_ = lean_ctor_get_uint8(v_options_3369_, sizeof(void*)*1);
v_cls_3372_ = ((lean_object*)(l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__3));
if (v_hasTrace_3371_ == 0)
{
v___y_3374_ = v_a_3342_;
v___y_3375_ = v_a_3343_;
v___y_3376_ = v_a_3344_;
v___y_3377_ = v_a_3345_;
v___y_3378_ = v_a_3346_;
v___y_3379_ = v_a_3347_;
v___y_3380_ = v_a_3348_;
v___y_3381_ = v_a_3349_;
v___y_3382_ = v_a_3350_;
v___y_3383_ = v_a_3351_;
goto v___jp_3373_;
}
else
{
lean_object* v___x_3431_; uint8_t v___x_3432_; 
v___x_3431_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6);
v___x_3432_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3370_, v_options_3369_, v___x_3431_);
if (v___x_3432_ == 0)
{
v___y_3374_ = v_a_3342_;
v___y_3375_ = v_a_3343_;
v___y_3376_ = v_a_3344_;
v___y_3377_ = v_a_3345_;
v___y_3378_ = v_a_3346_;
v___y_3379_ = v_a_3347_;
v___y_3380_ = v_a_3348_;
v___y_3381_ = v_a_3349_;
v___y_3382_ = v_a_3350_;
v___y_3383_ = v_a_3351_;
goto v___jp_3373_;
}
else
{
lean_object* v___y_3433_; uint8_t v___y_3434_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v_a_3342_, v_a_3343_, v_a_3344_, v_a_3345_, v_a_3346_, v_a_3347_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_);
v___y_3433_ = _res.v0;
v___y_3434_ = _res.v1;
}
if (v___y_3434_ == 0)
{
lean_object* v___x_3435_; lean_object* v___x_3436_; lean_object* v___x_3437_; lean_object* v___y_3438_; uint8_t v___y_3439_; 
lean_dec(v___y_3433_);
v___x_3435_ = lean_obj_once(&l_Lean_Meta_Grind_propagateMatchCondUp___closed__3, &l_Lean_Meta_Grind_propagateMatchCondUp___closed__3_once, _init_l_Lean_Meta_Grind_propagateMatchCondUp___closed__3);
lean_inc_ref(v_e_3341_);
v___x_3436_ = l_Lean_indentExpr(v_e_3341_);
v___x_3437_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3437_, 0, v___x_3435_);
lean_ctor_set(v___x_3437_, 1, v___x_3436_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v_cls_3372_, v___x_3437_, v_a_3348_, v_a_3349_, v_a_3350_, v_a_3351_);
v___y_3438_ = _res.v0;
v___y_3439_ = _res.v1;
}
if (v___y_3439_ == 0)
{
lean_dec(v___y_3438_);
v___y_3374_ = v_a_3342_;
v___y_3375_ = v_a_3343_;
v___y_3376_ = v_a_3344_;
v___y_3377_ = v_a_3345_;
v___y_3378_ = v_a_3346_;
v___y_3379_ = v_a_3347_;
v___y_3380_ = v_a_3348_;
v___y_3381_ = v_a_3349_;
v___y_3382_ = v_a_3350_;
v___y_3383_ = v_a_3351_;
goto v___jp_3373_;
}
else
{
lean_dec_ref(v_e_3341_);
struct lean_results_1 _res = {v___y_3438_, v___y_3439_};
return _res;
}
}
else
{
lean_dec_ref(v_e_3341_);
struct lean_results_1 _res = {v___y_3433_, v___y_3434_};
return _res;
}
}
}
v___jp_3353_:
{
lean_object* v___x_3354_; uint8_t v_tag_3355_; 
v___x_3354_ = lean_box(0);
v_tag_3355_ = 0;
struct lean_results_1 _res = {v___x_3354_, v_tag_3355_};
return _res;
}
v___jp_3356_:
{
lean_object* v___x_3365_; 
lean_inc_ref(v_e_3341_);
v___x_3365_ = l_Lean_Meta_mkEqTrueCore(v_e_3341_, v___y_3357_);
return l_Lean_Meta_Grind_pushEqTrue___redArg(v_e_3341_, v___x_3365_, v___y_3358_, v___y_3359_, v___y_3360_, v___y_3361_, v___y_3362_, v___y_3363_, v___y_3364_);
}
v___jp_3373_:
{
lean_object* v___y_3384_; uint8_t v___y_3385_; 
lean_inc_ref(v_e_3341_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_3341_, v___y_3374_, v___y_3378_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
v___y_3384_ = _res.v0;
v___y_3385_ = _res.v1;
}
if (v___y_3385_ == 0)
{
uint8_t v___x_3386_; 
v___x_3386_ = lean_unbox(v___y_3384_);
lean_dec(v___y_3384_);
if (v___x_3386_ == 0)
{
lean_object* v___y_3387_; uint8_t v___y_3388_; 
lean_inc_ref(v_e_3341_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied(v_e_3341_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
v___y_3387_ = _res.v0;
v___y_3388_ = _res.v1;
}
if (v___y_3388_ == 0)
{
uint8_t v___x_3389_; 
v___x_3389_ = lean_unbox(v___y_3387_);
lean_dec(v___y_3387_);
if (v___x_3389_ == 0)
{
lean_object* v___x_3390_; uint8_t v_tag_3391_; 
lean_dec_ref(v_e_3341_);
v___x_3390_ = lean_box(0);
v_tag_3391_ = 0;
struct lean_results_1 _res = {v___x_3390_, v_tag_3391_};
return _res;
}
else
{
lean_object* v___y_3392_; uint8_t v___y_3393_; 
lean_inc_ref(v_e_3341_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_mkMatchCondProof_x3f(v_e_3341_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
v___y_3392_ = _res.v0;
v___y_3393_ = _res.v1;
}
if (v___y_3393_ == 0)
{
if (lean_obj_tag(v___y_3392_) == 1)
{
lean_object* v_toCold_3394_; lean_object* v_options_3395_; uint8_t v_hasTrace_3396_; 
v_toCold_3394_ = lean_ctor_get(v___y_3382_, 0);
v_options_3395_ = lean_ctor_get(v_toCold_3394_, 2);
v_hasTrace_3396_ = lean_ctor_get_uint8(v_options_3395_, sizeof(void*)*1);
if (v_hasTrace_3396_ == 0)
{
lean_object* v_val_3397_; 
v_val_3397_ = lean_ctor_get(v___y_3392_, 0);
lean_inc(v_val_3397_);
lean_dec_ref_known(v___y_3392_, 1);
v___y_3357_ = v_val_3397_;
v___y_3358_ = v___y_3374_;
v___y_3359_ = v___y_3376_;
v___y_3360_ = v___y_3378_;
v___y_3361_ = v___y_3380_;
v___y_3362_ = v___y_3381_;
v___y_3363_ = v___y_3382_;
v___y_3364_ = v___y_3383_;
goto v___jp_3356_;
}
else
{
lean_object* v_val_3398_; lean_object* v_inheritedTraceOptions_3399_; lean_object* v___x_3400_; uint8_t v___x_3401_; 
v_val_3398_ = lean_ctor_get(v___y_3392_, 0);
lean_inc(v_val_3398_);
lean_dec_ref_known(v___y_3392_, 1);
v_inheritedTraceOptions_3399_ = lean_ctor_get(v_toCold_3394_, 11);
v___x_3400_ = lean_obj_once(&l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6, &l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6_once, _init_l___private_Init_While_0__repeatM_erased___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__1___redArg___closed__6);
v___x_3401_ = l___private_Lean_Util_Trace_0__Lean_checkTraceOption_go(v_inheritedTraceOptions_3399_, v_options_3395_, v___x_3400_);
if (v___x_3401_ == 0)
{
v___y_3357_ = v_val_3398_;
v___y_3358_ = v___y_3374_;
v___y_3359_ = v___y_3376_;
v___y_3360_ = v___y_3378_;
v___y_3361_ = v___y_3380_;
v___y_3362_ = v___y_3381_;
v___y_3363_ = v___y_3382_;
v___y_3364_ = v___y_3383_;
goto v___jp_3356_;
}
else
{
lean_object* v___y_3402_; uint8_t v___y_3403_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_updateLastTag(v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
v___y_3402_ = _res.v0;
v___y_3403_ = _res.v1;
}
if (v___y_3403_ == 0)
{
lean_object* v___x_3404_; 
lean_dec(v___y_3402_);
lean_inc(v_val_3398_);
v___x_3404_ = lean_infer_type(v_val_3398_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
if (lean_ptr_tag(v___x_3404_) == 0)
{
lean_object* v_a_3405_; lean_object* v___x_3406_; lean_object* v___y_3407_; uint8_t v___y_3408_; 
v_a_3405_ = lean_ctor_get(v___x_3404_, 0);
lean_inc(v_a_3405_);
lean_dec_ref_known(v___x_3404_, 1);
v___x_3406_ = l_Lean_MessageData_ofExpr(v_a_3405_);
{
struct lean_results_1 _res = l_Lean_addTrace___at___00__private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied_spec__0___redArg(v_cls_3372_, v___x_3406_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
v___y_3407_ = _res.v0;
v___y_3408_ = _res.v1;
}
if (v___y_3408_ == 0)
{
lean_dec(v___y_3407_);
v___y_3357_ = v_val_3398_;
v___y_3358_ = v___y_3374_;
v___y_3359_ = v___y_3376_;
v___y_3360_ = v___y_3378_;
v___y_3361_ = v___y_3380_;
v___y_3362_ = v___y_3381_;
v___y_3363_ = v___y_3382_;
v___y_3364_ = v___y_3383_;
goto v___jp_3356_;
}
else
{
lean_dec(v_val_3398_);
lean_dec_ref(v_e_3341_);
struct lean_results_1 _res = {v___y_3407_, v___y_3408_};
return _res;
}
}
else
{
lean_object* v_a_3409_; uint8_t v_tag_3410_; 
lean_dec(v_val_3398_);
lean_dec_ref(v_e_3341_);
v_a_3409_ = lean_ctor_get(v___x_3404_, 0);
lean_inc(v_a_3409_);
lean_dec_ref_known(v___x_3404_, 1);
v_tag_3410_ = 1;
struct lean_results_1 _res = {v_a_3409_, v_tag_3410_};
return _res;
}
}
else
{
lean_dec(v_val_3398_);
lean_dec_ref(v_e_3341_);
struct lean_results_1 _res = {v___y_3402_, v___y_3403_};
return _res;
}
}
}
}
else
{
lean_object* v___x_3411_; lean_object* v___x_3412_; lean_object* v___x_3413_; lean_object* v___y_3414_; uint8_t v___y_3415_; 
lean_dec(v___y_3392_);
v___x_3411_ = lean_obj_once(&l_Lean_Meta_Grind_propagateMatchCondUp___closed__1, &l_Lean_Meta_Grind_propagateMatchCondUp___closed__1_once, _init_l_Lean_Meta_Grind_propagateMatchCondUp___closed__1);
v___x_3412_ = l_Lean_indentExpr(v_e_3341_);
v___x_3413_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_3413_, 0, v___x_3411_);
lean_ctor_set(v___x_3413_, 1, v___x_3412_);
{
struct lean_results_1 _res = l_Lean_Meta_Sym_getConfig___redArg(v___y_3378_);
v___y_3414_ = _res.v0;
v___y_3415_ = _res.v1;
}
if (v___y_3415_ == 0)
{
uint8_t v_verbose_3416_; 
v_verbose_3416_ = lean_ctor_get_uint8(v___y_3414_, 0);
lean_dec(v___y_3414_);
if (v_verbose_3416_ == 0)
{
lean_dec_ref_known(v___x_3413_, 2);
goto v___jp_3353_;
}
else
{
lean_object* v___y_3417_; uint8_t v___y_3418_; 
{
struct lean_results_1 _res = l_Lean_Meta_Sym_reportIssue(v___x_3413_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
v___y_3417_ = _res.v0;
v___y_3418_ = _res.v1;
}
if (v___y_3418_ == 0)
{
lean_dec(v___y_3417_);
goto v___jp_3353_;
}
else
{
struct lean_results_1 _res = {v___y_3417_, v___y_3418_};
return _res;
}
}
}
else
{
uint8_t v_tag_3419_; 
lean_dec_ref_known(v___x_3413_, 2);
v_tag_3419_ = 1;
struct lean_results_1 _res = {v___y_3414_, v_tag_3419_};
return _res;
}
}
}
else
{
uint8_t v_tag_3420_; 
lean_dec_ref(v_e_3341_);
v_tag_3420_ = 1;
struct lean_results_1 _res = {v___y_3392_, v_tag_3420_};
return _res;
}
}
}
else
{
uint8_t v_tag_3421_; 
lean_dec_ref(v_e_3341_);
v_tag_3421_ = 1;
struct lean_results_1 _res = {v___y_3387_, v_tag_3421_};
return _res;
}
}
else
{
lean_object* v___y_3422_; uint8_t v___y_3423_; 
lean_inc_ref(v_e_3341_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied(v_e_3341_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
v___y_3422_ = _res.v0;
v___y_3423_ = _res.v1;
}
if (v___y_3423_ == 0)
{
uint8_t v___x_3424_; 
v___x_3424_ = lean_unbox(v___y_3422_);
lean_dec(v___y_3422_);
if (v___x_3424_ == 0)
{
return l_Lean_Meta_Grind_tryToProveFalse(v_e_3341_, v___y_3374_, v___y_3375_, v___y_3376_, v___y_3377_, v___y_3378_, v___y_3379_, v___y_3380_, v___y_3381_, v___y_3382_, v___y_3383_);
}
else
{
lean_object* v___x_3427_; uint8_t v_tag_3428_; 
lean_dec_ref(v_e_3341_);
v___x_3427_ = lean_box(0);
v_tag_3428_ = 0;
struct lean_results_1 _res = {v___x_3427_, v_tag_3428_};
return _res;
}
}
else
{
uint8_t v_tag_3429_; 
lean_dec_ref(v_e_3341_);
v_tag_3429_ = 1;
struct lean_results_1 _res = {v___y_3422_, v_tag_3429_};
return _res;
}
}
}
else
{
uint8_t v_tag_3430_; 
lean_dec_ref(v_e_3341_);
v_tag_3430_ = 1;
struct lean_results_1 _res = {v___y_3384_, v_tag_3430_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateMatchCondUp___boxed(lean_object* v_e_3440_, lean_object* v_a_3441_, lean_object* v_a_3442_, lean_object* v_a_3443_, lean_object* v_a_3444_, lean_object* v_a_3445_, lean_object* v_a_3446_, lean_object* v_a_3447_, lean_object* v_a_3448_, lean_object* v_a_3449_, lean_object* v_a_3450_, lean_object* v_a_3451_){
_start:
{
lean_object* v_res_3452_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateMatchCondUp(v_e_3440_, v_a_3441_, v_a_3442_, v_a_3443_, v_a_3444_, v_a_3445_, v_a_3446_, v_a_3447_, v_a_3448_, v_a_3449_, v_a_3450_);
v_res_3452_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3452_, 0, _res.v0);
}
lean_dec(v_a_3450_);
lean_dec_ref(v_a_3449_);
lean_dec(v_a_3448_);
lean_dec_ref(v_a_3447_);
lean_dec(v_a_3446_);
lean_dec_ref(v_a_3445_);
lean_dec(v_a_3444_);
lean_dec_ref(v_a_3443_);
lean_dec(v_a_3442_);
lean_dec(v_a_3441_);
return v_res_3452_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondUp___regBuiltin_Lean_Meta_Grind_propagateMatchCondUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_1804808425____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3454_; lean_object* v___x_3455_; 
v___x_3454_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4));
v___x_3455_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateMatchCondUp___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinUpwardPropagator(v___x_3454_, v___x_3455_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondUp___regBuiltin_Lean_Meta_Grind_propagateMatchCondUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_1804808425____hygCtx___hyg_9____boxed(lean_object* v_a_3458_){
_start:
{
lean_object* v_res_3459_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondUp___regBuiltin_Lean_Meta_Grind_propagateMatchCondUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_1804808425____hygCtx___hyg_9_();
v_res_3459_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3459_, 0, _res.v0);
}
return v_res_3459_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_Grind_propagateMatchCondDown(lean_object* v_e_3460_, lean_object* v_a_3461_, lean_object* v_a_3462_, lean_object* v_a_3463_, lean_object* v_a_3464_, lean_object* v_a_3465_, lean_object* v_a_3466_, lean_object* v_a_3467_, lean_object* v_a_3468_, lean_object* v_a_3469_, lean_object* v_a_3470_){
_start:
{
lean_object* v___y_3472_; uint8_t v___y_3473_; 
lean_inc_ref(v_e_3460_);
{
struct lean_results_1 _res = l_Lean_Meta_Grind_isEqTrue___redArg(v_e_3460_, v_a_3461_, v_a_3465_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_);
v___y_3472_ = _res.v0;
v___y_3473_ = _res.v1;
}
if (v___y_3473_ == 0)
{
uint8_t v___x_3474_; 
v___x_3474_ = lean_unbox(v___y_3472_);
lean_dec(v___y_3472_);
if (v___x_3474_ == 0)
{
lean_object* v___x_3475_; uint8_t v_tag_3476_; 
lean_dec_ref(v_e_3460_);
v___x_3475_ = lean_box(0);
v_tag_3476_ = 0;
struct lean_results_1 _res = {v___x_3475_, v_tag_3476_};
return _res;
}
else
{
lean_object* v___y_3477_; uint8_t v___y_3478_; 
lean_inc_ref(v_e_3460_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_isSatisfied(v_e_3460_, v_a_3461_, v_a_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_);
v___y_3477_ = _res.v0;
v___y_3478_ = _res.v1;
}
if (v___y_3478_ == 0)
{
uint8_t v___x_3479_; 
v___x_3479_ = lean_unbox(v___y_3477_);
lean_dec(v___y_3477_);
if (v___x_3479_ == 0)
{
return l_Lean_Meta_Grind_tryToProveFalse(v_e_3460_, v_a_3461_, v_a_3462_, v_a_3463_, v_a_3464_, v_a_3465_, v_a_3466_, v_a_3467_, v_a_3468_, v_a_3469_, v_a_3470_);
}
else
{
lean_object* v___x_3482_; uint8_t v_tag_3483_; 
lean_dec_ref(v_e_3460_);
v___x_3482_ = lean_box(0);
v_tag_3483_ = 0;
struct lean_results_1 _res = {v___x_3482_, v_tag_3483_};
return _res;
}
}
else
{
uint8_t v_tag_3484_; 
lean_dec_ref(v_e_3460_);
v_tag_3484_ = 1;
struct lean_results_1 _res = {v___y_3477_, v_tag_3484_};
return _res;
}
}
}
else
{
uint8_t v_tag_3485_; 
lean_dec_ref(v_e_3460_);
v_tag_3485_ = 1;
struct lean_results_1 _res = {v___y_3472_, v_tag_3485_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_Grind_propagateMatchCondDown___boxed(lean_object* v_e_3486_, lean_object* v_a_3487_, lean_object* v_a_3488_, lean_object* v_a_3489_, lean_object* v_a_3490_, lean_object* v_a_3491_, lean_object* v_a_3492_, lean_object* v_a_3493_, lean_object* v_a_3494_, lean_object* v_a_3495_, lean_object* v_a_3496_, lean_object* v_a_3497_){
_start:
{
lean_object* v_res_3498_; 
{
struct lean_results_1 _res = l_Lean_Meta_Grind_propagateMatchCondDown(v_e_3486_, v_a_3487_, v_a_3488_, v_a_3489_, v_a_3490_, v_a_3491_, v_a_3492_, v_a_3493_, v_a_3494_, v_a_3495_, v_a_3496_);
v_res_3498_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3498_, 0, _res.v0);
}
lean_dec(v_a_3496_);
lean_dec_ref(v_a_3495_);
lean_dec(v_a_3494_);
lean_dec_ref(v_a_3493_);
lean_dec(v_a_3492_);
lean_dec_ref(v_a_3491_);
lean_dec(v_a_3490_);
lean_dec_ref(v_a_3489_);
lean_dec(v_a_3488_);
lean_dec(v_a_3487_);
return v_res_3498_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondDown___regBuiltin_Lean_Meta_Grind_propagateMatchCondDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_2992396906____hygCtx___hyg_9_(){
_start:
{
lean_object* v___x_3500_; lean_object* v___x_3501_; 
v___x_3500_ = ((lean_object*)(l_Lean_Meta_Grind_collectMatchCondLhssAndAbstract___closed__4));
v___x_3501_ = lean_alloc_closure((void*)(l_Lean_Meta_Grind_propagateMatchCondDown___boxed), 12, 0);
return l_Lean_Meta_Grind_registerBuiltinDownwardPropagator(v___x_3500_, v___x_3501_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondDown___regBuiltin_Lean_Meta_Grind_propagateMatchCondDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_2992396906____hygCtx___hyg_9____boxed(lean_object* v_a_3504_){
_start:
{
lean_object* v_res_3505_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondDown___regBuiltin_Lean_Meta_Grind_propagateMatchCondDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_2992396906____hygCtx___hyg_9_();
v_res_3505_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_3505_, 0, _res.v0);
}
return v_res_3505_;
}
}
lean_object* runtime_initialize_Init_Grind(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_ProveEq(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Meta_Tactic_Grind_MatchCond(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_ProveEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondUp___regBuiltin_Lean_Meta_Grind_propagateMatchCondUp_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_1804808425____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Meta_Tactic_Grind_MatchCond_0__Lean_Meta_Grind_propagateMatchCondDown___regBuiltin_Lean_Meta_Grind_propagateMatchCondDown_declare__1_00___x40_Lean_Meta_Tactic_Grind_MatchCond_2992396906____hygCtx___hyg_9____boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Meta_Tactic_Grind_MatchCond(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init_Grind(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Contradiction(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_ProveEq(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Meta_Tactic_Grind_MatchCond(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init_Grind(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Contradiction(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_ProveEq(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Grind_PropagatorAttr(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Grind_MatchCond(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Meta_Tactic_Grind_MatchCond(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Meta_Tactic_Grind_MatchCond(builtin);
}
#ifdef __cplusplus
}
#endif
