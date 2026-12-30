// Lean compiler output
// Module: Lean.Elab.Tactic.Rewrites
// Imports: public import Lean.Elab.Tactic.Location public import Lean.Meta.Tactic.Replace public import Lean.Meta.Tactic.Rewrites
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
lean_object* l_Lean_stringToMessageData(lean_object*);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Tactic_saveState___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Expr_fvar___override(lean_object*);
struct lean_results_1 l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMCtxImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_mkOptionalNode(lean_object*);
lean_object* l_Lean_Elab_Tactic_expandOptLocation(lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_withLocation(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
struct lean_results_1 l_Lean_reportOutOfHeartbeats(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_getMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_FVarId_findDecl_x3f___redArg(lean_object*, lean_object*);
uint8_t l_Lean_LocalDecl_isImplementationDetail(lean_object*);
struct lean_results_1 l_Lean_FVarId_getType___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Rewrites_localHypotheses(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Rewrites_findRewrites(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_List_get_x3fInternal___redArg(lean_object*, lean_object*);
lean_object* l_Lean_mkFVar(lean_object*);
struct lean_results_1 l_Lean_Meta_mkEqMP(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replace(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_replaceMainGoal___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_List_isEmpty___redArg(lean_object*);
struct lean_results_1 l_Lean_FVarId_getUserName___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofName(lean_object*);
struct lean_results_1 l_Lean_MVarId_getType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_MVarId_replaceTargetEq(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Tactic_evalTactic(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Rewrites_RewriteResult_addSuggestion(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Syntax_getId(lean_object*);
size_t lean_usize_add(size_t, size_t);
lean_object* lean_array_get_size(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
size_t lean_usize_of_nat(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_Rewrites_createModuleTreeRef(lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_NameSet_empty;
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
uint8_t l_Lean_Syntax_isNone(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Tactic_tacticElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 43, .m_capacity = 43, .m_length = 42, .m_data = "Failed to find a rewrite for some location"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__0___closed__0 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__0___closed__0_value;
static lean_once_cell_t l_Lean_Elab_Rewrites_evalExact___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Rewrites_evalExact___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg___lam__0(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__2___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "rewrites"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__2___closed__0 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__2___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___lam__2___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__2___closed__0_value),LEAN_SCALAR_PTR_LITERAL(61, 174, 121, 91, 16, 171, 72, 14)}};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__2___closed__1 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__2___closed__1_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__2___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 60, .m_capacity = 60, .m_length = 59, .m_data = "Could not find any lemmas which can rewrite the hypothesis "};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__2___closed__2 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__2___closed__2_value;
static lean_once_cell_t l_Lean_Elab_Rewrites_evalExact___lam__2___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Rewrites_evalExact___lam__2___closed__3;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact___lam__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___lam__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_Rewrites_evalExact_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_Rewrites_evalExact_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = "tacticTry_"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__0 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__0_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "try"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__1 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__1_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticSeq"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__2 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__2_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "tacticSeq1Indented"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__3 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__3_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__4 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__4_value;
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__4_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__5 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__5_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "tacticRfl"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__6 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__6_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__7 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__7_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___lam__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 53, .m_capacity = 53, .m_length = 52, .m_data = "Could not find any lemmas which can rewrite the goal"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__8 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Rewrites_evalExact___lam__3___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact___lam__3(lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___boxed(lean_object**);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__7(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__7___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__10(uint8_t, uint8_t, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__8(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "group"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(206, 113, 20, 57, 188, 177, 187, 30)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___closed__1_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__0 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__0_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__1 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__1_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__2 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__2_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "rewrites\?"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__3 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__4_value_aux_0),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__4_value_aux_1),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__4_value_aux_2),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__3_value),LEAN_SCALAR_PTR_LITERAL(79, 182, 174, 62, 133, 253, 245, 70)}};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__4 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__4_value;
static const lean_closure_object l_Lean_Elab_Rewrites_evalExact___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Elab_Rewrites_evalExact___lam__0___boxed, .m_arity = 10, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__5 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__5_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "findRewrites"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__6 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__6_value;
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__6_value),LEAN_SCALAR_PTR_LITERAL(252, 187, 157, 192, 16, 26, 228, 233)}};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__7 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__7_value;
static const lean_array_object l_Lean_Elab_Rewrites_evalExact___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__8 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__8_value;
static const lean_string_object l_Lean_Elab_Rewrites_evalExact___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "rewrites_forbidden"};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__9 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__10_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__10_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__10_value_aux_0),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__10_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__10_value_aux_1),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__2_value),LEAN_SCALAR_PTR_LITERAL(166, 58, 35, 182, 187, 130, 147, 254)}};
static const lean_ctor_object l_Lean_Elab_Rewrites_evalExact___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__10_value_aux_2),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__9_value),LEAN_SCALAR_PTR_LITERAL(183, 172, 63, 220, 170, 172, 94, 32)}};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__10 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__10_value;
static const lean_array_object l_Lean_Elab_Rewrites_evalExact___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Lean_Elab_Rewrites_evalExact___closed__11 = (const lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Rewrites"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "evalExact"};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Rewrites_evalExact___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3_value_aux_0),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3_value_aux_1),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__1_value),LEAN_SCALAR_PTR_LITERAL(77, 208, 246, 230, 136, 19, 52, 73)}};
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3_value_aux_2),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 168, 146, 156, 30, 84, 49, 93)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(29) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(67) << 1) | 1)),((lean_object*)(((size_t)(70) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__1 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__1_value),((lean_object*)(((size_t)(70) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__2 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(29) << 1) | 1)),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__3 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(29) << 1) | 1)),((lean_object*)(((size_t)(13) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__4 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__3_value),((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__4_value),((lean_object*)(((size_t)(13) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__5 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__2_value),((lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__6 = (const lean_object*)&l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___boxed(lean_object*);
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; lean_object* v___x_3_; 
v___x_1_ = lean_box(0);
v___x_2_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_3_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_3_, 0, v___x_2_);
lean_ctor_set(v___x_3_, 1, v___x_1_);
return v___x_3_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg(){
_start:
{
lean_object* v___x_5_; uint8_t v_tag_6_; 
v___x_5_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg___closed__0);
v_tag_6_ = 1;
struct lean_results_1 _res = {v___x_5_, v_tag_6_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg___boxed(lean_object* v___y_7_){
_start:
{
lean_object* v_res_8_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg();
v_res_8_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_8_, 0, _res.v0);
}
return v_res_8_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1(lean_object* v_00_u03b1_9_, lean_object* v___y_10_, lean_object* v___y_11_, lean_object* v___y_12_, lean_object* v___y_13_, lean_object* v___y_14_, lean_object* v___y_15_, lean_object* v___y_16_, lean_object* v___y_17_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___boxed(lean_object* v_00_u03b1_21_, lean_object* v___y_22_, lean_object* v___y_23_, lean_object* v___y_24_, lean_object* v___y_25_, lean_object* v___y_26_, lean_object* v___y_27_, lean_object* v___y_28_, lean_object* v___y_29_, lean_object* v___y_30_){
_start:
{
lean_object* v_res_31_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1(v_00_u03b1_21_, v___y_22_, v___y_23_, v___y_24_, v___y_25_, v___y_26_, v___y_27_, v___y_28_, v___y_29_);
v_res_31_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_31_, 0, _res.v0);
}
lean_dec(v___y_29_);
lean_dec_ref(v___y_28_);
lean_dec(v___y_27_);
lean_dec_ref(v___y_26_);
lean_dec(v___y_25_);
lean_dec_ref(v___y_24_);
lean_dec(v___y_23_);
lean_dec_ref(v___y_22_);
return v_res_31_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___redArg(lean_object* v_e_32_, lean_object* v___y_33_){
_start:
{
uint8_t v___x_35_; 
v___x_35_ = l_Lean_Expr_hasMVar(v_e_32_);
if (v___x_35_ == 0)
{
uint8_t v_tag_36_; 
v_tag_36_ = 0;
struct lean_results_1 _res = {v_e_32_, v_tag_36_};
return _res;
}
else
{
lean_object* v___x_37_; lean_object* v_mctx_38_; lean_object* v___x_39_; lean_object* v_fst_40_; lean_object* v_snd_41_; lean_object* v___x_42_; lean_object* v_cache_43_; lean_object* v_zetaDeltaFVarIds_44_; lean_object* v_postponed_45_; lean_object* v_diag_46_; lean_object* v___x_48_; uint8_t v_isShared_49_; uint8_t v_isSharedCheck_55_; 
v___x_37_ = lean_st_ref_get(v___y_33_);
v_mctx_38_ = lean_ctor_get(v___x_37_, 0);
lean_inc_ref(v_mctx_38_);
lean_dec(v___x_37_);
v___x_39_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_32_, v_mctx_38_);
v_fst_40_ = lean_ctor_get(v___x_39_, 0);
lean_inc(v_fst_40_);
v_snd_41_ = lean_ctor_get(v___x_39_, 1);
lean_inc(v_snd_41_);
lean_dec_ref(v___x_39_);
v___x_42_ = lean_st_ref_take(v___y_33_);
v_cache_43_ = lean_ctor_get(v___x_42_, 1);
v_zetaDeltaFVarIds_44_ = lean_ctor_get(v___x_42_, 2);
v_postponed_45_ = lean_ctor_get(v___x_42_, 3);
v_diag_46_ = lean_ctor_get(v___x_42_, 4);
v_isSharedCheck_55_ = !lean_is_exclusive(v___x_42_);
if (v_isSharedCheck_55_ == 0)
{
lean_object* v_unused_56_; 
v_unused_56_ = lean_ctor_get(v___x_42_, 0);
lean_dec(v_unused_56_);
v___x_48_ = v___x_42_;
v_isShared_49_ = v_isSharedCheck_55_;
goto v_resetjp_47_;
}
else
{
lean_inc(v_diag_46_);
lean_inc(v_postponed_45_);
lean_inc(v_zetaDeltaFVarIds_44_);
lean_inc(v_cache_43_);
lean_dec(v___x_42_);
v___x_48_ = lean_box(0);
v_isShared_49_ = v_isSharedCheck_55_;
goto v_resetjp_47_;
}
v_resetjp_47_:
{
lean_object* v___x_51_; 
if (v_isShared_49_ == 0)
{
lean_ctor_set(v___x_48_, 0, v_snd_41_);
v___x_51_ = v___x_48_;
goto v_reusejp_50_;
}
else
{
lean_object* v_reuseFailAlloc_54_; 
v_reuseFailAlloc_54_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_54_, 0, v_snd_41_);
lean_ctor_set(v_reuseFailAlloc_54_, 1, v_cache_43_);
lean_ctor_set(v_reuseFailAlloc_54_, 2, v_zetaDeltaFVarIds_44_);
lean_ctor_set(v_reuseFailAlloc_54_, 3, v_postponed_45_);
lean_ctor_set(v_reuseFailAlloc_54_, 4, v_diag_46_);
v___x_51_ = v_reuseFailAlloc_54_;
goto v_reusejp_50_;
}
v_reusejp_50_:
{
lean_object* v___x_52_; uint8_t v_tag_53_; 
v___x_52_ = lean_st_ref_put(v___y_33_, v___x_51_);
v_tag_53_ = 0;
struct lean_results_1 _res = {v_fst_40_, v_tag_53_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___redArg___boxed(lean_object* v_e_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v_res_60_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___redArg(v_e_57_, v___y_58_);
v_res_60_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_60_, 0, _res.v0);
}
lean_dec(v___y_58_);
return v_res_60_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2(lean_object* v_e_61_, lean_object* v___y_62_, lean_object* v___y_63_, lean_object* v___y_64_, lean_object* v___y_65_, lean_object* v___y_66_, lean_object* v___y_67_, lean_object* v___y_68_, lean_object* v___y_69_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___redArg(v_e_61_, v___y_67_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___boxed(lean_object* v_e_73_, lean_object* v___y_74_, lean_object* v___y_75_, lean_object* v___y_76_, lean_object* v___y_77_, lean_object* v___y_78_, lean_object* v___y_79_, lean_object* v___y_80_, lean_object* v___y_81_, lean_object* v___y_82_){
_start:
{
lean_object* v_res_83_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2(v_e_73_, v___y_74_, v___y_75_, v___y_76_, v___y_77_, v___y_78_, v___y_79_, v___y_80_, v___y_81_);
v_res_83_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_83_, 0, _res.v0);
}
lean_dec(v___y_81_);
lean_dec_ref(v___y_80_);
lean_dec(v___y_79_);
lean_dec_ref(v___y_78_);
lean_dec(v___y_77_);
lean_dec_ref(v___y_76_);
lean_dec(v___y_75_);
lean_dec_ref(v___y_74_);
return v_res_83_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg___lam__0(lean_object* v_x_84_, lean_object* v___y_85_, lean_object* v___y_86_, lean_object* v___y_87_, lean_object* v___y_88_, lean_object* v___y_89_, lean_object* v___y_90_, lean_object* v___y_91_, lean_object* v___y_92_){
_start:
{
lean_object* v___x_94_; 
lean_inc(v___y_88_);
lean_inc_ref(v___y_87_);
lean_inc(v___y_86_);
lean_inc_ref(v___y_85_);
v___x_94_ = lean_apply_9(v_x_84_, v___y_85_, v___y_86_, v___y_87_, v___y_88_, v___y_89_, v___y_90_, v___y_91_, v___y_92_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_94_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_94_);
lean_dec_ref(v___x_94_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg___lam__0___boxed(lean_object* v_x_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_, lean_object* v___y_100_, lean_object* v___y_101_, lean_object* v___y_102_, lean_object* v___y_103_, lean_object* v___y_104_){
_start:
{
lean_object* v_res_105_; 
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg___lam__0(v_x_95_, v___y_96_, v___y_97_, v___y_98_, v___y_99_, v___y_100_, v___y_101_, v___y_102_, v___y_103_);
v_res_105_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_105_, 0, _res.v0);
}
lean_dec(v___y_99_);
lean_dec_ref(v___y_98_);
lean_dec(v___y_97_);
lean_dec_ref(v___y_96_);
return v_res_105_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg(lean_object* v_mctx_106_, lean_object* v_x_107_, lean_object* v___y_108_, lean_object* v___y_109_, lean_object* v___y_110_, lean_object* v___y_111_, lean_object* v___y_112_, lean_object* v___y_113_, lean_object* v___y_114_, lean_object* v___y_115_){
_start:
{
lean_object* v___f_117_; lean_object* v___y_118_; uint8_t v___y_119_; 
lean_inc(v___y_111_);
lean_inc_ref(v___y_110_);
lean_inc(v___y_109_);
lean_inc_ref(v___y_108_);
v___f_117_ = lean_alloc_closure((void*)(l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg___lam__0___boxed), 10, 5);
lean_closure_set(v___f_117_, 0, v_x_107_);
lean_closure_set(v___f_117_, 1, v___y_108_);
lean_closure_set(v___f_117_, 2, v___y_109_);
lean_closure_set(v___f_117_, 3, v___y_110_);
lean_closure_set(v___f_117_, 4, v___y_111_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMCtxImp(lean_box(0), v_mctx_106_, v___f_117_, v___y_112_, v___y_113_, v___y_114_, v___y_115_);
v___y_118_ = _res.v0;
v___y_119_ = _res.v1;
}
if (v___y_119_ == 0)
{
struct lean_results_1 _res = {v___y_118_, v___y_119_};
return _res;
}
else
{
uint8_t v_tag_120_; 
v_tag_120_ = 1;
struct lean_results_1 _res = {v___y_118_, v_tag_120_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg___boxed(lean_object* v_mctx_121_, lean_object* v_x_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_, lean_object* v___y_127_, lean_object* v___y_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_){
_start:
{
lean_object* v_res_132_; 
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg(v_mctx_121_, v_x_122_, v___y_123_, v___y_124_, v___y_125_, v___y_126_, v___y_127_, v___y_128_, v___y_129_, v___y_130_);
v_res_132_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_132_, 0, _res.v0);
}
lean_dec(v___y_130_);
lean_dec_ref(v___y_129_);
lean_dec(v___y_128_);
lean_dec_ref(v___y_127_);
lean_dec(v___y_126_);
lean_dec_ref(v___y_125_);
lean_dec(v___y_124_);
lean_dec_ref(v___y_123_);
return v_res_132_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4(lean_object* v_00_u03b1_133_, lean_object* v_mctx_134_, lean_object* v_x_135_, lean_object* v___y_136_, lean_object* v___y_137_, lean_object* v___y_138_, lean_object* v___y_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_){
_start:
{
return l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg(v_mctx_134_, v_x_135_, v___y_136_, v___y_137_, v___y_138_, v___y_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___boxed(lean_object* v_00_u03b1_147_, lean_object* v_mctx_148_, lean_object* v_x_149_, lean_object* v___y_150_, lean_object* v___y_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_, lean_object* v___y_156_, lean_object* v___y_157_, lean_object* v___y_158_){
_start:
{
lean_object* v_res_159_; 
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4(v_00_u03b1_147_, v_mctx_148_, v_x_149_, v___y_150_, v___y_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_, v___y_156_, v___y_157_);
v_res_159_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_159_, 0, _res.v0);
}
lean_dec(v___y_157_);
lean_dec_ref(v___y_156_);
lean_dec(v___y_155_);
lean_dec_ref(v___y_154_);
lean_dec(v___y_153_);
lean_dec_ref(v___y_152_);
lean_dec(v___y_151_);
lean_dec_ref(v___y_150_);
return v_res_159_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___redArg(lean_object* v_mvarId_160_, lean_object* v_x_161_, lean_object* v___y_162_, lean_object* v___y_163_, lean_object* v___y_164_, lean_object* v___y_165_){
_start:
{
lean_object* v___y_167_; uint8_t v___y_168_; 
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_withMVarContextImp(lean_box(0), v_mvarId_160_, v_x_161_, v___y_162_, v___y_163_, v___y_164_, v___y_165_);
v___y_167_ = _res.v0;
v___y_168_ = _res.v1;
}
if (v___y_168_ == 0)
{
uint8_t v_tag_169_; 
v_tag_169_ = 0;
struct lean_results_1 _res = {v___y_167_, v_tag_169_};
return _res;
}
else
{
uint8_t v_tag_170_; 
v_tag_170_ = 1;
struct lean_results_1 _res = {v___y_167_, v_tag_170_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___redArg___boxed(lean_object* v_mvarId_171_, lean_object* v_x_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_, lean_object* v___y_176_, lean_object* v___y_177_){
_start:
{
lean_object* v_res_178_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___redArg(v_mvarId_171_, v_x_172_, v___y_173_, v___y_174_, v___y_175_, v___y_176_);
v_res_178_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_178_, 0, _res.v0);
}
lean_dec(v___y_176_);
lean_dec_ref(v___y_175_);
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
return v_res_178_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6(lean_object* v_00_u03b1_179_, lean_object* v_mvarId_180_, lean_object* v_x_181_, lean_object* v___y_182_, lean_object* v___y_183_, lean_object* v___y_184_, lean_object* v___y_185_){
_start:
{
return l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___redArg(v_mvarId_180_, v_x_181_, v___y_182_, v___y_183_, v___y_184_, v___y_185_);
}
}
LEAN_EXPORT lean_object* l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___boxed(lean_object* v_00_u03b1_189_, lean_object* v_mvarId_190_, lean_object* v_x_191_, lean_object* v___y_192_, lean_object* v___y_193_, lean_object* v___y_194_, lean_object* v___y_195_, lean_object* v___y_196_){
_start:
{
lean_object* v_res_197_; 
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6(v_00_u03b1_189_, v_mvarId_190_, v_x_191_, v___y_192_, v___y_193_, v___y_194_, v___y_195_);
v_res_197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_197_, 0, _res.v0);
}
lean_dec(v___y_195_);
lean_dec_ref(v___y_194_);
lean_dec(v___y_193_);
lean_dec_ref(v___y_192_);
return v_res_197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0_spec__0(lean_object* v_msgData_198_, lean_object* v___y_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_){
_start:
{
lean_object* v___x_204_; lean_object* v_env_205_; uint8_t v___x_206_; lean_object* v_env_207_; lean_object* v___x_208_; lean_object* v_toCold_209_; lean_object* v_mctx_210_; lean_object* v_lctx_211_; lean_object* v_options_212_; lean_object* v___x_213_; lean_object* v___x_214_; uint8_t v_tag_215_; 
v___x_204_ = lean_st_ref_get(v___y_202_);
v_env_205_ = lean_ctor_get(v___x_204_, 0);
lean_inc_ref(v_env_205_);
lean_dec(v___x_204_);
v___x_206_ = 0;
v_env_207_ = l_Lean_Environment_setRecordingDeps(v_env_205_, v___x_206_);
v___x_208_ = lean_st_ref_get(v___y_200_);
v_toCold_209_ = lean_ctor_get(v___y_201_, 0);
v_mctx_210_ = lean_ctor_get(v___x_208_, 0);
lean_inc_ref(v_mctx_210_);
lean_dec(v___x_208_);
v_lctx_211_ = lean_ctor_get(v___y_199_, 2);
v_options_212_ = lean_ctor_get(v_toCold_209_, 2);
lean_inc_ref(v_options_212_);
lean_inc_ref(v_lctx_211_);
v___x_213_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_213_, 0, v_env_207_);
lean_ctor_set(v___x_213_, 1, v_mctx_210_);
lean_ctor_set(v___x_213_, 2, v_lctx_211_);
lean_ctor_set(v___x_213_, 3, v_options_212_);
v___x_214_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_214_, 0, v___x_213_);
lean_ctor_set(v___x_214_, 1, v_msgData_198_);
v_tag_215_ = 0;
struct lean_results_1 _res = {v___x_214_, v_tag_215_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0_spec__0___boxed(lean_object* v_msgData_216_, lean_object* v___y_217_, lean_object* v___y_218_, lean_object* v___y_219_, lean_object* v___y_220_, lean_object* v___y_221_){
_start:
{
lean_object* v_res_222_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0_spec__0(v_msgData_216_, v___y_217_, v___y_218_, v___y_219_, v___y_220_);
v_res_222_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_222_, 0, _res.v0);
}
lean_dec(v___y_220_);
lean_dec_ref(v___y_219_);
lean_dec(v___y_218_);
lean_dec_ref(v___y_217_);
return v_res_222_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg(lean_object* v_msg_223_, lean_object* v___y_224_, lean_object* v___y_225_, lean_object* v___y_226_, lean_object* v___y_227_){
_start:
{
lean_object* v_ref_229_; lean_object* v___y_230_; uint8_t v___y_231_; lean_object* v___x_232_; uint8_t v_tag_233_; 
v_ref_229_ = lean_ctor_get(v___y_226_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0_spec__0(v_msg_223_, v___y_224_, v___y_225_, v___y_226_, v___y_227_);
v___y_230_ = _res.v0;
v___y_231_ = _res.v1;
}
lean_inc(v_ref_229_);
v___x_232_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_232_, 0, v_ref_229_);
lean_ctor_set(v___x_232_, 1, v___y_230_);
v_tag_233_ = 1;
struct lean_results_1 _res = {v___x_232_, v_tag_233_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg___boxed(lean_object* v_msg_234_, lean_object* v___y_235_, lean_object* v___y_236_, lean_object* v___y_237_, lean_object* v___y_238_, lean_object* v___y_239_){
_start:
{
lean_object* v_res_240_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg(v_msg_234_, v___y_235_, v___y_236_, v___y_237_, v___y_238_);
v_res_240_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_240_, 0, _res.v0);
}
lean_dec(v___y_238_);
lean_dec_ref(v___y_237_);
lean_dec(v___y_236_);
lean_dec_ref(v___y_235_);
return v_res_240_;
}
}
static lean_object* _init_l_Lean_Elab_Rewrites_evalExact___lam__0___closed__1(void){
_start:
{
lean_object* v___x_242_; lean_object* v___x_243_; 
v___x_242_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__0___closed__0));
v___x_243_ = l_Lean_stringToMessageData(v___x_242_);
return v___x_243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact___lam__0(lean_object* v_x_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_, lean_object* v___y_249_, lean_object* v___y_250_, lean_object* v___y_251_, lean_object* v___y_252_){
_start:
{
lean_object* v___x_254_; 
v___x_254_ = lean_obj_once(&l_Lean_Elab_Rewrites_evalExact___lam__0___closed__1, &l_Lean_Elab_Rewrites_evalExact___lam__0___closed__1_once, _init_l_Lean_Elab_Rewrites_evalExact___lam__0___closed__1);
return l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg(v___x_254_, v___y_249_, v___y_250_, v___y_251_, v___y_252_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___lam__0___boxed(lean_object* v_x_257_, lean_object* v___y_258_, lean_object* v___y_259_, lean_object* v___y_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_, lean_object* v___y_265_, lean_object* v___y_266_){
_start:
{
lean_object* v_res_267_; 
{
struct lean_results_1 _res = l_Lean_Elab_Rewrites_evalExact___lam__0(v_x_257_, v___y_258_, v___y_259_, v___y_260_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, v___y_265_);
v_res_267_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_267_, 0, _res.v0);
}
lean_dec(v___y_265_);
lean_dec_ref(v___y_264_);
lean_dec(v___y_263_);
lean_dec_ref(v___y_262_);
lean_dec(v___y_261_);
lean_dec_ref(v___y_260_);
lean_dec(v___y_259_);
lean_dec_ref(v___y_258_);
lean_dec(v_x_257_);
return v_res_267_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact___lam__1(lean_object* v_eqProof_268_, lean_object* v___x_269_, lean_object* v_eNew_270_, lean_object* v_a_271_, lean_object* v_f_272_, lean_object* v___y_273_, lean_object* v___y_274_, lean_object* v___y_275_, lean_object* v___y_276_){
_start:
{
lean_object* v___y_278_; uint8_t v___y_279_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkEqMP(v_eqProof_268_, v___x_269_, v___y_273_, v___y_274_, v___y_275_, v___y_276_);
v___y_278_ = _res.v0;
v___y_279_ = _res.v1;
}
if (v___y_279_ == 0)
{
lean_object* v___x_280_; lean_object* v___x_281_; 
v___x_280_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_280_, 0, v_eNew_270_);
v___x_281_ = lean_box(0);
return l_Lean_MVarId_replace(v_a_271_, v_f_272_, v___y_278_, v___x_280_, v___x_281_, v___y_273_, v___y_274_, v___y_275_, v___y_276_);
}
else
{
uint8_t v_tag_284_; 
lean_dec(v_f_272_);
lean_dec(v_a_271_);
lean_dec_ref(v_eNew_270_);
v_tag_284_ = 1;
struct lean_results_1 _res = {v___y_278_, v_tag_284_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___lam__1___boxed(lean_object* v_eqProof_285_, lean_object* v___x_286_, lean_object* v_eNew_287_, lean_object* v_a_288_, lean_object* v_f_289_, lean_object* v___y_290_, lean_object* v___y_291_, lean_object* v___y_292_, lean_object* v___y_293_, lean_object* v___y_294_){
_start:
{
lean_object* v_res_295_; 
{
struct lean_results_1 _res = l_Lean_Elab_Rewrites_evalExact___lam__1(v_eqProof_285_, v___x_286_, v_eNew_287_, v_a_288_, v_f_289_, v___y_290_, v___y_291_, v___y_292_, v___y_293_);
v_res_295_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_295_, 0, _res.v0);
}
lean_dec(v___y_293_);
lean_dec_ref(v___y_292_);
lean_dec(v___y_291_);
lean_dec_ref(v___y_290_);
return v_res_295_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg___lam__0(lean_object* v_result_296_, lean_object* v_expr_297_, uint8_t v_symm_298_, lean_object* v_f_299_, lean_object* v_tk_300_, lean_object* v___y_301_, lean_object* v___y_302_, lean_object* v___y_303_, lean_object* v___y_304_, lean_object* v___y_305_, lean_object* v___y_306_, lean_object* v___y_307_, lean_object* v___y_308_){
_start:
{
lean_object* v_ref_310_; lean_object* v___y_311_; uint8_t v___y_312_; 
v_ref_310_ = lean_ctor_get(v___y_307_, 2);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_302_, v___y_304_, v___y_306_, v___y_308_);
v___y_311_ = _res.v0;
v___y_312_ = _res.v1;
}
if (v___y_312_ == 0)
{
lean_object* v_eNew_313_; lean_object* v___x_314_; lean_object* v___x_315_; lean_object* v___x_316_; lean_object* v___x_317_; lean_object* v___x_318_; lean_object* v___x_319_; lean_object* v___x_320_; lean_object* v___x_321_; lean_object* v___x_322_; 
v_eNew_313_ = lean_ctor_get(v_result_296_, 0);
v___x_314_ = lean_box(v_symm_298_);
v___x_315_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_315_, 0, v_expr_297_);
lean_ctor_set(v___x_315_, 1, v___x_314_);
v___x_316_ = lean_box(0);
v___x_317_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_317_, 0, v___x_315_);
lean_ctor_set(v___x_317_, 1, v___x_316_);
lean_inc_ref(v_eNew_313_);
v___x_318_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_318_, 0, v_eNew_313_);
v___x_319_ = l_Lean_Expr_fvar___override(v_f_299_);
v___x_320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_320_, 0, v___x_319_);
lean_inc(v_ref_310_);
v___x_321_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_321_, 0, v_ref_310_);
v___x_322_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_322_, 0, v___y_311_);
return l_Lean_Meta_Tactic_TryThis_addRewriteSuggestion(v_tk_300_, v___x_317_, v___x_318_, v___x_320_, v___x_321_, v___x_322_, v___y_301_, v___y_302_, v___y_303_, v___y_304_, v___y_305_, v___y_306_, v___y_307_, v___y_308_);
}
else
{
uint8_t v_tag_325_; 
lean_dec(v_tk_300_);
lean_dec(v_f_299_);
lean_dec_ref(v_expr_297_);
v_tag_325_ = 1;
struct lean_results_1 _res = {v___y_311_, v_tag_325_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg___lam__0___boxed(lean_object* v_result_326_, lean_object* v_expr_327_, lean_object* v_symm_328_, lean_object* v_f_329_, lean_object* v_tk_330_, lean_object* v___y_331_, lean_object* v___y_332_, lean_object* v___y_333_, lean_object* v___y_334_, lean_object* v___y_335_, lean_object* v___y_336_, lean_object* v___y_337_, lean_object* v___y_338_, lean_object* v___y_339_){
_start:
{
uint8_t v_symm_boxed_340_; lean_object* v_res_341_; 
v_symm_boxed_340_ = lean_unbox(v_symm_328_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg___lam__0(v_result_326_, v_expr_327_, v_symm_boxed_340_, v_f_329_, v_tk_330_, v___y_331_, v___y_332_, v___y_333_, v___y_334_, v___y_335_, v___y_336_, v___y_337_, v___y_338_);
v_res_341_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_341_, 0, _res.v0);
}
lean_dec(v___y_338_);
lean_dec_ref(v___y_337_);
lean_dec(v___y_336_);
lean_dec_ref(v___y_335_);
lean_dec(v___y_334_);
lean_dec_ref(v___y_333_);
lean_dec(v___y_332_);
lean_dec_ref(v___y_331_);
lean_dec_ref(v_result_326_);
return v_res_341_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg(lean_object* v_f_342_, lean_object* v_tk_343_, lean_object* v_as_x27_344_, lean_object* v_b_345_, lean_object* v___y_346_, lean_object* v___y_347_, lean_object* v___y_348_, lean_object* v___y_349_, lean_object* v___y_350_, lean_object* v___y_351_, lean_object* v___y_352_, lean_object* v___y_353_){
_start:
{
if (!lean_is_scalar(v_as_x27_344_))
{
lean_object* v_head_356_; lean_object* v_tail_357_; lean_object* v_expr_358_; uint8_t v_symm_359_; lean_object* v_result_360_; lean_object* v_mctx_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___f_364_; lean_object* v___y_365_; uint8_t v___y_366_; 
v_head_356_ = lean_ctor_get(v_as_x27_344_, 0);
v_tail_357_ = lean_ctor_get(v_as_x27_344_, 1);
v_expr_358_ = lean_ctor_get(v_head_356_, 0);
v_symm_359_ = lean_ctor_get_uint8(v_head_356_, sizeof(void*)*4);
v_result_360_ = lean_ctor_get(v_head_356_, 2);
v_mctx_361_ = lean_ctor_get(v_head_356_, 3);
v___x_362_ = lean_box(0);
v___x_363_ = lean_box(v_symm_359_);
lean_inc(v_tk_343_);
lean_inc(v_f_342_);
lean_inc_ref(v_expr_358_);
lean_inc_ref(v_result_360_);
v___f_364_ = lean_alloc_closure((void*)(l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg___lam__0___boxed), 14, 5);
lean_closure_set(v___f_364_, 0, v_result_360_);
lean_closure_set(v___f_364_, 1, v_expr_358_);
lean_closure_set(v___f_364_, 2, v___x_363_);
lean_closure_set(v___f_364_, 3, v_f_342_);
lean_closure_set(v___f_364_, 4, v_tk_343_);
lean_inc_ref(v_mctx_361_);
{
struct lean_results_1 _res = l_Lean_Meta_withMCtx___at___00Lean_Elab_Rewrites_evalExact_spec__4___redArg(v_mctx_361_, v___f_364_, v___y_346_, v___y_347_, v___y_348_, v___y_349_, v___y_350_, v___y_351_, v___y_352_, v___y_353_);
v___y_365_ = _res.v0;
v___y_366_ = _res.v1;
}
if (v___y_366_ == 0)
{
lean_dec(v___y_365_);
v_as_x27_344_ = v_tail_357_;
v_b_345_ = v___x_362_;
goto _start;
}
else
{
lean_dec(v_tk_343_);
lean_dec(v_f_342_);
struct lean_results_1 _res = {v___y_365_, v___y_366_};
return _res;
}
}
else
{
uint8_t v_tag_355_; 
lean_dec(v_tk_343_);
lean_dec(v_f_342_);
v_tag_355_ = 0;
struct lean_results_1 _res = {v_b_345_, v_tag_355_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg___boxed(lean_object* v_f_369_, lean_object* v_tk_370_, lean_object* v_as_x27_371_, lean_object* v_b_372_, lean_object* v___y_373_, lean_object* v___y_374_, lean_object* v___y_375_, lean_object* v___y_376_, lean_object* v___y_377_, lean_object* v___y_378_, lean_object* v___y_379_, lean_object* v___y_380_, lean_object* v___y_381_){
_start:
{
lean_object* v_res_382_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg(v_f_369_, v_tk_370_, v_as_x27_371_, v_b_372_, v___y_373_, v___y_374_, v___y_375_, v___y_376_, v___y_377_, v___y_378_, v___y_379_, v___y_380_);
v_res_382_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_382_, 0, _res.v0);
}
lean_dec(v___y_380_);
lean_dec_ref(v___y_379_);
lean_dec(v___y_378_);
lean_dec_ref(v___y_377_);
lean_dec(v___y_376_);
lean_dec_ref(v___y_375_);
lean_dec(v___y_374_);
lean_dec_ref(v___y_373_);
lean_dec(v_as_x27_371_);
return v_res_382_;
}
}
static lean_object* _init_l_Lean_Elab_Rewrites_evalExact___lam__2___closed__3(void){
_start:
{
lean_object* v___x_387_; lean_object* v___x_388_; 
v___x_387_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__2___closed__2));
v___x_388_ = l_Lean_stringToMessageData(v___x_387_);
return v___x_388_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact___lam__2(lean_object* v_a_389_, lean_object* v_a_390_, lean_object* v___y_391_, lean_object* v_tk_392_, lean_object* v___x_393_, lean_object* v___x_394_, lean_object* v_f_395_, lean_object* v___y_396_, lean_object* v___y_397_, lean_object* v___y_398_, lean_object* v___y_399_, lean_object* v___y_400_, lean_object* v___y_401_, lean_object* v___y_402_, lean_object* v___y_403_){
_start:
{
lean_object* v___y_405_; uint8_t v___y_406_; 
{
struct lean_results_1 _res = l_Lean_FVarId_findDecl_x3f___redArg(v_f_395_, v___y_400_);
v___y_405_ = _res.v0;
v___y_406_ = _res.v1;
}
if (v___y_406_ == 0)
{
if (lean_obj_tag(v___y_405_) == 1)
{
lean_object* v_val_407_; uint8_t v___x_408_; 
v_val_407_ = lean_ctor_get(v___y_405_, 0);
lean_inc(v_val_407_);
lean_dec_ref_known(v___y_405_, 1);
v___x_408_ = l_Lean_LocalDecl_isImplementationDetail(v_val_407_);
lean_dec(v_val_407_);
if (v___x_408_ == 0)
{
lean_object* v___y_409_; uint8_t v___y_410_; 
lean_inc(v_f_395_);
{
struct lean_results_1 _res = l_Lean_FVarId_getType___redArg(v_f_395_, v___y_400_, v___y_402_, v___y_403_);
v___y_409_ = _res.v0;
v___y_410_ = _res.v1;
}
if (v___y_410_ == 0)
{
lean_object* v___y_411_; uint8_t v___y_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___y_415_; uint8_t v___y_416_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___redArg(v___y_409_, v___y_401_);
v___y_411_ = _res.v0;
v___y_412_ = _res.v1;
}
v___x_413_ = lean_box(0);
lean_inc(v_f_395_);
v___x_414_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_414_, 0, v_f_395_);
lean_ctor_set(v___x_414_, 1, v___x_413_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_localHypotheses(v___x_414_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
v___y_415_ = _res.v0;
v___y_416_ = _res.v1;
}
lean_dec_ref_known(v___x_414_, 2);
if (v___y_416_ == 0)
{
uint8_t v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___y_420_; uint8_t v___y_421_; 
v___x_417_ = 2;
v___x_418_ = lean_unsigned_to_nat(20u);
v___x_419_ = lean_unsigned_to_nat(10u);
lean_inc(v_a_390_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_findRewrites(v___y_415_, v_a_389_, v_a_390_, v___y_411_, v___y_391_, v___x_417_, v___x_408_, v___x_418_, v___x_419_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
v___y_420_ = _res.v0;
v___y_421_ = _res.v1;
}
if (v___y_421_ == 0)
{
lean_object* v___y_423_; lean_object* v___y_424_; lean_object* v___y_425_; lean_object* v___y_426_; lean_object* v___y_427_; lean_object* v___y_428_; lean_object* v___y_429_; lean_object* v___y_430_; lean_object* v___x_465_; lean_object* v___y_466_; uint8_t v___y_467_; 
v___x_465_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__2___closed__1));
{
struct lean_results_1 _res = l_Lean_reportOutOfHeartbeats(v___x_465_, v_tk_392_, v___x_394_, v___y_402_, v___y_403_);
v___y_466_ = _res.v0;
v___y_467_ = _res.v1;
}
if (v___y_467_ == 0)
{
uint8_t v___x_468_; 
lean_dec(v___y_466_);
v___x_468_ = l_List_isEmpty___redArg(v___y_420_);
if (v___x_468_ == 0)
{
v___y_423_ = v___y_396_;
v___y_424_ = v___y_397_;
v___y_425_ = v___y_398_;
v___y_426_ = v___y_399_;
v___y_427_ = v___y_400_;
v___y_428_ = v___y_401_;
v___y_429_ = v___y_402_;
v___y_430_ = v___y_403_;
goto v___jp_422_;
}
else
{
lean_object* v___y_469_; uint8_t v___y_470_; 
lean_dec(v___y_420_);
lean_dec(v___x_393_);
lean_dec(v_tk_392_);
lean_dec(v_a_390_);
{
struct lean_results_1 _res = l_Lean_FVarId_getUserName___redArg(v_f_395_, v___y_400_, v___y_402_, v___y_403_);
v___y_469_ = _res.v0;
v___y_470_ = _res.v1;
}
if (v___y_470_ == 0)
{
lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; 
v___x_471_ = lean_obj_once(&l_Lean_Elab_Rewrites_evalExact___lam__2___closed__3, &l_Lean_Elab_Rewrites_evalExact___lam__2___closed__3_once, _init_l_Lean_Elab_Rewrites_evalExact___lam__2___closed__3);
v___x_472_ = l_Lean_MessageData_ofName(v___y_469_);
v___x_473_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_473_, 0, v___x_471_);
lean_ctor_set(v___x_473_, 1, v___x_472_);
return l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg(v___x_473_, v___y_400_, v___y_401_, v___y_402_, v___y_403_);
}
else
{
uint8_t v_tag_476_; 
v_tag_476_ = 1;
struct lean_results_1 _res = {v___y_469_, v_tag_476_};
return _res;
}
}
}
else
{
lean_dec(v___y_420_);
lean_dec(v_f_395_);
lean_dec(v___x_393_);
lean_dec(v_tk_392_);
lean_dec(v_a_390_);
struct lean_results_1 _res = {v___y_466_, v___y_467_};
return _res;
}
v___jp_422_:
{
lean_object* v___x_431_; lean_object* v___y_432_; uint8_t v___y_433_; 
v___x_431_ = lean_box(0);
lean_inc(v_f_395_);
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg(v_f_395_, v_tk_392_, v___y_420_, v___x_431_, v___y_423_, v___y_424_, v___y_425_, v___y_426_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_432_ = _res.v0;
v___y_433_ = _res.v1;
}
if (v___y_433_ == 0)
{
lean_object* v___x_434_; 
lean_dec(v___y_432_);
v___x_434_ = l_List_get_x3fInternal___redArg(v___y_420_, v___x_393_);
lean_dec(v___y_420_);
if (lean_obj_tag(v___x_434_) == 1)
{
lean_object* v_val_435_; lean_object* v_result_436_; lean_object* v_mctx_437_; lean_object* v___x_438_; lean_object* v_cache_439_; lean_object* v_zetaDeltaFVarIds_440_; lean_object* v_postponed_441_; lean_object* v_diag_442_; lean_object* v___x_444_; uint8_t v_isShared_445_; uint8_t v_isSharedCheck_462_; 
v_val_435_ = lean_ctor_get(v___x_434_, 0);
lean_inc(v_val_435_);
lean_dec_ref_known(v___x_434_, 1);
v_result_436_ = lean_ctor_get(v_val_435_, 2);
lean_inc_ref(v_result_436_);
v_mctx_437_ = lean_ctor_get(v_val_435_, 3);
lean_inc_ref(v_mctx_437_);
lean_dec(v_val_435_);
v___x_438_ = lean_st_ref_take(v___y_428_);
v_cache_439_ = lean_ctor_get(v___x_438_, 1);
v_zetaDeltaFVarIds_440_ = lean_ctor_get(v___x_438_, 2);
v_postponed_441_ = lean_ctor_get(v___x_438_, 3);
v_diag_442_ = lean_ctor_get(v___x_438_, 4);
v_isSharedCheck_462_ = !lean_is_exclusive(v___x_438_);
if (v_isSharedCheck_462_ == 0)
{
lean_object* v_unused_463_; 
v_unused_463_ = lean_ctor_get(v___x_438_, 0);
lean_dec(v_unused_463_);
v___x_444_ = v___x_438_;
v_isShared_445_ = v_isSharedCheck_462_;
goto v_resetjp_443_;
}
else
{
lean_inc(v_diag_442_);
lean_inc(v_postponed_441_);
lean_inc(v_zetaDeltaFVarIds_440_);
lean_inc(v_cache_439_);
lean_dec(v___x_438_);
v___x_444_ = lean_box(0);
v_isShared_445_ = v_isSharedCheck_462_;
goto v_resetjp_443_;
}
v_resetjp_443_:
{
lean_object* v___x_447_; 
if (v_isShared_445_ == 0)
{
lean_ctor_set(v___x_444_, 0, v_mctx_437_);
v___x_447_ = v___x_444_;
goto v_reusejp_446_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v_mctx_437_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v_cache_439_);
lean_ctor_set(v_reuseFailAlloc_461_, 2, v_zetaDeltaFVarIds_440_);
lean_ctor_set(v_reuseFailAlloc_461_, 3, v_postponed_441_);
lean_ctor_set(v_reuseFailAlloc_461_, 4, v_diag_442_);
v___x_447_ = v_reuseFailAlloc_461_;
goto v_reusejp_446_;
}
v_reusejp_446_:
{
lean_object* v___x_448_; lean_object* v_eNew_449_; lean_object* v_eqProof_450_; lean_object* v_mvarIds_451_; lean_object* v___x_452_; lean_object* v___f_453_; lean_object* v___y_454_; uint8_t v___y_455_; 
v___x_448_ = lean_st_ref_put(v___y_428_, v___x_447_);
v_eNew_449_ = lean_ctor_get(v_result_436_, 0);
lean_inc_ref(v_eNew_449_);
v_eqProof_450_ = lean_ctor_get(v_result_436_, 1);
lean_inc_ref(v_eqProof_450_);
v_mvarIds_451_ = lean_ctor_get(v_result_436_, 2);
lean_inc(v_mvarIds_451_);
lean_dec_ref(v_result_436_);
lean_inc(v_f_395_);
v___x_452_ = l_Lean_mkFVar(v_f_395_);
lean_inc(v_a_390_);
v___f_453_ = lean_alloc_closure((void*)(l_Lean_Elab_Rewrites_evalExact___lam__1___boxed), 10, 5);
lean_closure_set(v___f_453_, 0, v_eqProof_450_);
lean_closure_set(v___f_453_, 1, v___x_452_);
lean_closure_set(v___f_453_, 2, v_eNew_449_);
lean_closure_set(v___f_453_, 3, v_a_390_);
lean_closure_set(v___f_453_, 4, v_f_395_);
{
struct lean_results_1 _res = l_Lean_MVarId_withContext___at___00Lean_Elab_Rewrites_evalExact_spec__6___redArg(v_a_390_, v___f_453_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
v___y_454_ = _res.v0;
v___y_455_ = _res.v1;
}
if (v___y_455_ == 0)
{
lean_object* v_mvarId_456_; lean_object* v___x_457_; 
v_mvarId_456_ = lean_ctor_get(v___y_454_, 1);
lean_inc(v_mvarId_456_);
lean_dec(v___y_454_);
v___x_457_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_457_, 0, v_mvarId_456_);
lean_ctor_set(v___x_457_, 1, v_mvarIds_451_);
return l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_457_, v___y_424_, v___y_427_, v___y_428_, v___y_429_, v___y_430_);
}
else
{
uint8_t v_tag_460_; 
lean_dec(v_mvarIds_451_);
v_tag_460_ = 1;
struct lean_results_1 _res = {v___y_454_, v_tag_460_};
return _res;
}
}
}
}
else
{
uint8_t v_tag_464_; 
lean_dec(v___x_434_);
lean_dec(v_f_395_);
lean_dec(v_a_390_);
v_tag_464_ = 0;
struct lean_results_1 _res = {v___x_431_, v_tag_464_};
return _res;
}
}
else
{
lean_dec(v___y_420_);
lean_dec(v_f_395_);
lean_dec(v___x_393_);
lean_dec(v_a_390_);
struct lean_results_1 _res = {v___y_432_, v___y_433_};
return _res;
}
}
}
else
{
uint8_t v_tag_477_; 
lean_dec(v_f_395_);
lean_dec(v___x_393_);
lean_dec(v_tk_392_);
lean_dec(v_a_390_);
v_tag_477_ = 1;
struct lean_results_1 _res = {v___y_420_, v_tag_477_};
return _res;
}
}
else
{
uint8_t v_tag_478_; 
lean_dec(v___y_411_);
lean_dec(v_f_395_);
lean_dec(v___x_393_);
lean_dec(v_tk_392_);
lean_dec(v_a_390_);
lean_dec(v_a_389_);
v_tag_478_ = 1;
struct lean_results_1 _res = {v___y_415_, v_tag_478_};
return _res;
}
}
else
{
uint8_t v_tag_479_; 
lean_dec(v_f_395_);
lean_dec(v___x_393_);
lean_dec(v_tk_392_);
lean_dec(v_a_390_);
lean_dec(v_a_389_);
v_tag_479_ = 1;
struct lean_results_1 _res = {v___y_409_, v_tag_479_};
return _res;
}
}
else
{
lean_object* v___x_480_; uint8_t v_tag_481_; 
lean_dec(v_f_395_);
lean_dec(v___x_393_);
lean_dec(v_tk_392_);
lean_dec(v_a_390_);
lean_dec(v_a_389_);
v___x_480_ = lean_box(0);
v_tag_481_ = 0;
struct lean_results_1 _res = {v___x_480_, v_tag_481_};
return _res;
}
}
else
{
lean_object* v___x_482_; uint8_t v_tag_483_; 
lean_dec(v___y_405_);
lean_dec(v_f_395_);
lean_dec(v___x_393_);
lean_dec(v_tk_392_);
lean_dec(v_a_390_);
lean_dec(v_a_389_);
v___x_482_ = lean_box(0);
v_tag_483_ = 0;
struct lean_results_1 _res = {v___x_482_, v_tag_483_};
return _res;
}
}
else
{
uint8_t v_tag_484_; 
lean_dec(v_f_395_);
lean_dec(v___x_393_);
lean_dec(v_tk_392_);
lean_dec(v_a_390_);
lean_dec(v_a_389_);
v_tag_484_ = 1;
struct lean_results_1 _res = {v___y_405_, v_tag_484_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___lam__2___boxed(lean_object* v_a_485_, lean_object* v_a_486_, lean_object* v___y_487_, lean_object* v_tk_488_, lean_object* v___x_489_, lean_object* v___x_490_, lean_object* v_f_491_, lean_object* v___y_492_, lean_object* v___y_493_, lean_object* v___y_494_, lean_object* v___y_495_, lean_object* v___y_496_, lean_object* v___y_497_, lean_object* v___y_498_, lean_object* v___y_499_, lean_object* v___y_500_){
_start:
{
lean_object* v_res_501_; 
{
struct lean_results_1 _res = l_Lean_Elab_Rewrites_evalExact___lam__2(v_a_485_, v_a_486_, v___y_487_, v_tk_488_, v___x_489_, v___x_490_, v_f_491_, v___y_492_, v___y_493_, v___y_494_, v___y_495_, v___y_496_, v___y_497_, v___y_498_, v___y_499_);
v_res_501_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_501_, 0, _res.v0);
}
lean_dec(v___y_499_);
lean_dec_ref(v___y_498_);
lean_dec(v___y_497_);
lean_dec_ref(v___y_496_);
lean_dec(v___y_495_);
lean_dec_ref(v___y_494_);
lean_dec(v___y_493_);
lean_dec_ref(v___y_492_);
lean_dec(v___x_490_);
lean_dec(v___y_487_);
return v_res_501_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forM___at___00Lean_Elab_Rewrites_evalExact_spec__3(lean_object* v_state_502_, lean_object* v_tk_503_, lean_object* v_as_504_, lean_object* v___y_505_, lean_object* v___y_506_, lean_object* v___y_507_, lean_object* v___y_508_, lean_object* v___y_509_, lean_object* v___y_510_, lean_object* v___y_511_, lean_object* v___y_512_){
_start:
{
if (!lean_is_scalar(v_as_504_))
{
lean_object* v_head_516_; lean_object* v_tail_517_; lean_object* v___x_518_; lean_object* v___y_519_; uint8_t v___y_520_; 
v_head_516_ = lean_ctor_get(v_as_504_, 0);
lean_inc(v_head_516_);
v_tail_517_ = lean_ctor_get(v_as_504_, 1);
lean_inc(v_tail_517_);
lean_dec_ref_known(v_as_504_, 2);
lean_inc_ref(v_state_502_);
v___x_518_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_518_, 0, v_state_502_);
lean_inc(v_tk_503_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_RewriteResult_addSuggestion(v_tk_503_, v_head_516_, v___x_518_, v___y_505_, v___y_506_, v___y_507_, v___y_508_, v___y_509_, v___y_510_, v___y_511_, v___y_512_);
v___y_519_ = _res.v0;
v___y_520_ = _res.v1;
}
if (v___y_520_ == 0)
{
lean_dec(v___y_519_);
v_as_504_ = v_tail_517_;
goto _start;
}
else
{
lean_dec(v_tail_517_);
lean_dec(v_tk_503_);
lean_dec_ref(v_state_502_);
struct lean_results_1 _res = {v___y_519_, v___y_520_};
return _res;
}
}
else
{
lean_object* v___x_514_; uint8_t v_tag_515_; 
lean_dec(v_tk_503_);
lean_dec_ref(v_state_502_);
v___x_514_ = lean_box(0);
v_tag_515_ = 0;
struct lean_results_1 _res = {v___x_514_, v_tag_515_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_List_forM___at___00Lean_Elab_Rewrites_evalExact_spec__3___boxed(lean_object* v_state_523_, lean_object* v_tk_524_, lean_object* v_as_525_, lean_object* v___y_526_, lean_object* v___y_527_, lean_object* v___y_528_, lean_object* v___y_529_, lean_object* v___y_530_, lean_object* v___y_531_, lean_object* v___y_532_, lean_object* v___y_533_, lean_object* v___y_534_){
_start:
{
lean_object* v_res_535_; 
{
struct lean_results_1 _res = l_List_forM___at___00Lean_Elab_Rewrites_evalExact_spec__3(v_state_523_, v_tk_524_, v_as_525_, v___y_526_, v___y_527_, v___y_528_, v___y_529_, v___y_530_, v___y_531_, v___y_532_, v___y_533_);
v_res_535_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_535_, 0, _res.v0);
}
lean_dec(v___y_533_);
lean_dec_ref(v___y_532_);
lean_dec(v___y_531_);
lean_dec_ref(v___y_530_);
lean_dec(v___y_529_);
lean_dec_ref(v___y_528_);
lean_dec(v___y_527_);
lean_dec_ref(v___y_526_);
return v_res_535_;
}
}
static lean_object* _init_l_Lean_Elab_Rewrites_evalExact___lam__3___closed__9(void){
_start:
{
lean_object* v___x_546_; lean_object* v___x_547_; 
v___x_546_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__3___closed__8));
v___x_547_ = l_Lean_stringToMessageData(v___x_546_);
return v___x_547_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact___lam__3(lean_object* v_a_548_, lean_object* v_a_549_, lean_object* v___y_550_, uint8_t v___x_551_, lean_object* v___x_552_, lean_object* v___x_553_, lean_object* v___x_554_, lean_object* v___x_555_, lean_object* v_tk_556_, lean_object* v___x_557_, lean_object* v___y_558_, lean_object* v___y_559_, lean_object* v___y_560_, lean_object* v___y_561_, lean_object* v___y_562_, lean_object* v___y_563_, lean_object* v___y_564_, lean_object* v___y_565_){
_start:
{
lean_object* v___y_567_; uint8_t v___y_568_; 
lean_inc(v_a_548_);
{
struct lean_results_1 _res = l_Lean_MVarId_getType(v_a_548_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
v___y_567_ = _res.v0;
v___y_568_ = _res.v1;
}
if (v___y_568_ == 0)
{
lean_object* v___y_569_; uint8_t v___y_570_; lean_object* v___x_571_; lean_object* v___y_572_; uint8_t v___y_573_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Rewrites_evalExact_spec__2___redArg(v___y_567_, v___y_563_);
v___y_569_ = _res.v0;
v___y_570_ = _res.v1;
}
v___x_571_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_localHypotheses(v___x_571_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
v___y_572_ = _res.v0;
v___y_573_ = _res.v1;
}
if (v___y_573_ == 0)
{
uint8_t v___x_574_; lean_object* v___x_575_; lean_object* v___x_576_; lean_object* v___y_577_; uint8_t v___y_578_; 
v___x_574_ = 2;
v___x_575_ = lean_unsigned_to_nat(20u);
v___x_576_ = lean_unsigned_to_nat(10u);
lean_inc(v_a_548_);
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_findRewrites(v___y_572_, v_a_549_, v_a_548_, v___y_569_, v___y_550_, v___x_574_, v___x_551_, v___x_575_, v___x_576_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
v___y_577_ = _res.v0;
v___y_578_ = _res.v1;
}
if (v___y_578_ == 0)
{
lean_object* v___y_580_; lean_object* v___y_581_; lean_object* v___y_582_; lean_object* v___y_583_; lean_object* v___y_584_; lean_object* v___y_585_; lean_object* v___y_586_; lean_object* v___y_587_; lean_object* v___x_648_; lean_object* v___y_649_; uint8_t v___y_650_; 
v___x_648_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__2___closed__1));
{
struct lean_results_1 _res = l_Lean_reportOutOfHeartbeats(v___x_648_, v_tk_556_, v___x_557_, v___y_564_, v___y_565_);
v___y_649_ = _res.v0;
v___y_650_ = _res.v1;
}
if (v___y_650_ == 0)
{
uint8_t v___x_651_; 
lean_dec(v___y_649_);
v___x_651_ = l_List_isEmpty___redArg(v___y_577_);
if (v___x_651_ == 0)
{
v___y_580_ = v___y_558_;
v___y_581_ = v___y_559_;
v___y_582_ = v___y_560_;
v___y_583_ = v___y_561_;
v___y_584_ = v___y_562_;
v___y_585_ = v___y_563_;
v___y_586_ = v___y_564_;
v___y_587_ = v___y_565_;
goto v___jp_579_;
}
else
{
lean_object* v___x_652_; 
lean_dec(v___y_577_);
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_a_548_);
v___x_652_ = lean_obj_once(&l_Lean_Elab_Rewrites_evalExact___lam__3___closed__9, &l_Lean_Elab_Rewrites_evalExact___lam__3___closed__9_once, _init_l_Lean_Elab_Rewrites_evalExact___lam__3___closed__9);
return l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg(v___x_652_, v___y_562_, v___y_563_, v___y_564_, v___y_565_);
}
}
else
{
lean_dec(v___y_577_);
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_a_548_);
struct lean_results_1 _res = {v___y_649_, v___y_650_};
return _res;
}
v___jp_579_:
{
lean_object* v___y_588_; uint8_t v___y_589_; 
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_581_, v___y_583_, v___y_585_, v___y_587_);
v___y_588_ = _res.v0;
v___y_589_ = _res.v1;
}
if (v___y_589_ == 0)
{
lean_object* v___x_590_; 
v___x_590_ = l_List_get_x3fInternal___redArg(v___y_577_, v___x_552_);
if (lean_obj_tag(v___x_590_) == 1)
{
lean_object* v_val_591_; lean_object* v_result_592_; lean_object* v_mctx_593_; lean_object* v___x_594_; lean_object* v_cache_595_; lean_object* v_zetaDeltaFVarIds_596_; lean_object* v_postponed_597_; lean_object* v_diag_598_; lean_object* v___x_600_; uint8_t v_isShared_601_; uint8_t v_isSharedCheck_643_; 
lean_dec(v___y_588_);
v_val_591_ = lean_ctor_get(v___x_590_, 0);
lean_inc(v_val_591_);
lean_dec_ref_known(v___x_590_, 1);
v_result_592_ = lean_ctor_get(v_val_591_, 2);
lean_inc_ref(v_result_592_);
v_mctx_593_ = lean_ctor_get(v_val_591_, 3);
lean_inc_ref(v_mctx_593_);
lean_dec(v_val_591_);
v___x_594_ = lean_st_ref_take(v___y_585_);
v_cache_595_ = lean_ctor_get(v___x_594_, 1);
v_zetaDeltaFVarIds_596_ = lean_ctor_get(v___x_594_, 2);
v_postponed_597_ = lean_ctor_get(v___x_594_, 3);
v_diag_598_ = lean_ctor_get(v___x_594_, 4);
v_isSharedCheck_643_ = !lean_is_exclusive(v___x_594_);
if (v_isSharedCheck_643_ == 0)
{
lean_object* v_unused_644_; 
v_unused_644_ = lean_ctor_get(v___x_594_, 0);
lean_dec(v_unused_644_);
v___x_600_ = v___x_594_;
v_isShared_601_ = v_isSharedCheck_643_;
goto v_resetjp_599_;
}
else
{
lean_inc(v_diag_598_);
lean_inc(v_postponed_597_);
lean_inc(v_zetaDeltaFVarIds_596_);
lean_inc(v_cache_595_);
lean_dec(v___x_594_);
v___x_600_ = lean_box(0);
v_isShared_601_ = v_isSharedCheck_643_;
goto v_resetjp_599_;
}
v_resetjp_599_:
{
lean_object* v___x_603_; 
if (v_isShared_601_ == 0)
{
lean_ctor_set(v___x_600_, 0, v_mctx_593_);
v___x_603_ = v___x_600_;
goto v_reusejp_602_;
}
else
{
lean_object* v_reuseFailAlloc_642_; 
v_reuseFailAlloc_642_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_642_, 0, v_mctx_593_);
lean_ctor_set(v_reuseFailAlloc_642_, 1, v_cache_595_);
lean_ctor_set(v_reuseFailAlloc_642_, 2, v_zetaDeltaFVarIds_596_);
lean_ctor_set(v_reuseFailAlloc_642_, 3, v_postponed_597_);
lean_ctor_set(v_reuseFailAlloc_642_, 4, v_diag_598_);
v___x_603_ = v_reuseFailAlloc_642_;
goto v_reusejp_602_;
}
v_reusejp_602_:
{
lean_object* v___x_604_; lean_object* v___y_605_; uint8_t v___y_606_; 
v___x_604_ = lean_st_ref_put(v___y_585_, v___x_603_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_saveState___redArg(v___y_581_, v___y_583_, v___y_585_, v___y_587_);
v___y_605_ = _res.v0;
v___y_606_ = _res.v1;
}
if (v___y_606_ == 0)
{
lean_object* v_eNew_607_; lean_object* v_eqProof_608_; lean_object* v_mvarIds_609_; lean_object* v___y_610_; uint8_t v___y_611_; 
v_eNew_607_ = lean_ctor_get(v_result_592_, 0);
lean_inc_ref(v_eNew_607_);
v_eqProof_608_ = lean_ctor_get(v_result_592_, 1);
lean_inc_ref(v_eqProof_608_);
v_mvarIds_609_ = lean_ctor_get(v_result_592_, 2);
lean_inc(v_mvarIds_609_);
lean_dec_ref(v_result_592_);
{
struct lean_results_1 _res = l_Lean_MVarId_replaceTargetEq(v_a_548_, v_eNew_607_, v_eqProof_608_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_610_ = _res.v0;
v___y_611_ = _res.v1;
}
if (v___y_611_ == 0)
{
lean_object* v___x_612_; lean_object* v___y_613_; uint8_t v___y_614_; 
v___x_612_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_612_, 0, v___y_610_);
lean_ctor_set(v___x_612_, 1, v_mvarIds_609_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_replaceMainGoal___redArg(v___x_612_, v___y_581_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_613_ = _res.v0;
v___y_614_ = _res.v1;
}
if (v___y_614_ == 0)
{
lean_object* v_ref_615_; uint8_t v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; lean_object* v___x_627_; lean_object* v___x_628_; lean_object* v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; lean_object* v___x_632_; lean_object* v___x_633_; lean_object* v___x_634_; lean_object* v___x_635_; lean_object* v___y_636_; uint8_t v___y_637_; 
lean_dec(v___y_613_);
v_ref_615_ = lean_ctor_get(v___y_586_, 2);
v___x_616_ = 0;
v___x_617_ = l_Lean_SourceInfo_fromRef(v_ref_615_, v___x_616_);
v___x_618_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__3___closed__0));
lean_inc_ref_n(v___x_555_, 3);
lean_inc_ref_n(v___x_554_, 3);
lean_inc_ref_n(v___x_553_, 3);
v___x_619_ = l_Lean_Name_mkStr4(v___x_553_, v___x_554_, v___x_555_, v___x_618_);
v___x_620_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__3___closed__1));
lean_inc_n(v___x_617_, 6);
v___x_621_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_621_, 0, v___x_617_);
lean_ctor_set(v___x_621_, 1, v___x_620_);
v___x_622_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__3___closed__2));
v___x_623_ = l_Lean_Name_mkStr4(v___x_553_, v___x_554_, v___x_555_, v___x_622_);
v___x_624_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__3___closed__3));
v___x_625_ = l_Lean_Name_mkStr4(v___x_553_, v___x_554_, v___x_555_, v___x_624_);
v___x_626_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__3___closed__5));
v___x_627_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__3___closed__6));
v___x_628_ = l_Lean_Name_mkStr4(v___x_553_, v___x_554_, v___x_555_, v___x_627_);
v___x_629_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___lam__3___closed__7));
v___x_630_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_630_, 0, v___x_617_);
lean_ctor_set(v___x_630_, 1, v___x_629_);
v___x_631_ = l_Lean_Syntax_node1(v___x_617_, v___x_628_, v___x_630_);
v___x_632_ = l_Lean_Syntax_node1(v___x_617_, v___x_626_, v___x_631_);
v___x_633_ = l_Lean_Syntax_node1(v___x_617_, v___x_625_, v___x_632_);
v___x_634_ = l_Lean_Syntax_node1(v___x_617_, v___x_623_, v___x_633_);
v___x_635_ = l_Lean_Syntax_node2(v___x_617_, v___x_619_, v___x_621_, v___x_634_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_evalTactic(v___x_635_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
v___y_636_ = _res.v0;
v___y_637_ = _res.v1;
}
if (v___y_637_ == 0)
{
lean_dec(v___y_636_);
return l_List_forM___at___00Lean_Elab_Rewrites_evalExact_spec__3(v___y_605_, v_tk_556_, v___y_577_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
}
else
{
lean_dec(v___y_605_);
lean_dec(v___y_577_);
lean_dec(v_tk_556_);
struct lean_results_1 _res = {v___y_636_, v___y_637_};
return _res;
}
}
else
{
lean_dec(v___y_605_);
lean_dec(v___y_577_);
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
struct lean_results_1 _res = {v___y_613_, v___y_614_};
return _res;
}
}
else
{
uint8_t v_tag_640_; 
lean_dec(v_mvarIds_609_);
lean_dec(v___y_605_);
lean_dec(v___y_577_);
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
v_tag_640_ = 1;
struct lean_results_1 _res = {v___y_610_, v_tag_640_};
return _res;
}
}
else
{
uint8_t v_tag_641_; 
lean_dec_ref(v_result_592_);
lean_dec(v___y_577_);
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
lean_dec(v_a_548_);
v_tag_641_ = 1;
struct lean_results_1 _res = {v___y_605_, v_tag_641_};
return _res;
}
}
}
}
else
{
lean_dec(v___x_590_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
lean_dec(v_a_548_);
return l_List_forM___at___00Lean_Elab_Rewrites_evalExact_spec__3(v___y_588_, v_tk_556_, v___y_577_, v___y_580_, v___y_581_, v___y_582_, v___y_583_, v___y_584_, v___y_585_, v___y_586_, v___y_587_);
}
}
else
{
uint8_t v_tag_647_; 
lean_dec(v___y_577_);
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_a_548_);
v_tag_647_ = 1;
struct lean_results_1 _res = {v___y_588_, v_tag_647_};
return _res;
}
}
}
else
{
uint8_t v_tag_655_; 
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_a_548_);
v_tag_655_ = 1;
struct lean_results_1 _res = {v___y_577_, v_tag_655_};
return _res;
}
}
else
{
uint8_t v_tag_656_; 
lean_dec(v___y_569_);
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_a_549_);
lean_dec(v_a_548_);
v_tag_656_ = 1;
struct lean_results_1 _res = {v___y_572_, v_tag_656_};
return _res;
}
}
else
{
uint8_t v_tag_657_; 
lean_dec(v_tk_556_);
lean_dec_ref(v___x_555_);
lean_dec_ref(v___x_554_);
lean_dec_ref(v___x_553_);
lean_dec(v___x_552_);
lean_dec(v_a_549_);
lean_dec(v_a_548_);
v_tag_657_ = 1;
struct lean_results_1 _res = {v___y_567_, v_tag_657_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___lam__3___boxed(lean_object** _args){
lean_object* v_a_658_ = _args[0];
lean_object* v_a_659_ = _args[1];
lean_object* v___y_660_ = _args[2];
lean_object* v___x_661_ = _args[3];
lean_object* v___x_662_ = _args[4];
lean_object* v___x_663_ = _args[5];
lean_object* v___x_664_ = _args[6];
lean_object* v___x_665_ = _args[7];
lean_object* v_tk_666_ = _args[8];
lean_object* v___x_667_ = _args[9];
lean_object* v___y_668_ = _args[10];
lean_object* v___y_669_ = _args[11];
lean_object* v___y_670_ = _args[12];
lean_object* v___y_671_ = _args[13];
lean_object* v___y_672_ = _args[14];
lean_object* v___y_673_ = _args[15];
lean_object* v___y_674_ = _args[16];
lean_object* v___y_675_ = _args[17];
lean_object* v___y_676_ = _args[18];
_start:
{
uint8_t v___x_19459__boxed_677_; lean_object* v_res_678_; 
v___x_19459__boxed_677_ = lean_unbox(v___x_661_);
{
struct lean_results_1 _res = l_Lean_Elab_Rewrites_evalExact___lam__3(v_a_658_, v_a_659_, v___y_660_, v___x_19459__boxed_677_, v___x_662_, v___x_663_, v___x_664_, v___x_665_, v_tk_666_, v___x_667_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_, v___y_674_, v___y_675_);
v_res_678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_678_, 0, _res.v0);
}
lean_dec(v___y_675_);
lean_dec_ref(v___y_674_);
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
lean_dec(v___x_667_);
lean_dec(v___y_660_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__7(size_t v_sz_679_, size_t v_i_680_, lean_object* v_bs_681_){
_start:
{
uint8_t v___x_682_; 
v___x_682_ = lean_usize_dec_lt(v_i_680_, v_sz_679_);
if (v___x_682_ == 0)
{
return v_bs_681_;
}
else
{
lean_object* v_v_683_; lean_object* v___x_684_; lean_object* v_bs_x27_685_; lean_object* v___x_686_; size_t v___x_687_; size_t v___x_688_; lean_object* v___x_689_; 
v_v_683_ = lean_array_uget(v_bs_681_, v_i_680_);
v___x_684_ = lean_unsigned_to_nat(0u);
v_bs_x27_685_ = lean_array_uset(v_bs_681_, v_i_680_, v___x_684_);
v___x_686_ = l_Lean_Syntax_getId(v_v_683_);
lean_dec(v_v_683_);
v___x_687_ = ((size_t)1ULL);
v___x_688_ = lean_usize_add(v_i_680_, v___x_687_);
v___x_689_ = lean_array_uset(v_bs_x27_685_, v_i_680_, v___x_686_);
v_i_680_ = v___x_688_;
v_bs_681_ = v___x_689_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__7___boxed(lean_object* v_sz_691_, lean_object* v_i_692_, lean_object* v_bs_693_){
_start:
{
size_t v_sz_boxed_694_; size_t v_i_boxed_695_; lean_object* v_res_696_; 
v_sz_boxed_694_ = lean_unbox_usize(v_sz_691_);
lean_dec(v_sz_691_);
v_i_boxed_695_ = lean_unbox_usize(v_i_692_);
lean_dec(v_i_692_);
v_res_696_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__7(v_sz_boxed_694_, v_i_boxed_695_, v_bs_693_);
return v_res_696_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__10(uint8_t v___x_697_, uint8_t v___x_698_, lean_object* v_as_699_, size_t v_i_700_, size_t v_stop_701_, lean_object* v_b_702_){
_start:
{
lean_object* v___y_704_; uint8_t v___x_708_; 
v___x_708_ = lean_usize_dec_eq(v_i_700_, v_stop_701_);
if (v___x_708_ == 0)
{
lean_object* v_fst_709_; uint8_t v___x_710_; 
v_fst_709_ = lean_ctor_get(v_b_702_, 0);
v___x_710_ = lean_unbox(v_fst_709_);
if (v___x_710_ == 0)
{
lean_object* v_snd_711_; lean_object* v___x_713_; uint8_t v_isShared_714_; uint8_t v_isSharedCheck_719_; 
v_snd_711_ = lean_ctor_get(v_b_702_, 1);
v_isSharedCheck_719_ = !lean_is_exclusive(v_b_702_);
if (v_isSharedCheck_719_ == 0)
{
lean_object* v_unused_720_; 
v_unused_720_ = lean_ctor_get(v_b_702_, 0);
lean_dec(v_unused_720_);
v___x_713_ = v_b_702_;
v_isShared_714_ = v_isSharedCheck_719_;
goto v_resetjp_712_;
}
else
{
lean_inc(v_snd_711_);
lean_dec(v_b_702_);
v___x_713_ = lean_box(0);
v_isShared_714_ = v_isSharedCheck_719_;
goto v_resetjp_712_;
}
v_resetjp_712_:
{
lean_object* v___x_715_; lean_object* v___x_717_; 
v___x_715_ = lean_box(v___x_697_);
if (v_isShared_714_ == 0)
{
lean_ctor_set(v___x_713_, 0, v___x_715_);
v___x_717_ = v___x_713_;
goto v_reusejp_716_;
}
else
{
lean_object* v_reuseFailAlloc_718_; 
v_reuseFailAlloc_718_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_718_, 0, v___x_715_);
lean_ctor_set(v_reuseFailAlloc_718_, 1, v_snd_711_);
v___x_717_ = v_reuseFailAlloc_718_;
goto v_reusejp_716_;
}
v_reusejp_716_:
{
v___y_704_ = v___x_717_;
goto v___jp_703_;
}
}
}
else
{
lean_object* v_snd_721_; lean_object* v___x_723_; uint8_t v_isShared_724_; uint8_t v_isSharedCheck_731_; 
v_snd_721_ = lean_ctor_get(v_b_702_, 1);
v_isSharedCheck_731_ = !lean_is_exclusive(v_b_702_);
if (v_isSharedCheck_731_ == 0)
{
lean_object* v_unused_732_; 
v_unused_732_ = lean_ctor_get(v_b_702_, 0);
lean_dec(v_unused_732_);
v___x_723_ = v_b_702_;
v_isShared_724_ = v_isSharedCheck_731_;
goto v_resetjp_722_;
}
else
{
lean_inc(v_snd_721_);
lean_dec(v_b_702_);
v___x_723_ = lean_box(0);
v_isShared_724_ = v_isSharedCheck_731_;
goto v_resetjp_722_;
}
v_resetjp_722_:
{
lean_object* v___x_725_; lean_object* v___x_726_; lean_object* v___x_727_; lean_object* v___x_729_; 
v___x_725_ = lean_array_uget_borrowed(v_as_699_, v_i_700_);
lean_inc(v___x_725_);
v___x_726_ = lean_array_push(v_snd_721_, v___x_725_);
v___x_727_ = lean_box(v___x_698_);
if (v_isShared_724_ == 0)
{
lean_ctor_set(v___x_723_, 1, v___x_726_);
lean_ctor_set(v___x_723_, 0, v___x_727_);
v___x_729_ = v___x_723_;
goto v_reusejp_728_;
}
else
{
lean_object* v_reuseFailAlloc_730_; 
v_reuseFailAlloc_730_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_730_, 0, v___x_727_);
lean_ctor_set(v_reuseFailAlloc_730_, 1, v___x_726_);
v___x_729_ = v_reuseFailAlloc_730_;
goto v_reusejp_728_;
}
v_reusejp_728_:
{
v___y_704_ = v___x_729_;
goto v___jp_703_;
}
}
}
}
else
{
return v_b_702_;
}
v___jp_703_:
{
size_t v___x_705_; size_t v___x_706_; 
v___x_705_ = ((size_t)1ULL);
v___x_706_ = lean_usize_add(v_i_700_, v___x_705_);
v_i_700_ = v___x_706_;
v_b_702_ = v___y_704_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__10___boxed(lean_object* v___x_733_, lean_object* v___x_734_, lean_object* v_as_735_, lean_object* v_i_736_, lean_object* v_stop_737_, lean_object* v_b_738_){
_start:
{
uint8_t v___x_19698__boxed_739_; uint8_t v___x_19699__boxed_740_; size_t v_i_boxed_741_; size_t v_stop_boxed_742_; lean_object* v_res_743_; 
v___x_19698__boxed_739_ = lean_unbox(v___x_733_);
v___x_19699__boxed_740_ = lean_unbox(v___x_734_);
v_i_boxed_741_ = lean_unbox_usize(v_i_736_);
lean_dec(v_i_736_);
v_stop_boxed_742_ = lean_unbox_usize(v_stop_737_);
lean_dec(v_stop_737_);
v_res_743_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__10(v___x_19698__boxed_739_, v___x_19699__boxed_740_, v_as_735_, v_i_boxed_741_, v_stop_boxed_742_, v_b_738_);
lean_dec_ref(v_as_735_);
return v_res_743_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__8(lean_object* v_as_744_, size_t v_i_745_, size_t v_stop_746_, lean_object* v_b_747_){
_start:
{
uint8_t v___x_748_; 
v___x_748_ = lean_usize_dec_eq(v_i_745_, v_stop_746_);
if (v___x_748_ == 0)
{
lean_object* v___x_749_; lean_object* v___x_750_; size_t v___x_751_; size_t v___x_752_; 
v___x_749_ = lean_array_uget_borrowed(v_as_744_, v_i_745_);
lean_inc(v___x_749_);
v___x_750_ = l_Lean_NameSet_insert(v_b_747_, v___x_749_);
v___x_751_ = ((size_t)1ULL);
v___x_752_ = lean_usize_add(v_i_745_, v___x_751_);
v_i_745_ = v___x_752_;
v_b_747_ = v___x_750_;
goto _start;
}
else
{
return v_b_747_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__8___boxed(lean_object* v_as_754_, lean_object* v_i_755_, lean_object* v_stop_756_, lean_object* v_b_757_){
_start:
{
size_t v_i_boxed_758_; size_t v_stop_boxed_759_; lean_object* v_res_760_; 
v_i_boxed_758_ = lean_unbox_usize(v_i_755_);
lean_dec(v_i_755_);
v_stop_boxed_759_ = lean_unbox_usize(v_stop_756_);
lean_dec(v_stop_756_);
v_res_760_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__8(v_as_754_, v_i_boxed_758_, v_stop_boxed_759_, v_b_757_);
lean_dec_ref(v_as_754_);
return v_res_760_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9(size_t v_sz_764_, size_t v_i_765_, lean_object* v_bs_766_){
_start:
{
uint8_t v___x_767_; 
v___x_767_ = lean_usize_dec_lt(v_i_765_, v_sz_764_);
if (v___x_767_ == 0)
{
lean_object* v___x_768_; 
v___x_768_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_768_, 0, v_bs_766_);
return v___x_768_;
}
else
{
lean_object* v_v_769_; lean_object* v___x_770_; uint8_t v___x_771_; 
v_v_769_ = lean_array_uget(v_bs_766_, v_i_765_);
v___x_770_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___closed__1));
lean_inc(v_v_769_);
v___x_771_ = l_Lean_Syntax_isOfKind(v_v_769_, v___x_770_);
if (v___x_771_ == 0)
{
lean_object* v___x_772_; 
lean_dec(v_v_769_);
lean_dec_ref(v_bs_766_);
v___x_772_ = lean_box(0);
return v___x_772_;
}
else
{
lean_object* v___x_773_; lean_object* v___x_774_; lean_object* v_bs_x27_775_; lean_object* v_forbidden_776_; size_t v___x_777_; size_t v___x_778_; lean_object* v___x_779_; 
v___x_773_ = lean_unsigned_to_nat(1u);
v___x_774_ = lean_unsigned_to_nat(0u);
v_bs_x27_775_ = lean_array_uset(v_bs_766_, v_i_765_, v___x_774_);
v_forbidden_776_ = l_Lean_Syntax_getArg(v_v_769_, v___x_773_);
lean_dec(v_v_769_);
v___x_777_ = ((size_t)1ULL);
v___x_778_ = lean_usize_add(v_i_765_, v___x_777_);
v___x_779_ = lean_array_uset(v_bs_x27_775_, v_i_765_, v_forbidden_776_);
v_i_765_ = v___x_778_;
v_bs_766_ = v___x_779_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9___boxed(lean_object* v_sz_781_, lean_object* v_i_782_, lean_object* v_bs_783_){
_start:
{
size_t v_sz_boxed_784_; size_t v_i_boxed_785_; lean_object* v_res_786_; 
v_sz_boxed_784_ = lean_unbox_usize(v_sz_781_);
lean_dec(v_sz_781_);
v_i_boxed_785_ = lean_unbox_usize(v_i_782_);
lean_dec(v_i_782_);
v_res_786_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9(v_sz_boxed_784_, v_i_boxed_785_, v_bs_783_);
return v_res_786_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Rewrites_evalExact(lean_object* v_stx_810_, lean_object* v_a_811_, lean_object* v_a_812_, lean_object* v_a_813_, lean_object* v_a_814_, lean_object* v_a_815_, lean_object* v_a_816_, lean_object* v_a_817_, lean_object* v_a_818_){
_start:
{
lean_object* v___x_820_; lean_object* v___x_821_; lean_object* v___x_822_; lean_object* v___x_823_; uint8_t v___x_824_; 
v___x_820_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__0));
v___x_821_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__1));
v___x_822_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__2));
v___x_823_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__4));
lean_inc(v_stx_810_);
v___x_824_ = l_Lean_Syntax_isOfKind(v_stx_810_, v___x_823_);
if (v___x_824_ == 0)
{
lean_dec(v_stx_810_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg();
}
else
{
lean_object* v___f_827_; lean_object* v___y_829_; lean_object* v___y_830_; lean_object* v___y_831_; lean_object* v___y_832_; lean_object* v___y_833_; lean_object* v___y_834_; lean_object* v___y_835_; lean_object* v___y_836_; lean_object* v___y_837_; lean_object* v___y_838_; lean_object* v___y_839_; lean_object* v___x_844_; lean_object* v_tk_845_; lean_object* v___y_847_; lean_object* v___y_848_; lean_object* v___y_849_; lean_object* v___y_850_; lean_object* v___y_851_; lean_object* v___y_852_; lean_object* v___y_853_; lean_object* v___y_854_; lean_object* v___y_855_; lean_object* v___y_856_; lean_object* v___y_857_; lean_object* v___y_878_; lean_object* v___y_879_; lean_object* v___y_880_; lean_object* v___y_881_; lean_object* v___y_882_; lean_object* v___y_883_; lean_object* v___y_884_; lean_object* v___y_885_; lean_object* v___y_886_; lean_object* v___y_887_; lean_object* v___y_888_; lean_object* v___y_889_; lean_object* v___y_898_; lean_object* v_forbidden_899_; lean_object* v___y_900_; lean_object* v___y_901_; lean_object* v___y_902_; lean_object* v___y_903_; lean_object* v___y_904_; lean_object* v___y_905_; lean_object* v___y_906_; lean_object* v___y_907_; lean_object* v___y_915_; lean_object* v___y_916_; lean_object* v___y_917_; lean_object* v___y_918_; lean_object* v___y_919_; lean_object* v___y_920_; lean_object* v___y_921_; lean_object* v___y_922_; lean_object* v___y_923_; lean_object* v___y_924_; lean_object* v___x_930_; lean_object* v_loc_932_; lean_object* v___y_933_; lean_object* v___y_934_; lean_object* v___y_935_; lean_object* v___y_936_; lean_object* v___y_937_; lean_object* v___y_938_; lean_object* v___y_939_; lean_object* v___y_940_; lean_object* v___x_964_; uint8_t v___x_965_; 
v___f_827_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__5));
v___x_844_ = lean_unsigned_to_nat(0u);
v_tk_845_ = l_Lean_Syntax_getArg(v_stx_810_, v___x_844_);
v___x_930_ = lean_unsigned_to_nat(1u);
v___x_964_ = l_Lean_Syntax_getArg(v_stx_810_, v___x_930_);
v___x_965_ = l_Lean_Syntax_isNone(v___x_964_);
if (v___x_965_ == 0)
{
uint8_t v___x_966_; 
lean_inc(v___x_964_);
v___x_966_ = l_Lean_Syntax_matchesNull(v___x_964_, v___x_930_);
if (v___x_966_ == 0)
{
lean_dec(v___x_964_);
lean_dec(v_tk_845_);
lean_dec(v_stx_810_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg();
}
else
{
lean_object* v_loc_969_; lean_object* v___x_970_; 
v_loc_969_ = l_Lean_Syntax_getArg(v___x_964_, v___x_844_);
lean_dec(v___x_964_);
v___x_970_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_970_, 0, v_loc_969_);
v_loc_932_ = v___x_970_;
v___y_933_ = v_a_811_;
v___y_934_ = v_a_812_;
v___y_935_ = v_a_813_;
v___y_936_ = v_a_814_;
v___y_937_ = v_a_815_;
v___y_938_ = v_a_816_;
v___y_939_ = v_a_817_;
v___y_940_ = v_a_818_;
goto v___jp_931_;
}
}
else
{
lean_object* v___x_971_; 
lean_dec(v___x_964_);
v___x_971_ = lean_box(0);
v_loc_932_ = v___x_971_;
v___y_933_ = v_a_811_;
v___y_934_ = v_a_812_;
v___y_935_ = v_a_813_;
v___y_936_ = v_a_814_;
v___y_937_ = v_a_815_;
v___y_938_ = v_a_816_;
v___y_939_ = v_a_817_;
v___y_940_ = v_a_818_;
goto v___jp_931_;
}
v___jp_828_:
{
lean_object* v___x_840_; lean_object* v___x_841_; lean_object* v___y_842_; uint8_t v___y_843_; 
v___x_840_ = l_Lean_mkOptionalNode(v___y_839_);
v___x_841_ = l_Lean_Elab_Tactic_expandOptLocation(v___x_840_);
lean_dec(v___x_840_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_withLocation(v___x_841_, v___y_835_, v___y_830_, v___f_827_, v___y_837_, v___y_834_, v___y_836_, v___y_829_, v___y_833_, v___y_832_, v___y_838_, v___y_831_);
v___y_842_ = _res.v0;
v___y_843_ = _res.v1;
}
lean_dec(v___x_841_);
struct lean_results_1 _res = {v___y_842_, v___y_843_};
return _res;
}
v___jp_846_:
{
lean_object* v___x_858_; lean_object* v___x_859_; lean_object* v___y_860_; uint8_t v___y_861_; 
v___x_858_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__7));
v___x_859_ = lean_unsigned_to_nat(90u);
{
struct lean_results_1 _res = l_Lean_reportOutOfHeartbeats(v___x_858_, v_tk_845_, v___x_859_, v___y_856_, v___y_850_);
v___y_860_ = _res.v0;
v___y_861_ = _res.v1;
}
if (v___y_861_ == 0)
{
lean_object* v___y_862_; uint8_t v___y_863_; 
lean_dec(v___y_860_);
{
struct lean_results_1 _res = l_Lean_Elab_Tactic_getMainGoal___redArg(v___y_853_, v___y_852_, v___y_849_, v___y_856_, v___y_850_);
v___y_862_ = _res.v0;
v___y_863_ = _res.v1;
}
if (v___y_863_ == 0)
{
lean_object* v___f_864_; lean_object* v___x_865_; lean_object* v___f_866_; 
lean_inc(v_tk_845_);
lean_inc(v___y_857_);
lean_inc(v___y_862_);
lean_inc(v___y_847_);
v___f_864_ = lean_alloc_closure((void*)(l_Lean_Elab_Rewrites_evalExact___lam__2___boxed), 16, 6);
lean_closure_set(v___f_864_, 0, v___y_847_);
lean_closure_set(v___f_864_, 1, v___y_862_);
lean_closure_set(v___f_864_, 2, v___y_857_);
lean_closure_set(v___f_864_, 3, v_tk_845_);
lean_closure_set(v___f_864_, 4, v___x_844_);
lean_closure_set(v___f_864_, 5, v___x_859_);
v___x_865_ = lean_box(v___x_824_);
v___f_866_ = lean_alloc_closure((void*)(l_Lean_Elab_Rewrites_evalExact___lam__3___boxed), 19, 10);
lean_closure_set(v___f_866_, 0, v___y_862_);
lean_closure_set(v___f_866_, 1, v___y_847_);
lean_closure_set(v___f_866_, 2, v___y_857_);
lean_closure_set(v___f_866_, 3, v___x_865_);
lean_closure_set(v___f_866_, 4, v___x_844_);
lean_closure_set(v___f_866_, 5, v___x_820_);
lean_closure_set(v___f_866_, 6, v___x_821_);
lean_closure_set(v___f_866_, 7, v___x_822_);
lean_closure_set(v___f_866_, 8, v_tk_845_);
lean_closure_set(v___f_866_, 9, v___x_859_);
if (!lean_is_scalar(v___y_851_))
{
lean_object* v_val_868_; lean_object* v___x_870_; uint8_t v_isShared_871_; uint8_t v_isSharedCheck_875_; 
v_val_868_ = lean_ctor_get(v___y_851_, 0);
v_isSharedCheck_875_ = !lean_is_exclusive(v___y_851_);
if (v_isSharedCheck_875_ == 0)
{
v___x_870_ = v___y_851_;
v_isShared_871_ = v_isSharedCheck_875_;
goto v_resetjp_869_;
}
else
{
lean_inc(v_val_868_);
lean_dec(v___y_851_);
v___x_870_ = lean_box(0);
v_isShared_871_ = v_isSharedCheck_875_;
goto v_resetjp_869_;
}
v_resetjp_869_:
{
lean_object* v___x_873_; 
if (v_isShared_871_ == 0)
{
v___x_873_ = v___x_870_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_874_; 
v_reuseFailAlloc_874_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_874_, 0, v_val_868_);
v___x_873_ = v_reuseFailAlloc_874_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
v___y_829_ = v___y_848_;
v___y_830_ = v___f_866_;
v___y_831_ = v___y_850_;
v___y_832_ = v___y_849_;
v___y_833_ = v___y_852_;
v___y_834_ = v___y_853_;
v___y_835_ = v___f_864_;
v___y_836_ = v___y_854_;
v___y_837_ = v___y_855_;
v___y_838_ = v___y_856_;
v___y_839_ = v___x_873_;
goto v___jp_828_;
}
}
}
else
{
lean_object* v___x_867_; 
v___x_867_ = lean_box(0);
v___y_829_ = v___y_848_;
v___y_830_ = v___f_866_;
v___y_831_ = v___y_850_;
v___y_832_ = v___y_849_;
v___y_833_ = v___y_852_;
v___y_834_ = v___y_853_;
v___y_835_ = v___f_864_;
v___y_836_ = v___y_854_;
v___y_837_ = v___y_855_;
v___y_838_ = v___y_856_;
v___y_839_ = v___x_867_;
goto v___jp_828_;
}
}
else
{
uint8_t v_tag_876_; 
lean_dec(v___y_857_);
lean_dec(v___y_851_);
lean_dec(v___y_847_);
lean_dec(v_tk_845_);
v_tag_876_ = 1;
struct lean_results_1 _res = {v___y_862_, v_tag_876_};
return _res;
}
}
else
{
lean_dec(v___y_857_);
lean_dec(v___y_851_);
lean_dec(v___y_847_);
lean_dec(v_tk_845_);
struct lean_results_1 _res = {v___y_860_, v___y_861_};
return _res;
}
}
v___jp_877_:
{
size_t v_sz_890_; size_t v___x_891_; lean_object* v___x_892_; lean_object* v___x_893_; uint8_t v___x_894_; 
v_sz_890_ = lean_array_size(v___y_889_);
v___x_891_ = ((size_t)0ULL);
v___x_892_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__7(v_sz_890_, v___x_891_, v___y_889_);
v___x_893_ = lean_array_get_size(v___x_892_);
v___x_894_ = lean_nat_dec_lt(v___x_844_, v___x_893_);
if (v___x_894_ == 0)
{
lean_dec_ref(v___x_892_);
lean_inc(v___y_887_);
v___y_847_ = v___y_878_;
v___y_848_ = v___y_879_;
v___y_849_ = v___y_881_;
v___y_850_ = v___y_880_;
v___y_851_ = v___y_882_;
v___y_852_ = v___y_884_;
v___y_853_ = v___y_883_;
v___y_854_ = v___y_885_;
v___y_855_ = v___y_886_;
v___y_856_ = v___y_888_;
v___y_857_ = v___y_887_;
goto v___jp_846_;
}
else
{
size_t v___x_895_; lean_object* v___x_896_; 
v___x_895_ = lean_usize_of_nat(v___x_893_);
lean_inc(v___y_887_);
v___x_896_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__8(v___x_892_, v___x_891_, v___x_895_, v___y_887_);
lean_dec_ref(v___x_892_);
v___y_847_ = v___y_878_;
v___y_848_ = v___y_879_;
v___y_849_ = v___y_881_;
v___y_850_ = v___y_880_;
v___y_851_ = v___y_882_;
v___y_852_ = v___y_884_;
v___y_853_ = v___y_883_;
v___y_854_ = v___y_885_;
v___y_855_ = v___y_886_;
v___y_856_ = v___y_888_;
v___y_857_ = v___x_896_;
goto v___jp_846_;
}
}
v___jp_897_:
{
lean_object* v___y_908_; uint8_t v___y_909_; 
{
struct lean_results_1 _res = l_Lean_Meta_Rewrites_createModuleTreeRef(v___y_904_, v___y_905_, v___y_906_, v___y_907_);
v___y_908_ = _res.v0;
v___y_909_ = _res.v1;
}
if (v___y_909_ == 0)
{
lean_object* v___x_910_; 
v___x_910_ = l_Lean_NameSet_empty;
if (!lean_is_scalar(v_forbidden_899_))
{
lean_object* v_val_912_; 
v_val_912_ = lean_ctor_get(v_forbidden_899_, 0);
lean_inc(v_val_912_);
lean_dec_ref_known(v_forbidden_899_, 1);
v___y_878_ = v___y_908_;
v___y_879_ = v___y_903_;
v___y_880_ = v___y_907_;
v___y_881_ = v___y_905_;
v___y_882_ = v___y_898_;
v___y_883_ = v___y_901_;
v___y_884_ = v___y_904_;
v___y_885_ = v___y_902_;
v___y_886_ = v___y_900_;
v___y_887_ = v___x_910_;
v___y_888_ = v___y_906_;
v___y_889_ = v_val_912_;
goto v___jp_877_;
}
else
{
lean_object* v___x_911_; 
v___x_911_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__8));
v___y_878_ = v___y_908_;
v___y_879_ = v___y_903_;
v___y_880_ = v___y_907_;
v___y_881_ = v___y_905_;
v___y_882_ = v___y_898_;
v___y_883_ = v___y_901_;
v___y_884_ = v___y_904_;
v___y_885_ = v___y_902_;
v___y_886_ = v___y_900_;
v___y_887_ = v___x_910_;
v___y_888_ = v___y_906_;
v___y_889_ = v___x_911_;
goto v___jp_877_;
}
}
else
{
uint8_t v_tag_913_; 
lean_dec(v_forbidden_899_);
lean_dec(v___y_898_);
lean_dec(v_tk_845_);
v_tag_913_ = 1;
struct lean_results_1 _res = {v___y_908_, v_tag_913_};
return _res;
}
}
v___jp_914_:
{
size_t v_sz_925_; size_t v___x_926_; lean_object* v___x_927_; 
v_sz_925_ = lean_array_size(v___y_924_);
v___x_926_ = ((size_t)0ULL);
v___x_927_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00Lean_Elab_Rewrites_evalExact_spec__9(v_sz_925_, v___x_926_, v___y_924_);
if (!lean_is_scalar(v___x_927_))
{
v___y_898_ = v___y_917_;
v_forbidden_899_ = v___x_927_;
v___y_900_ = v___y_923_;
v___y_901_ = v___y_919_;
v___y_902_ = v___y_922_;
v___y_903_ = v___y_918_;
v___y_904_ = v___y_916_;
v___y_905_ = v___y_920_;
v___y_906_ = v___y_921_;
v___y_907_ = v___y_915_;
goto v___jp_897_;
}
else
{
lean_dec(v___y_917_);
lean_dec(v_tk_845_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg();
}
}
v___jp_931_:
{
lean_object* v___x_941_; lean_object* v___x_942_; uint8_t v___x_943_; 
v___x_941_ = lean_unsigned_to_nat(2u);
v___x_942_ = l_Lean_Syntax_getArg(v_stx_810_, v___x_941_);
lean_dec(v_stx_810_);
v___x_943_ = l_Lean_Syntax_isNone(v___x_942_);
if (v___x_943_ == 0)
{
uint8_t v___x_944_; 
lean_inc(v___x_942_);
v___x_944_ = l_Lean_Syntax_matchesNull(v___x_942_, v___x_930_);
if (v___x_944_ == 0)
{
lean_dec(v___x_942_);
lean_dec(v_loc_932_);
lean_dec(v_tk_845_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg();
}
else
{
lean_object* v___x_947_; lean_object* v___x_948_; uint8_t v___x_949_; 
v___x_947_ = l_Lean_Syntax_getArg(v___x_942_, v___x_844_);
lean_dec(v___x_942_);
v___x_948_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__10));
lean_inc(v___x_947_);
v___x_949_ = l_Lean_Syntax_isOfKind(v___x_947_, v___x_948_);
if (v___x_949_ == 0)
{
lean_dec(v___x_947_);
lean_dec(v_loc_932_);
lean_dec(v_tk_845_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Rewrites_evalExact_spec__1___redArg();
}
else
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; uint8_t v___x_956_; 
v___x_952_ = l_Lean_Syntax_getArg(v___x_947_, v___x_930_);
lean_dec(v___x_947_);
v___x_953_ = l_Lean_Syntax_getArgs(v___x_952_);
lean_dec(v___x_952_);
v___x_954_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__11));
v___x_955_ = lean_array_get_size(v___x_953_);
v___x_956_ = lean_nat_dec_lt(v___x_844_, v___x_955_);
if (v___x_956_ == 0)
{
lean_dec_ref(v___x_953_);
v___y_915_ = v___y_940_;
v___y_916_ = v___y_937_;
v___y_917_ = v_loc_932_;
v___y_918_ = v___y_936_;
v___y_919_ = v___y_934_;
v___y_920_ = v___y_938_;
v___y_921_ = v___y_939_;
v___y_922_ = v___y_935_;
v___y_923_ = v___y_933_;
v___y_924_ = v___x_954_;
goto v___jp_914_;
}
else
{
lean_object* v___x_957_; lean_object* v___x_958_; size_t v___x_959_; size_t v___x_960_; lean_object* v___x_961_; lean_object* v_snd_962_; 
v___x_957_ = lean_box(v___x_956_);
v___x_958_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_958_, 0, v___x_957_);
lean_ctor_set(v___x_958_, 1, v___x_954_);
v___x_959_ = ((size_t)0ULL);
v___x_960_ = lean_usize_of_nat(v___x_955_);
v___x_961_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_Elab_Rewrites_evalExact_spec__10(v___x_949_, v___x_943_, v___x_953_, v___x_959_, v___x_960_, v___x_958_);
lean_dec_ref(v___x_953_);
v_snd_962_ = lean_ctor_get(v___x_961_, 1);
lean_inc(v_snd_962_);
lean_dec_ref(v___x_961_);
v___y_915_ = v___y_940_;
v___y_916_ = v___y_937_;
v___y_917_ = v_loc_932_;
v___y_918_ = v___y_936_;
v___y_919_ = v___y_934_;
v___y_920_ = v___y_938_;
v___y_921_ = v___y_939_;
v___y_922_ = v___y_935_;
v___y_923_ = v___y_933_;
v___y_924_ = v_snd_962_;
goto v___jp_914_;
}
}
}
}
else
{
lean_object* v___x_963_; 
lean_dec(v___x_942_);
v___x_963_ = lean_box(0);
v___y_898_ = v_loc_932_;
v_forbidden_899_ = v___x_963_;
v___y_900_ = v___y_933_;
v___y_901_ = v___y_934_;
v___y_902_ = v___y_935_;
v___y_903_ = v___y_936_;
v___y_904_ = v___y_937_;
v___y_905_ = v___y_938_;
v___y_906_ = v___y_939_;
v___y_907_ = v___y_940_;
goto v___jp_897_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Rewrites_evalExact___boxed(lean_object* v_stx_972_, lean_object* v_a_973_, lean_object* v_a_974_, lean_object* v_a_975_, lean_object* v_a_976_, lean_object* v_a_977_, lean_object* v_a_978_, lean_object* v_a_979_, lean_object* v_a_980_, lean_object* v_a_981_){
_start:
{
lean_object* v_res_982_; 
{
struct lean_results_1 _res = l_Lean_Elab_Rewrites_evalExact(v_stx_972_, v_a_973_, v_a_974_, v_a_975_, v_a_976_, v_a_977_, v_a_978_, v_a_979_, v_a_980_);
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
return v_res_982_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0(lean_object* v_00_u03b1_983_, lean_object* v_msg_984_, lean_object* v___y_985_, lean_object* v___y_986_, lean_object* v___y_987_, lean_object* v___y_988_, lean_object* v___y_989_, lean_object* v___y_990_, lean_object* v___y_991_, lean_object* v___y_992_){
_start:
{
return l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___redArg(v_msg_984_, v___y_989_, v___y_990_, v___y_991_, v___y_992_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0___boxed(lean_object* v_00_u03b1_996_, lean_object* v_msg_997_, lean_object* v___y_998_, lean_object* v___y_999_, lean_object* v___y_1000_, lean_object* v___y_1001_, lean_object* v___y_1002_, lean_object* v___y_1003_, lean_object* v___y_1004_, lean_object* v___y_1005_, lean_object* v___y_1006_){
_start:
{
lean_object* v_res_1007_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_Elab_Rewrites_evalExact_spec__0(v_00_u03b1_996_, v_msg_997_, v___y_998_, v___y_999_, v___y_1000_, v___y_1001_, v___y_1002_, v___y_1003_, v___y_1004_, v___y_1005_);
v_res_1007_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1007_, 0, _res.v0);
}
lean_dec(v___y_1005_);
lean_dec_ref(v___y_1004_);
lean_dec(v___y_1003_);
lean_dec_ref(v___y_1002_);
lean_dec(v___y_1001_);
lean_dec_ref(v___y_1000_);
lean_dec(v___y_999_);
lean_dec_ref(v___y_998_);
return v_res_1007_;
}
}
LEAN_EXPORT struct lean_results_1 l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5(lean_object* v_f_1008_, lean_object* v_tk_1009_, lean_object* v_as_1010_, lean_object* v_as_x27_1011_, lean_object* v_b_1012_, lean_object* v_a_1013_, lean_object* v___y_1014_, lean_object* v___y_1015_, lean_object* v___y_1016_, lean_object* v___y_1017_, lean_object* v___y_1018_, lean_object* v___y_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
return l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___redArg(v_f_1008_, v_tk_1009_, v_as_x27_1011_, v_b_1012_, v___y_1014_, v___y_1015_, v___y_1016_, v___y_1017_, v___y_1018_, v___y_1019_, v___y_1020_, v___y_1021_);
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5___boxed(lean_object* v_f_1025_, lean_object* v_tk_1026_, lean_object* v_as_1027_, lean_object* v_as_x27_1028_, lean_object* v_b_1029_, lean_object* v_a_1030_, lean_object* v___y_1031_, lean_object* v___y_1032_, lean_object* v___y_1033_, lean_object* v___y_1034_, lean_object* v___y_1035_, lean_object* v___y_1036_, lean_object* v___y_1037_, lean_object* v___y_1038_, lean_object* v___y_1039_){
_start:
{
lean_object* v_res_1040_; 
{
struct lean_results_1 _res = l_List_forIn_x27_loop___at___00Lean_Elab_Rewrites_evalExact_spec__5(v_f_1025_, v_tk_1026_, v_as_1027_, v_as_x27_1028_, v_b_1029_, v_a_1030_, v___y_1031_, v___y_1032_, v___y_1033_, v___y_1034_, v___y_1035_, v___y_1036_, v___y_1037_, v___y_1038_);
v_res_1040_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1040_, 0, _res.v0);
}
lean_dec(v___y_1038_);
lean_dec_ref(v___y_1037_);
lean_dec(v___y_1036_);
lean_dec_ref(v___y_1035_);
lean_dec(v___y_1034_);
lean_dec_ref(v___y_1033_);
lean_dec(v___y_1032_);
lean_dec_ref(v___y_1031_);
lean_dec(v_as_x27_1028_);
lean_dec(v_as_1027_);
return v_res_1040_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1(){
_start:
{
lean_object* v___x_1050_; lean_object* v___x_1051_; lean_object* v___x_1052_; lean_object* v___x_1053_; 
v___x_1050_ = l_Lean_Elab_Tactic_tacticElabAttribute;
v___x_1051_ = ((lean_object*)(l_Lean_Elab_Rewrites_evalExact___closed__4));
v___x_1052_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3));
v___x_1053_ = lean_alloc_closure((void*)(l_Lean_Elab_Rewrites_evalExact___boxed), 10, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1050_, v___x_1051_, v___x_1052_, v___x_1053_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___boxed(lean_object* v_a_1056_){
_start:
{
lean_object* v_res_1057_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1();
v_res_1057_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1057_, 0, _res.v0);
}
return v_res_1057_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3(){
_start:
{
lean_object* v___x_1084_; lean_object* v___x_1085_; 
v___x_1084_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___closed__3));
v___x_1085_ = ((lean_object*)(l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1084_, v___x_1085_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___boxed(lean_object* v_a_1088_){
_start:
{
lean_object* v_res_1089_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3();
v_res_1089_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1089_, 0, _res.v0);
}
return v_res_1089_;
}
}
lean_object* runtime_initialize_Lean_Elab_Tactic_Location(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* runtime_initialize_Lean_Meta_Tactic_Rewrites(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Tactic_Rewrites(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_Tactic_Location(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Meta_Tactic_Rewrites(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Tactic_Rewrites_0__Lean_Elab_Rewrites_evalExact___regBuiltin_Lean_Elab_Rewrites_evalExact_declRange__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Tactic_Rewrites(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_Tactic_Location(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Replace(uint8_t builtin);
lean_object* initialize_Lean_Meta_Tactic_Rewrites(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Tactic_Rewrites(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_Tactic_Location(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Replace(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean_Meta_Tactic_Rewrites(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Tactic_Rewrites(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Tactic_Rewrites(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Tactic_Rewrites(builtin);
}
#ifdef __cplusplus
}
#endif
