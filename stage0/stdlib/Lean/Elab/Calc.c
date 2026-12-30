// Lean compiler output
// Module: Lean.Elab.Calc
// Imports: public import Lean.Elab.App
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
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
uint8_t l_Lean_Syntax_isOfKind(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_unsupportedSyntaxExceptionId;
lean_object* l_Lean_Syntax_getArg(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getArgs(lean_object*);
uint8_t l_Lean_Syntax_matchesNull(lean_object*, lean_object*);
lean_object* l_Lean_replaceRef(lean_object*, lean_object*);
lean_object* l_Lean_SourceInfo_fromRef(lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr4(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node1(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_Lean_Syntax_node3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_String_toRawSubstring_x27(lean_object*);
lean_object* l_Lean_addMacroScope(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_Lean_Core_instMonadOptionsCoreM_checkedOptions(lean_object*);
extern lean_object* l_Lean_Elab_pp_macroStack;
lean_object* l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofSyntax(lean_object*);
lean_object* l_Lean_indentD(lean_object*);
lean_object* lean_infer_type(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_Expr_hasMVar(lean_object*);
lean_object* lean_st_ref_get(lean_object*);
lean_object* l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(lean_object*, lean_object*);
lean_object* lean_st_ref_take(lean_object*);
lean_object* lean_st_ref_put(lean_object*, lean_object*);
lean_object* l_Lean_Expr_headBeta(lean_object*);
struct lean_results_1 {
lean_object* v0;
uint8_t v1;
};
struct lean_results_1 l_Lean_Elab_Term_throwTypeMismatchError___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_abortTermExceptionId;
lean_object* l_Lean_Expr_getAppNumArgs(lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Lean_Expr_appFn_x21(lean_object*);
lean_object* l_Lean_Expr_appArg_x21(lean_object*);
struct lean_results_1 l_Lean_Meta_isExprDefEqGuarded(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_addPPExplicitToExposeDiff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_MessageData_ofExpr(lean_object*);
lean_object* l_Lean_MessageLog_add(lean_object*, lean_object*);
lean_object* l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(lean_object*);
lean_object* l_Lean_Environment_setRecordingDeps(lean_object*, uint8_t);
lean_object* l_Lean_FileMap_toPosition(lean_object*, lean_object*);
uint8_t l_Lean_MessageData_hasTag(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getTailPos_x3f(lean_object*, uint8_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Lean_Syntax_getPos_x3f(lean_object*, uint8_t);
uint8_t l_Lean_instBEqMessageSeverity_beq(uint8_t, uint8_t);
extern lean_object* l_Lean_warningAsError;
uint8_t l_Lean_MessageData_hasSyntheticSorry(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_panic_fn_borrowed(lean_object*, lean_object*);
lean_object* l_Lean_Elab_Term_elabTermEnsuringType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Core_withFreshMacroScope___redArg(lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_synthesizeSyntheticMVarsUsingDefault(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_whnf(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_indentExpr(lean_object*);
struct lean_results_1 l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_getLevel(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshLevelMVar(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkSort(lean_object*);
struct lean_results_1 l_Lean_mkArrow(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_mkFreshExprMVar(lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_mkConst(lean_object*, lean_object*);
lean_object* l_Lean_mkAppN(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Meta_trySynthInstance(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_useDiagnosticMsg;
struct lean_results_1 l_Lean_Elab_Term_elabType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Elab_getBetterRef(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
struct lean_results_1 l_Lean_Elab_Term_exprToSyntax(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr3(lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node2(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Lean_Syntax_node5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
extern lean_object* l_Lean_instInhabitedExpr;
struct lean_results_1 l_Lean_Elab_Term_ensureHasTypeWithErrorMsgs(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDocString(lean_object*, lean_object*);
extern lean_object* l_Lean_Elab_Term_termElabAttribute;
struct lean_results_1 l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
struct lean_results_1 l_Lean_addBuiltinDeclarationRanges(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_getCalcRelation_x3f___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_getCalcRelation_x3f___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_getCalcRelation_x3f(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_getCalcRelation_x3f___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1(lean_object*, lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "unexpected relation type"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__0 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__0_value;
static lean_once_cell_t l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__1;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_closure_object l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)l_Lean_Meta_instInhabitedMetaM___redArg___lam__0___boxed, .m_arity = 5, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1___closed__0 = (const lean_object*)&l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1___closed__0_value;
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_mkCalcTrans___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Trans"};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__0 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcTrans___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 102, 87, 41, 87, 171, 69, 129)}};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__1 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__1_value;
static const lean_string_object l_Lean_Elab_Term_mkCalcTrans___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trans"};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__2 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcTrans___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__0_value),LEAN_SCALAR_PTR_LITERAL(81, 102, 87, 41, 87, 171, 69, 129)}};
static const lean_ctor_object l_Lean_Elab_Term_mkCalcTrans___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__3_value_aux_0),((lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__2_value),LEAN_SCALAR_PTR_LITERAL(3, 62, 79, 217, 45, 238, 227, 16)}};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__3 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__3_value;
static const lean_string_object l_Lean_Elab_Term_mkCalcTrans___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 51, .m_capacity = 51, .m_length = 50, .m_data = "invalid 'calc' step, step result is not a relation"};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__4 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Term_mkCalcTrans___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__5;
static const lean_string_object l_Lean_Elab_Term_mkCalcTrans___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 59, .m_capacity = 59, .m_length = 58, .m_data = "invalid 'calc' step, failed to synthesize `Trans` instance"};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__6 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Term_mkCalcTrans___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__7;
static const lean_string_object l_Lean_Elab_Term_mkCalcTrans___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "Lean.Elab.Calc"};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__8 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__8_value;
static const lean_string_object l_Lean_Elab_Term_mkCalcTrans___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "Lean.Elab.Term.mkCalcTrans"};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__9 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__9_value;
static const lean_string_object l_Lean_Elab_Term_mkCalcTrans___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 34, .m_capacity = 34, .m_length = 33, .m_data = "unreachable code has been reached"};
static const lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__10 = (const lean_object*)&l_Lean_Elab_Term_mkCalcTrans___closed__10_value;
static lean_once_cell_t l_Lean_Elab_Term_mkCalcTrans___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__11;
static lean_once_cell_t l_Lean_Elab_Term_mkCalcTrans___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_mkCalcTrans___closed__12;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkCalcTrans(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkCalcTrans___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Lean"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Parser"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__1 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__1_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Term"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hole"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__3 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__3_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "typeAscription"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__4 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5_value_aux_0),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5_value_aux_1),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5_value_aux_2),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__4_value),LEAN_SCALAR_PTR_LITERAL(247, 209, 88, 141, 5, 195, 49, 74)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = "hygienicLParen"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__6 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__6_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7_value_aux_0),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7_value_aux_1),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7_value_aux_2),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__6_value),LEAN_SCALAR_PTR_LITERAL(41, 104, 206, 51, 21, 254, 100, 101)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__8 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__8_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "hygieneInfo"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__9 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__9_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__9_value),LEAN_SCALAR_PTR_LITERAL(27, 64, 36, 144, 170, 151, 255, 136)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__10 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__10_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__11 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__11_value;
static lean_once_cell_t l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__12;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Meta"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__16 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__16_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__17_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__17_value_aux_0),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__16_value),LEAN_SCALAR_PTR_LITERAL(194, 50, 106, 158, 41, 60, 103, 214)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__17 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__17_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__17_value)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__18 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__18_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__18_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__19 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__19_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Elab"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__13 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__13_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__14_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__14_value_aux_0),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__13_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__14_value_aux_1),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__14 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__14_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__14_value)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__15 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__15_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__15_value),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__19_value)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__20 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__20_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ":"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__21 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__21_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "null"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__22 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__22_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__22_value),LEAN_SCALAR_PTR_LITERAL(24, 58, 49, 223, 146, 207, 197, 136)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__23 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__23_value;
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__24 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__24_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go(lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go_spec__0(lean_object*, size_t, size_t, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_annotateFirstHoleWithType(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_annotateFirstHoleWithType___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Term_instInhabitedCalcStepView_default___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Term_instInhabitedCalcStepView_default___closed__0 = (const lean_object*)&l_Lean_Elab_Term_instInhabitedCalcStepView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Term_instInhabitedCalcStepView_default = (const lean_object*)&l_Lean_Elab_Term_instInhabitedCalcStepView_default___closed__0_value;
LEAN_EXPORT const lean_object* l_Lean_Elab_Term_instInhabitedCalcStepView = (const lean_object*)&l_Lean_Elab_Term_instInhabitedCalcStepView_default___closed__0_value;
static lean_once_cell_t l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "calcFirstStep"};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__0 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__0_value),LEAN_SCALAR_PTR_LITERAL(0, 79, 246, 49, 58, 153, 94, 105)}};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__1 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__1_value;
static const lean_string_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "="};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__2 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__2_value;
static const lean_string_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "_"};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__3 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__3_value;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__4_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__4_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__4_value_aux_0),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__1_value),LEAN_SCALAR_PTR_LITERAL(103, 136, 125, 166, 167, 98, 71, 111)}};
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__4_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__4_value_aux_1),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(75, 170, 162, 138, 136, 204, 251, 229)}};
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__4_value_aux_2),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__3_value),LEAN_SCALAR_PTR_LITERAL(135, 134, 219, 115, 97, 130, 74, 55)}};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__4 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__4_value;
static const lean_string_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = "term_=_"};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__5 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__5_value;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__5_value),LEAN_SCALAR_PTR_LITERAL(167, 251, 107, 62, 223, 239, 203, 78)}};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__6 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__6_value;
static const lean_string_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rfl"};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__7 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__7_value;
static lean_once_cell_t l_Lean_Elab_Term_mkCalcFirstStepView___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__8;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__7_value),LEAN_SCALAR_PTR_LITERAL(77, 42, 253, 71, 61, 132, 173, 240)}};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__9 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__9_value;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__9_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__10 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__10_value;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcFirstStepView___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__10_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___closed__11 = (const lean_object*)&l_Lean_Elab_Term_mkCalcFirstStepView___closed__11_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkCalcFirstStepView(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "calcStep"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__1_value_aux_0),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__0_value),LEAN_SCALAR_PTR_LITERAL(99, 3, 210, 123, 188, 211, 75, 180)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_mkCalcStepViews___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "calcSteps"};
static const lean_object* l_Lean_Elab_Term_mkCalcStepViews___closed__0 = (const lean_object*)&l_Lean_Elab_Term_mkCalcStepViews___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_mkCalcStepViews___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Term_mkCalcStepViews___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_mkCalcStepViews___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_mkCalcStepViews___closed__0_value),LEAN_SCALAR_PTR_LITERAL(115, 10, 254, 10, 206, 238, 242, 161)}};
static const lean_object* l_Lean_Elab_Term_mkCalcStepViews___closed__1 = (const lean_object*)&l_Lean_Elab_Term_mkCalcStepViews___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkCalcStepViews(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkCalcStepViews___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2___closed__0;
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2(lean_object*);
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__4(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__4___boxed(lean_object*, lean_object*);
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__0 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__0_value;
static const lean_string_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "while expanding"};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__1 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__1_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__1_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__2 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__2_value;
static const lean_ctor_object l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__2_value)}};
static const lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__3 = (const lean_object*)&l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__3_value;
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5(lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 25, .m_capacity = 25, .m_length = 24, .m_data = "with resulting expansion"};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__2_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "invalid 'calc' step, left-hand side is"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__0_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " : "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__2_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 33, .m_capacity = 33, .m_length = 32, .m_data = "\nbut previous right-hand side is"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__4_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__5;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 39, .m_capacity = 39, .m_length = 38, .m_data = "invalid 'calc' step, relation expected"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__7;
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1(lean_object*, size_t, size_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_Lean_Elab_Term_elabCalcSteps___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Lean_Elab_Term_elabCalcSteps___closed__0 = (const lean_object*)&l_Lean_Elab_Term_elabCalcSteps___closed__0_value;
static const lean_string_object l_Lean_Elab_Term_elabCalcSteps___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Lean_Elab_Term_elabCalcSteps___closed__1 = (const lean_object*)&l_Lean_Elab_Term_elabCalcSteps___closed__1_value;
static const lean_string_object l_Lean_Elab_Term_elabCalcSteps___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Lean_Elab_Term_elabCalcSteps___closed__2 = (const lean_object*)&l_Lean_Elab_Term_elabCalcSteps___closed__2_value;
static const lean_string_object l_Lean_Elab_Term_elabCalcSteps___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Lean_Elab_Term_elabCalcSteps___closed__3 = (const lean_object*)&l_Lean_Elab_Term_elabCalcSteps___closed__3_value;
static lean_once_cell_t l_Lean_Elab_Term_elabCalcSteps___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_elabCalcSteps___closed__4;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabCalcSteps(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabCalcSteps___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg___closed__0;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg();
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "Tactic"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__0 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__0_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "unsolvedGoals"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__1 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__1_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "synthPlaceholder"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__2 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__2_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__3 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__3_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "inductionWithNoAlts"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__4 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__4_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "_namedError"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__5 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__5_value;
static const lean_string_object l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "trace"};
static const lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__6 = (const lean_object*)&l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__6_value;
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0(uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1(lean_object*, lean_object*, uint8_t, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_throwCalcFailure___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "'calc' expression"};
static const lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__0 = (const lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_throwCalcFailure___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 3}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__0_value)}};
static const lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__1 = (const lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__1_value;
static const lean_ctor_object l_Lean_Elab_Term_throwCalcFailure___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__1_value)}};
static const lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__2 = (const lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__2_value;
static const lean_ctor_object l_Lean_Elab_Term_throwCalcFailure___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__2_value)}};
static const lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__3 = (const lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__3_value;
static const lean_string_object l_Lean_Elab_Term_throwCalcFailure___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 40, .m_capacity = 40, .m_length = 39, .m_data = "invalid 'calc' step, right-hand side is"};
static const lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__4 = (const lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__4_value;
static lean_once_cell_t l_Lean_Elab_Term_throwCalcFailure___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__5;
static const lean_string_object l_Lean_Elab_Term_throwCalcFailure___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "\nbut is expected to be"};
static const lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__6 = (const lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__6_value;
static lean_once_cell_t l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7;
static const lean_string_object l_Lean_Elab_Term_throwCalcFailure___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 32, .m_capacity = 32, .m_length = 31, .m_data = "Lean.Elab.Term.throwCalcFailure"};
static const lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__8 = (const lean_object*)&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__8_value;
static lean_once_cell_t l_Lean_Elab_Term_throwCalcFailure___redArg___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___closed__9;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_throwCalcFailure___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_throwCalcFailure(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_throwCalcFailure___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabCalc___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabCalc___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabCalc___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabCalc___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Lean_Elab_Term_elabCalc___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "calc"};
static const lean_object* l_Lean_Elab_Term_elabCalc___closed__0 = (const lean_object*)&l_Lean_Elab_Term_elabCalc___closed__0_value;
static const lean_ctor_object l_Lean_Elab_Term_elabCalc___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l_Lean_Elab_Term_elabCalc___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Lean_Elab_Term_elabCalc___closed__1_value_aux_0),((lean_object*)&l_Lean_Elab_Term_elabCalc___closed__0_value),LEAN_SCALAR_PTR_LITERAL(43, 46, 171, 201, 40, 237, 174, 33)}};
static const lean_object* l_Lean_Elab_Term_elabCalc___closed__1 = (const lean_object*)&l_Lean_Elab_Term_elabCalc___closed__1_value;
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabCalc(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabCalc___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "elabCalc"};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__0 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0_value),LEAN_SCALAR_PTR_LITERAL(70, 193, 83, 126, 233, 67, 208, 165)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1_value_aux_1 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1_value_aux_0),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__13_value),LEAN_SCALAR_PTR_LITERAL(52, 247, 248, 201, 92, 23, 188, 159)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1_value_aux_2 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1_value_aux_1),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2_value),LEAN_SCALAR_PTR_LITERAL(252, 225, 247, 249, 114, 131, 135, 109)}};
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1_value_aux_2),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__0_value),LEAN_SCALAR_PTR_LITERAL(194, 61, 75, 63, 20, 229, 120, 81)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___boxed(lean_object*);
static const lean_string_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 45, .m_capacity = 45, .m_length = 44, .m_data = "Elaborator for the `calc` term mode variant."};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3___closed__0 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3___closed__0_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3___boxed(lean_object*);
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(116) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__0 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__0_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(121) << 1) | 1)),((lean_object*)(((size_t)(15) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__1 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__1_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__0_value),((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__1_value),((lean_object*)(((size_t)(15) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__2 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__2_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(116) << 1) | 1)),((lean_object*)(((size_t)(4) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__3 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__3_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(116) << 1) | 1)),((lean_object*)(((size_t)(12) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__4 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__4_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*4 + 0, .m_other = 4, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__3_value),((lean_object*)(((size_t)(4) << 1) | 1)),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__4_value),((lean_object*)(((size_t)(12) << 1) | 1))}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__5 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__5_value;
static const lean_ctor_object l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__2_value),((lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__5_value)}};
static const lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__6 = (const lean_object*)&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__6_value;
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5();
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___boxed(lean_object*);
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_getCalcRelation_x3f___redArg(lean_object* v_e_1_){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; uint8_t v___x_5_; 
v___x_3_ = l_Lean_Expr_getAppNumArgs(v_e_1_);
v___x_4_ = lean_unsigned_to_nat(2u);
v___x_5_ = lean_nat_dec_lt(v___x_3_, v___x_4_);
lean_dec(v___x_3_);
if (v___x_5_ == 0)
{
lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; lean_object* v___x_11_; lean_object* v___x_12_; uint8_t v_tag_13_; 
v___x_6_ = l_Lean_Expr_appFn_x21(v_e_1_);
v___x_7_ = l_Lean_Expr_appFn_x21(v___x_6_);
v___x_8_ = l_Lean_Expr_appArg_x21(v___x_6_);
lean_dec_ref(v___x_6_);
v___x_9_ = l_Lean_Expr_appArg_x21(v_e_1_);
v___x_10_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_8_);
lean_ctor_set(v___x_10_, 1, v___x_9_);
v___x_11_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_11_, 0, v___x_7_);
lean_ctor_set(v___x_11_, 1, v___x_10_);
v___x_12_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_12_, 0, v___x_11_);
v_tag_13_ = 0;
struct lean_results_1 _res = {v___x_12_, v_tag_13_};
return _res;
}
else
{
lean_object* v___x_14_; uint8_t v_tag_15_; 
v___x_14_ = lean_box(0);
v_tag_15_ = 0;
struct lean_results_1 _res = {v___x_14_, v_tag_15_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_getCalcRelation_x3f___redArg___boxed(lean_object* v_e_16_, lean_object* v_a_17_){
_start:
{
lean_object* v_res_18_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v_e_16_);
v_res_18_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_18_, 0, _res.v0);
}
lean_dec_ref(v_e_16_);
return v_res_18_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_getCalcRelation_x3f(lean_object* v_e_19_, lean_object* v_a_20_, lean_object* v_a_21_, lean_object* v_a_22_, lean_object* v_a_23_){
_start:
{
return l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v_e_19_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_getCalcRelation_x3f___boxed(lean_object* v_e_27_, lean_object* v_a_28_, lean_object* v_a_29_, lean_object* v_a_30_, lean_object* v_a_31_, lean_object* v_a_32_){
_start:
{
lean_object* v_res_33_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f(v_e_27_, v_a_28_, v_a_29_, v_a_30_, v_a_31_);
v_res_33_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_33_, 0, _res.v0);
}
lean_dec(v_a_31_);
lean_dec_ref(v_a_30_);
lean_dec(v_a_29_);
lean_dec_ref(v_a_28_);
lean_dec_ref(v_e_27_);
return v_res_33_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg___lam__0(lean_object* v_k_34_, lean_object* v_b_35_, lean_object* v_c_36_, lean_object* v___y_37_, lean_object* v___y_38_, lean_object* v___y_39_, lean_object* v___y_40_){
_start:
{
lean_object* v___x_42_; 
lean_inc(v___y_40_);
lean_inc_ref(v___y_39_);
lean_inc(v___y_38_);
lean_inc_ref(v___y_37_);
v___x_42_ = lean_apply_7(v_k_34_, v_b_35_, v_c_36_, v___y_37_, v___y_38_, v___y_39_, v___y_40_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_42_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_42_);
lean_dec_ref(v___x_42_);
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg___lam__0___boxed(lean_object* v_k_43_, lean_object* v_b_44_, lean_object* v_c_45_, lean_object* v___y_46_, lean_object* v___y_47_, lean_object* v___y_48_, lean_object* v___y_49_, lean_object* v___y_50_){
_start:
{
lean_object* v_res_51_; 
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg___lam__0(v_k_43_, v_b_44_, v_c_45_, v___y_46_, v___y_47_, v___y_48_, v___y_49_);
v_res_51_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_51_, 0, _res.v0);
}
lean_dec(v___y_49_);
lean_dec_ref(v___y_48_);
lean_dec(v___y_47_);
lean_dec_ref(v___y_46_);
return v_res_51_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg(lean_object* v_type_52_, lean_object* v_k_53_, uint8_t v_cleanupAnnotations_54_, uint8_t v_whnfType_55_, lean_object* v___y_56_, lean_object* v___y_57_, lean_object* v___y_58_, lean_object* v___y_59_){
_start:
{
lean_object* v___f_61_; lean_object* v___y_62_; uint8_t v___y_63_; 
v___f_61_ = lean_alloc_closure((void*)(l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg___lam__0___boxed), 8, 1);
lean_closure_set(v___f_61_, 0, v_k_53_);
{
struct lean_results_1 _res = l___private_Lean_Meta_Basic_0__Lean_Meta_forallTelescopeReducingImp(lean_box(0), v_type_52_, v___f_61_, v_cleanupAnnotations_54_, v_whnfType_55_, v___y_56_, v___y_57_, v___y_58_, v___y_59_);
v___y_62_ = _res.v0;
v___y_63_ = _res.v1;
}
if (v___y_63_ == 0)
{
uint8_t v_tag_64_; 
v_tag_64_ = 0;
struct lean_results_1 _res = {v___y_62_, v_tag_64_};
return _res;
}
else
{
uint8_t v_tag_65_; 
v_tag_65_ = 1;
struct lean_results_1 _res = {v___y_62_, v_tag_65_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg___boxed(lean_object* v_type_66_, lean_object* v_k_67_, lean_object* v_cleanupAnnotations_68_, lean_object* v_whnfType_69_, lean_object* v___y_70_, lean_object* v___y_71_, lean_object* v___y_72_, lean_object* v___y_73_, lean_object* v___y_74_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_75_; uint8_t v_whnfType_boxed_76_; lean_object* v_res_77_; 
v_cleanupAnnotations_boxed_75_ = lean_unbox(v_cleanupAnnotations_68_);
v_whnfType_boxed_76_ = lean_unbox(v_whnfType_69_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg(v_type_66_, v_k_67_, v_cleanupAnnotations_boxed_75_, v_whnfType_boxed_76_, v___y_70_, v___y_71_, v___y_72_, v___y_73_);
v_res_77_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_77_, 0, _res.v0);
}
lean_dec(v___y_73_);
lean_dec_ref(v___y_72_);
lean_dec(v___y_71_);
lean_dec_ref(v___y_70_);
return v_res_77_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1(lean_object* v_00_u03b1_78_, lean_object* v_type_79_, lean_object* v_k_80_, uint8_t v_cleanupAnnotations_81_, uint8_t v_whnfType_82_, lean_object* v___y_83_, lean_object* v___y_84_, lean_object* v___y_85_, lean_object* v___y_86_){
_start:
{
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg(v_type_79_, v_k_80_, v_cleanupAnnotations_81_, v_whnfType_82_, v___y_83_, v___y_84_, v___y_85_, v___y_86_);
}
}
LEAN_EXPORT lean_object* l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___boxed(lean_object* v_00_u03b1_90_, lean_object* v_type_91_, lean_object* v_k_92_, lean_object* v_cleanupAnnotations_93_, lean_object* v_whnfType_94_, lean_object* v___y_95_, lean_object* v___y_96_, lean_object* v___y_97_, lean_object* v___y_98_, lean_object* v___y_99_){
_start:
{
uint8_t v_cleanupAnnotations_boxed_100_; uint8_t v_whnfType_boxed_101_; lean_object* v_res_102_; 
v_cleanupAnnotations_boxed_100_ = lean_unbox(v_cleanupAnnotations_93_);
v_whnfType_boxed_101_ = lean_unbox(v_whnfType_94_);
{
struct lean_results_1 _res = l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1(v_00_u03b1_90_, v_type_91_, v_k_92_, v_cleanupAnnotations_boxed_100_, v_whnfType_boxed_101_, v___y_95_, v___y_96_, v___y_97_, v___y_98_);
v_res_102_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_102_, 0, _res.v0);
}
lean_dec(v___y_98_);
lean_dec_ref(v___y_97_);
lean_dec(v___y_96_);
lean_dec_ref(v___y_95_);
return v_res_102_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0_spec__0(lean_object* v_msgData_103_, lean_object* v___y_104_, lean_object* v___y_105_, lean_object* v___y_106_, lean_object* v___y_107_){
_start:
{
lean_object* v___x_109_; lean_object* v_env_110_; uint8_t v___x_111_; lean_object* v_env_112_; lean_object* v___x_113_; lean_object* v_toCold_114_; lean_object* v_mctx_115_; lean_object* v_lctx_116_; lean_object* v_options_117_; lean_object* v___x_118_; lean_object* v___x_119_; uint8_t v_tag_120_; 
v___x_109_ = lean_st_ref_get(v___y_107_);
v_env_110_ = lean_ctor_get(v___x_109_, 0);
lean_inc_ref(v_env_110_);
lean_dec(v___x_109_);
v___x_111_ = 0;
v_env_112_ = l_Lean_Environment_setRecordingDeps(v_env_110_, v___x_111_);
v___x_113_ = lean_st_ref_get(v___y_105_);
v_toCold_114_ = lean_ctor_get(v___y_106_, 0);
v_mctx_115_ = lean_ctor_get(v___x_113_, 0);
lean_inc_ref(v_mctx_115_);
lean_dec(v___x_113_);
v_lctx_116_ = lean_ctor_get(v___y_104_, 2);
v_options_117_ = lean_ctor_get(v_toCold_114_, 2);
lean_inc_ref(v_options_117_);
lean_inc_ref(v_lctx_116_);
v___x_118_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_118_, 0, v_env_112_);
lean_ctor_set(v___x_118_, 1, v_mctx_115_);
lean_ctor_set(v___x_118_, 2, v_lctx_116_);
lean_ctor_set(v___x_118_, 3, v_options_117_);
v___x_119_ = lean_alloc_ctor(4, 2, 0);
lean_ctor_set(v___x_119_, 0, v___x_118_);
lean_ctor_set(v___x_119_, 1, v_msgData_103_);
v_tag_120_ = 0;
struct lean_results_1 _res = {v___x_119_, v_tag_120_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0_spec__0___boxed(lean_object* v_msgData_121_, lean_object* v___y_122_, lean_object* v___y_123_, lean_object* v___y_124_, lean_object* v___y_125_, lean_object* v___y_126_){
_start:
{
lean_object* v_res_127_; 
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0_spec__0(v_msgData_121_, v___y_122_, v___y_123_, v___y_124_, v___y_125_);
v_res_127_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_127_, 0, _res.v0);
}
lean_dec(v___y_125_);
lean_dec_ref(v___y_124_);
lean_dec(v___y_123_);
lean_dec_ref(v___y_122_);
return v_res_127_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg(lean_object* v_msg_128_, lean_object* v___y_129_, lean_object* v___y_130_, lean_object* v___y_131_, lean_object* v___y_132_){
_start:
{
lean_object* v_ref_134_; lean_object* v___y_135_; uint8_t v___y_136_; lean_object* v___x_137_; uint8_t v_tag_138_; 
v_ref_134_ = lean_ctor_get(v___y_131_, 2);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0_spec__0(v_msg_128_, v___y_129_, v___y_130_, v___y_131_, v___y_132_);
v___y_135_ = _res.v0;
v___y_136_ = _res.v1;
}
lean_inc(v_ref_134_);
v___x_137_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_137_, 0, v_ref_134_);
lean_ctor_set(v___x_137_, 1, v___y_135_);
v_tag_138_ = 1;
struct lean_results_1 _res = {v___x_137_, v_tag_138_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg___boxed(lean_object* v_msg_139_, lean_object* v___y_140_, lean_object* v___y_141_, lean_object* v___y_142_, lean_object* v___y_143_, lean_object* v___y_144_){
_start:
{
lean_object* v_res_145_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg(v_msg_139_, v___y_140_, v___y_141_, v___y_142_, v___y_143_);
v_res_145_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_145_, 0, _res.v0);
}
lean_dec(v___y_143_);
lean_dec_ref(v___y_142_);
lean_dec(v___y_141_);
lean_dec_ref(v___y_140_);
return v_res_145_;
}
}
static lean_object* _init_l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__1(void){
_start:
{
lean_object* v___x_147_; lean_object* v___x_148_; 
v___x_147_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__0));
v___x_148_ = l_Lean_stringToMessageData(v___x_147_);
return v___x_148_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0(lean_object* v_a_149_, lean_object* v_x_150_, lean_object* v_sort_151_, lean_object* v___y_152_, lean_object* v___y_153_, lean_object* v___y_154_, lean_object* v___y_155_){
_start:
{
lean_object* v___x_157_; 
v___x_157_ = lean_whnf(v_sort_151_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
if (lean_ptr_tag(v___x_157_) == 0)
{
lean_object* v_a_158_; 
v_a_158_ = lean_ctor_get(v___x_157_, 0);
lean_inc(v_a_158_);
lean_dec_ref_known(v___x_157_, 1);
if (lean_obj_tag(v_a_158_) == 3)
{
lean_object* v_u_159_; uint8_t v_tag_160_; 
lean_dec_ref(v_a_149_);
v_u_159_ = lean_ctor_get(v_a_158_, 0);
lean_inc(v_u_159_);
lean_dec_ref_known(v_a_158_, 1);
v_tag_160_ = 0;
struct lean_results_1 _res = {v_u_159_, v_tag_160_};
return _res;
}
else
{
lean_object* v___x_161_; lean_object* v___x_162_; lean_object* v___x_163_; 
lean_dec(v_a_158_);
v___x_161_ = lean_obj_once(&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__1, &l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__1_once, _init_l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___closed__1);
v___x_162_ = l_Lean_indentExpr(v_a_149_);
v___x_163_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_163_, 0, v___x_161_);
lean_ctor_set(v___x_163_, 1, v___x_162_);
return l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg(v___x_163_, v___y_152_, v___y_153_, v___y_154_, v___y_155_);
}
}
else
{
lean_object* v_a_166_; uint8_t v_tag_167_; 
lean_dec_ref(v_a_149_);
v_a_166_ = lean_ctor_get(v___x_157_, 0);
lean_inc(v_a_166_);
lean_dec_ref_known(v___x_157_, 1);
v_tag_167_ = 1;
struct lean_results_1 _res = {v_a_166_, v_tag_167_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___boxed(lean_object* v_a_168_, lean_object* v_x_169_, lean_object* v_sort_170_, lean_object* v___y_171_, lean_object* v___y_172_, lean_object* v___y_173_, lean_object* v___y_174_, lean_object* v___y_175_){
_start:
{
lean_object* v_res_176_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0(v_a_168_, v_x_169_, v_sort_170_, v___y_171_, v___y_172_, v___y_173_, v___y_174_);
v_res_176_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_176_, 0, _res.v0);
}
lean_dec(v___y_174_);
lean_dec_ref(v___y_173_);
lean_dec(v___y_172_);
lean_dec_ref(v___y_171_);
lean_dec_ref(v_x_169_);
return v_res_176_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv(lean_object* v_r_177_, lean_object* v_a_178_, lean_object* v_a_179_, lean_object* v_a_180_, lean_object* v_a_181_){
_start:
{
lean_object* v___x_183_; 
v___x_183_ = lean_infer_type(v_r_177_, v_a_178_, v_a_179_, v_a_180_, v_a_181_);
if (lean_ptr_tag(v___x_183_) == 0)
{
lean_object* v_a_184_; lean_object* v___f_185_; uint8_t v___x_186_; 
v_a_184_ = lean_ctor_get(v___x_183_, 0);
lean_inc_n(v_a_184_, 2);
lean_dec_ref_known(v___x_183_, 1);
v___f_185_ = lean_alloc_closure((void*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___lam__0___boxed), 8, 1);
lean_closure_set(v___f_185_, 0, v_a_184_);
v___x_186_ = 0;
return l_Lean_Meta_forallTelescopeReducing___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__1___redArg(v_a_184_, v___f_185_, v___x_186_, v___x_186_, v_a_178_, v_a_179_, v_a_180_, v_a_181_);
}
else
{
lean_object* v_a_189_; uint8_t v_tag_190_; 
v_a_189_ = lean_ctor_get(v___x_183_, 0);
lean_inc(v_a_189_);
lean_dec_ref_known(v___x_183_, 1);
v_tag_190_ = 1;
struct lean_results_1 _res = {v_a_189_, v_tag_190_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv___boxed(lean_object* v_r_191_, lean_object* v_a_192_, lean_object* v_a_193_, lean_object* v_a_194_, lean_object* v_a_195_, lean_object* v_a_196_){
_start:
{
lean_object* v_res_197_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv(v_r_191_, v_a_192_, v_a_193_, v_a_194_, v_a_195_);
v_res_197_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_197_, 0, _res.v0);
}
lean_dec(v_a_195_);
lean_dec_ref(v_a_194_);
lean_dec(v_a_193_);
lean_dec_ref(v_a_192_);
return v_res_197_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0(lean_object* v_00_u03b1_198_, lean_object* v_msg_199_, lean_object* v___y_200_, lean_object* v___y_201_, lean_object* v___y_202_, lean_object* v___y_203_){
_start:
{
return l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg(v_msg_199_, v___y_200_, v___y_201_, v___y_202_, v___y_203_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___boxed(lean_object* v_00_u03b1_207_, lean_object* v_msg_208_, lean_object* v___y_209_, lean_object* v___y_210_, lean_object* v___y_211_, lean_object* v___y_212_, lean_object* v___y_213_){
_start:
{
lean_object* v_res_214_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0(v_00_u03b1_207_, v_msg_208_, v___y_209_, v___y_210_, v___y_211_, v___y_212_);
v_res_214_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_214_, 0, _res.v0);
}
lean_dec(v___y_212_);
lean_dec_ref(v___y_211_);
lean_dec(v___y_210_);
lean_dec_ref(v___y_209_);
return v_res_214_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg(lean_object* v_e_215_, lean_object* v___y_216_){
_start:
{
uint8_t v___x_218_; 
v___x_218_ = l_Lean_Expr_hasMVar(v_e_215_);
if (v___x_218_ == 0)
{
uint8_t v_tag_219_; 
v_tag_219_ = 0;
struct lean_results_1 _res = {v_e_215_, v_tag_219_};
return _res;
}
else
{
lean_object* v___x_220_; lean_object* v_mctx_221_; lean_object* v___x_222_; lean_object* v_fst_223_; lean_object* v_snd_224_; lean_object* v___x_225_; lean_object* v_cache_226_; lean_object* v_zetaDeltaFVarIds_227_; lean_object* v_postponed_228_; lean_object* v_diag_229_; lean_object* v___x_231_; uint8_t v_isShared_232_; uint8_t v_isSharedCheck_238_; 
v___x_220_ = lean_st_ref_get(v___y_216_);
v_mctx_221_ = lean_ctor_get(v___x_220_, 0);
lean_inc_ref(v_mctx_221_);
lean_dec(v___x_220_);
v___x_222_ = l_Lean_instantiateExprMVars___at___00Lean_instantiateMVarsCore_spec__0(v_e_215_, v_mctx_221_);
v_fst_223_ = lean_ctor_get(v___x_222_, 0);
lean_inc(v_fst_223_);
v_snd_224_ = lean_ctor_get(v___x_222_, 1);
lean_inc(v_snd_224_);
lean_dec_ref(v___x_222_);
v___x_225_ = lean_st_ref_take(v___y_216_);
v_cache_226_ = lean_ctor_get(v___x_225_, 1);
v_zetaDeltaFVarIds_227_ = lean_ctor_get(v___x_225_, 2);
v_postponed_228_ = lean_ctor_get(v___x_225_, 3);
v_diag_229_ = lean_ctor_get(v___x_225_, 4);
v_isSharedCheck_238_ = !lean_is_exclusive(v___x_225_);
if (v_isSharedCheck_238_ == 0)
{
lean_object* v_unused_239_; 
v_unused_239_ = lean_ctor_get(v___x_225_, 0);
lean_dec(v_unused_239_);
v___x_231_ = v___x_225_;
v_isShared_232_ = v_isSharedCheck_238_;
goto v_resetjp_230_;
}
else
{
lean_inc(v_diag_229_);
lean_inc(v_postponed_228_);
lean_inc(v_zetaDeltaFVarIds_227_);
lean_inc(v_cache_226_);
lean_dec(v___x_225_);
v___x_231_ = lean_box(0);
v_isShared_232_ = v_isSharedCheck_238_;
goto v_resetjp_230_;
}
v_resetjp_230_:
{
lean_object* v___x_234_; 
if (v_isShared_232_ == 0)
{
lean_ctor_set(v___x_231_, 0, v_snd_224_);
v___x_234_ = v___x_231_;
goto v_reusejp_233_;
}
else
{
lean_object* v_reuseFailAlloc_237_; 
v_reuseFailAlloc_237_ = lean_alloc_ctor(0, 5, 0);
lean_ctor_set(v_reuseFailAlloc_237_, 0, v_snd_224_);
lean_ctor_set(v_reuseFailAlloc_237_, 1, v_cache_226_);
lean_ctor_set(v_reuseFailAlloc_237_, 2, v_zetaDeltaFVarIds_227_);
lean_ctor_set(v_reuseFailAlloc_237_, 3, v_postponed_228_);
lean_ctor_set(v_reuseFailAlloc_237_, 4, v_diag_229_);
v___x_234_ = v_reuseFailAlloc_237_;
goto v_reusejp_233_;
}
v_reusejp_233_:
{
lean_object* v___x_235_; uint8_t v_tag_236_; 
v___x_235_ = lean_st_ref_put(v___y_216_, v___x_234_);
v_tag_236_ = 0;
struct lean_results_1 _res = {v_fst_223_, v_tag_236_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg___boxed(lean_object* v_e_240_, lean_object* v___y_241_, lean_object* v___y_242_){
_start:
{
lean_object* v_res_243_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg(v_e_240_, v___y_241_);
v_res_243_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_243_, 0, _res.v0);
}
lean_dec(v___y_241_);
return v_res_243_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0(lean_object* v_e_244_, lean_object* v___y_245_, lean_object* v___y_246_, lean_object* v___y_247_, lean_object* v___y_248_){
_start:
{
return l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg(v_e_244_, v___y_246_);
}
}
LEAN_EXPORT lean_object* l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___boxed(lean_object* v_e_252_, lean_object* v___y_253_, lean_object* v___y_254_, lean_object* v___y_255_, lean_object* v___y_256_, lean_object* v___y_257_){
_start:
{
lean_object* v_res_258_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0(v_e_252_, v___y_253_, v___y_254_, v___y_255_, v___y_256_);
v_res_258_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_258_, 0, _res.v0);
}
lean_dec(v___y_256_);
lean_dec_ref(v___y_255_);
lean_dec(v___y_254_);
lean_dec_ref(v___y_253_);
return v_res_258_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1(lean_object* v_msg_260_, lean_object* v___y_261_, lean_object* v___y_262_, lean_object* v___y_263_, lean_object* v___y_264_){
_start:
{
lean_object* v___f_266_; lean_object* v___x_6960__overap_267_; lean_object* v___x_268_; 
v___f_266_ = ((lean_object*)(l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1___closed__0));
v___x_6960__overap_267_ = lean_panic_fn_borrowed(v___f_266_, v_msg_260_);
lean_inc(v___y_264_);
lean_inc_ref(v___y_263_);
lean_inc(v___y_262_);
lean_inc_ref(v___y_261_);
v___x_268_ = lean_apply_5(v___x_6960__overap_267_, v___y_261_, v___y_262_, v___y_263_, v___y_264_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_268_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_268_);
lean_dec_ref(v___x_268_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1___boxed(lean_object* v_msg_269_, lean_object* v___y_270_, lean_object* v___y_271_, lean_object* v___y_272_, lean_object* v___y_273_, lean_object* v___y_274_){
_start:
{
lean_object* v_res_275_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1(v_msg_269_, v___y_270_, v___y_271_, v___y_272_, v___y_273_);
v_res_275_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_275_, 0, _res.v0);
}
lean_dec(v___y_273_);
lean_dec_ref(v___y_272_);
lean_dec(v___y_271_);
lean_dec_ref(v___y_270_);
return v_res_275_;
}
}
static lean_object* _init_l_Lean_Elab_Term_mkCalcTrans___closed__5(void){
_start:
{
lean_object* v___x_284_; lean_object* v___x_285_; 
v___x_284_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__4));
v___x_285_ = l_Lean_stringToMessageData(v___x_284_);
return v___x_285_;
}
}
static lean_object* _init_l_Lean_Elab_Term_mkCalcTrans___closed__7(void){
_start:
{
lean_object* v___x_287_; lean_object* v___x_288_; 
v___x_287_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__6));
v___x_288_ = l_Lean_stringToMessageData(v___x_287_);
return v___x_288_;
}
}
static lean_object* _init_l_Lean_Elab_Term_mkCalcTrans___closed__11(void){
_start:
{
lean_object* v___x_292_; lean_object* v___x_293_; lean_object* v___x_294_; lean_object* v___x_295_; lean_object* v___x_296_; lean_object* v___x_297_; 
v___x_292_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__10));
v___x_293_ = lean_unsigned_to_nat(72u);
v___x_294_ = lean_unsigned_to_nat(35u);
v___x_295_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__9));
v___x_296_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__8));
v___x_297_ = l_mkPanicMessageWithDecl(v___x_296_, v___x_295_, v___x_294_, v___x_293_, v___x_292_);
return v___x_297_;
}
}
static lean_object* _init_l_Lean_Elab_Term_mkCalcTrans___closed__12(void){
_start:
{
lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; 
v___x_298_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__10));
v___x_299_ = lean_unsigned_to_nat(53u);
v___x_300_ = lean_unsigned_to_nat(34u);
v___x_301_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__9));
v___x_302_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__8));
v___x_303_ = l_mkPanicMessageWithDecl(v___x_302_, v___x_301_, v___x_300_, v___x_299_, v___x_298_);
return v___x_303_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkCalcTrans(lean_object* v_result_304_, lean_object* v_resultType_305_, lean_object* v_step_306_, lean_object* v_stepType_307_, lean_object* v_a_308_, lean_object* v_a_309_, lean_object* v_a_310_, lean_object* v_a_311_){
_start:
{
lean_object* v___y_313_; uint8_t v___y_314_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v_resultType_305_);
v___y_313_ = _res.v0;
v___y_314_ = _res.v1;
}
if (lean_obj_tag(v___y_313_) == 1)
{
lean_object* v_val_315_; lean_object* v_snd_316_; lean_object* v_fst_317_; lean_object* v___x_319_; uint8_t v_isShared_320_; uint8_t v_isSharedCheck_469_; 
v_val_315_ = lean_ctor_get(v___y_313_, 0);
lean_inc(v_val_315_);
lean_dec_ref_known(v___y_313_, 1);
v_snd_316_ = lean_ctor_get(v_val_315_, 1);
v_fst_317_ = lean_ctor_get(v_val_315_, 0);
v_isSharedCheck_469_ = !lean_is_exclusive(v_val_315_);
if (v_isSharedCheck_469_ == 0)
{
v___x_319_ = v_val_315_;
v_isShared_320_ = v_isSharedCheck_469_;
goto v_resetjp_318_;
}
else
{
lean_inc(v_snd_316_);
lean_inc(v_fst_317_);
lean_dec(v_val_315_);
v___x_319_ = lean_box(0);
v_isShared_320_ = v_isSharedCheck_469_;
goto v_resetjp_318_;
}
v_resetjp_318_:
{
lean_object* v_fst_321_; lean_object* v_snd_322_; lean_object* v___x_324_; uint8_t v_isShared_325_; uint8_t v_isSharedCheck_468_; 
v_fst_321_ = lean_ctor_get(v_snd_316_, 0);
v_snd_322_ = lean_ctor_get(v_snd_316_, 1);
v_isSharedCheck_468_ = !lean_is_exclusive(v_snd_316_);
if (v_isSharedCheck_468_ == 0)
{
v___x_324_ = v_snd_316_;
v_isShared_325_ = v_isSharedCheck_468_;
goto v_resetjp_323_;
}
else
{
lean_inc(v_snd_322_);
lean_inc(v_fst_321_);
lean_dec(v_snd_316_);
v___x_324_ = lean_box(0);
v_isShared_325_ = v_isSharedCheck_468_;
goto v_resetjp_323_;
}
v_resetjp_323_:
{
lean_object* v___y_326_; uint8_t v___y_327_; lean_object* v___y_328_; uint8_t v___y_329_; 
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg(v_stepType_307_, v_a_309_);
v___y_326_ = _res.v0;
v___y_327_ = _res.v1;
}
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v___y_326_);
v___y_328_ = _res.v0;
v___y_329_ = _res.v1;
}
lean_dec(v___y_326_);
if (lean_obj_tag(v___y_328_) == 1)
{
lean_object* v_val_330_; lean_object* v___x_332_; uint8_t v_isShared_333_; uint8_t v_isSharedCheck_464_; 
v_val_330_ = lean_ctor_get(v___y_328_, 0);
v_isSharedCheck_464_ = !lean_is_exclusive(v___y_328_);
if (v_isSharedCheck_464_ == 0)
{
v___x_332_ = v___y_328_;
v_isShared_333_ = v_isSharedCheck_464_;
goto v_resetjp_331_;
}
else
{
lean_inc(v_val_330_);
lean_dec(v___y_328_);
v___x_332_ = lean_box(0);
v_isShared_333_ = v_isSharedCheck_464_;
goto v_resetjp_331_;
}
v_resetjp_331_:
{
lean_object* v_snd_334_; lean_object* v_fst_335_; lean_object* v___x_337_; uint8_t v_isShared_338_; uint8_t v_isSharedCheck_463_; 
v_snd_334_ = lean_ctor_get(v_val_330_, 1);
v_fst_335_ = lean_ctor_get(v_val_330_, 0);
v_isSharedCheck_463_ = !lean_is_exclusive(v_val_330_);
if (v_isSharedCheck_463_ == 0)
{
v___x_337_ = v_val_330_;
v_isShared_338_ = v_isSharedCheck_463_;
goto v_resetjp_336_;
}
else
{
lean_inc(v_snd_334_);
lean_inc(v_fst_335_);
lean_dec(v_val_330_);
v___x_337_ = lean_box(0);
v_isShared_338_ = v_isSharedCheck_463_;
goto v_resetjp_336_;
}
v_resetjp_336_:
{
lean_object* v_snd_339_; lean_object* v___x_341_; uint8_t v_isShared_342_; uint8_t v_isSharedCheck_461_; 
v_snd_339_ = lean_ctor_get(v_snd_334_, 1);
v_isSharedCheck_461_ = !lean_is_exclusive(v_snd_334_);
if (v_isSharedCheck_461_ == 0)
{
lean_object* v_unused_462_; 
v_unused_462_ = lean_ctor_get(v_snd_334_, 0);
lean_dec(v_unused_462_);
v___x_341_ = v_snd_334_;
v_isShared_342_ = v_isSharedCheck_461_;
goto v_resetjp_340_;
}
else
{
lean_inc(v_snd_339_);
lean_dec(v_snd_334_);
v___x_341_ = lean_box(0);
v_isShared_342_ = v_isSharedCheck_461_;
goto v_resetjp_340_;
}
v_resetjp_340_:
{
lean_object* v___y_343_; uint8_t v___y_344_; 
lean_inc(v_fst_317_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv(v_fst_317_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_343_ = _res.v0;
v___y_344_ = _res.v1;
}
if (v___y_344_ == 0)
{
lean_object* v___y_345_; uint8_t v___y_346_; 
lean_inc(v_fst_335_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv(v_fst_335_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_345_ = _res.v0;
v___y_346_ = _res.v1;
}
if (v___y_346_ == 0)
{
lean_object* v___x_347_; 
lean_inc(v_fst_321_);
v___x_347_ = lean_infer_type(v_fst_321_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
if (lean_ptr_tag(v___x_347_) == 0)
{
lean_object* v_a_348_; lean_object* v___x_349_; 
v_a_348_ = lean_ctor_get(v___x_347_, 0);
lean_inc(v_a_348_);
lean_dec_ref_known(v___x_347_, 1);
lean_inc(v_snd_322_);
v___x_349_ = lean_infer_type(v_snd_322_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
if (lean_ptr_tag(v___x_349_) == 0)
{
lean_object* v_a_350_; lean_object* v___x_351_; 
v_a_350_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_a_350_);
lean_dec_ref_known(v___x_349_, 1);
lean_inc(v_snd_339_);
v___x_351_ = lean_infer_type(v_snd_339_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
if (lean_ptr_tag(v___x_351_) == 0)
{
lean_object* v_a_352_; lean_object* v___y_353_; uint8_t v___y_354_; 
v_a_352_ = lean_ctor_get(v___x_351_, 0);
lean_inc(v_a_352_);
lean_dec_ref_known(v___x_351_, 1);
lean_inc(v_a_348_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_348_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_353_ = _res.v0;
v___y_354_ = _res.v1;
}
if (v___y_354_ == 0)
{
lean_object* v___y_355_; uint8_t v___y_356_; 
lean_inc(v_a_350_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_350_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_355_ = _res.v0;
v___y_356_ = _res.v1;
}
if (v___y_356_ == 0)
{
lean_object* v___y_357_; uint8_t v___y_358_; 
lean_inc(v_a_352_);
{
struct lean_results_1 _res = l_Lean_Meta_getLevel(v_a_352_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_357_ = _res.v0;
v___y_358_ = _res.v1;
}
if (v___y_358_ == 0)
{
lean_object* v___y_359_; uint8_t v___y_360_; 
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshLevelMVar(v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_359_ = _res.v0;
v___y_360_ = _res.v1;
}
if (v___y_360_ == 0)
{
lean_object* v___x_361_; lean_object* v___y_362_; uint8_t v___y_363_; 
lean_inc(v___y_359_);
v___x_361_ = l_Lean_mkSort(v___y_359_);
lean_inc(v_a_352_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_a_352_, v___x_361_, v_a_310_, v_a_311_);
v___y_362_ = _res.v0;
v___y_363_ = _res.v1;
}
if (v___y_363_ == 0)
{
lean_object* v___y_364_; uint8_t v___y_365_; 
lean_inc(v_a_348_);
{
struct lean_results_1 _res = l_Lean_mkArrow(v_a_348_, v___y_362_, v_a_310_, v_a_311_);
v___y_364_ = _res.v0;
v___y_365_ = _res.v1;
}
if (v___y_365_ == 0)
{
lean_object* v___x_367_; 
if (v_isShared_333_ == 0)
{
lean_ctor_set(v___x_332_, 0, v___y_364_);
v___x_367_ = v___x_332_;
goto v_reusejp_366_;
}
else
{
lean_object* v_reuseFailAlloc_446_; 
v_reuseFailAlloc_446_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_446_, 0, v___y_364_);
v___x_367_ = v_reuseFailAlloc_446_;
goto v_reusejp_366_;
}
v_reusejp_366_:
{
uint8_t v___x_368_; lean_object* v___x_369_; lean_object* v___y_370_; uint8_t v___y_371_; 
v___x_368_ = 0;
v___x_369_ = lean_box(0);
{
struct lean_results_1 _res = l_Lean_Meta_mkFreshExprMVar(v___x_367_, v___x_368_, v___x_369_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_370_ = _res.v0;
v___y_371_ = _res.v1;
}
if (v___y_371_ == 0)
{
lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_375_; 
v___x_372_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__1));
v___x_373_ = lean_box(0);
if (v_isShared_338_ == 0)
{
lean_ctor_set_tag(v___x_337_, 1);
lean_ctor_set(v___x_337_, 1, v___x_373_);
lean_ctor_set(v___x_337_, 0, v___y_357_);
v___x_375_ = v___x_337_;
goto v_reusejp_374_;
}
else
{
lean_object* v_reuseFailAlloc_444_; 
v_reuseFailAlloc_444_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_444_, 0, v___y_357_);
lean_ctor_set(v_reuseFailAlloc_444_, 1, v___x_373_);
v___x_375_ = v_reuseFailAlloc_444_;
goto v_reusejp_374_;
}
v_reusejp_374_:
{
lean_object* v___x_377_; 
if (v_isShared_325_ == 0)
{
lean_ctor_set_tag(v___x_324_, 1);
lean_ctor_set(v___x_324_, 1, v___x_375_);
lean_ctor_set(v___x_324_, 0, v___y_355_);
v___x_377_ = v___x_324_;
goto v_reusejp_376_;
}
else
{
lean_object* v_reuseFailAlloc_443_; 
v_reuseFailAlloc_443_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_443_, 0, v___y_355_);
lean_ctor_set(v_reuseFailAlloc_443_, 1, v___x_375_);
v___x_377_ = v_reuseFailAlloc_443_;
goto v_reusejp_376_;
}
v_reusejp_376_:
{
lean_object* v___x_379_; 
if (v_isShared_320_ == 0)
{
lean_ctor_set_tag(v___x_319_, 1);
lean_ctor_set(v___x_319_, 1, v___x_377_);
lean_ctor_set(v___x_319_, 0, v___y_353_);
v___x_379_ = v___x_319_;
goto v_reusejp_378_;
}
else
{
lean_object* v_reuseFailAlloc_442_; 
v_reuseFailAlloc_442_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_442_, 0, v___y_353_);
lean_ctor_set(v_reuseFailAlloc_442_, 1, v___x_377_);
v___x_379_ = v_reuseFailAlloc_442_;
goto v_reusejp_378_;
}
v_reusejp_378_:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___y_394_; uint8_t v___y_395_; 
v___x_380_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_380_, 0, v___y_359_);
lean_ctor_set(v___x_380_, 1, v___x_379_);
v___x_381_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_381_, 0, v___y_345_);
lean_ctor_set(v___x_381_, 1, v___x_380_);
v___x_382_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_382_, 0, v___y_343_);
lean_ctor_set(v___x_382_, 1, v___x_381_);
lean_inc_ref(v___x_382_);
v___x_383_ = l_Lean_mkConst(v___x_372_, v___x_382_);
v___x_384_ = lean_unsigned_to_nat(6u);
v___x_385_ = lean_mk_empty_array_with_capacity(v___x_384_);
lean_inc(v_a_348_);
v___x_386_ = lean_array_push(v___x_385_, v_a_348_);
lean_inc(v_a_350_);
v___x_387_ = lean_array_push(v___x_386_, v_a_350_);
lean_inc(v_a_352_);
v___x_388_ = lean_array_push(v___x_387_, v_a_352_);
lean_inc(v_fst_317_);
v___x_389_ = lean_array_push(v___x_388_, v_fst_317_);
lean_inc(v_fst_335_);
v___x_390_ = lean_array_push(v___x_389_, v_fst_335_);
lean_inc(v___y_370_);
v___x_391_ = lean_array_push(v___x_390_, v___y_370_);
v___x_392_ = l_Lean_mkAppN(v___x_383_, v___x_391_);
lean_dec_ref(v___x_391_);
v___x_393_ = lean_box(0);
lean_inc_ref(v___x_392_);
{
struct lean_results_1 _res = l_Lean_Meta_trySynthInstance(v___x_392_, v___x_393_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_394_ = _res.v0;
v___y_395_ = _res.v1;
}
if (v___y_395_ == 0)
{
if (lean_obj_tag(v___y_394_) == 1)
{
lean_object* v_a_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; lean_object* v___x_401_; lean_object* v___x_402_; lean_object* v___x_403_; lean_object* v___x_404_; lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; 
lean_dec_ref(v___x_392_);
v_a_396_ = lean_ctor_get(v___y_394_, 0);
lean_inc(v_a_396_);
lean_dec_ref_known(v___y_394_, 1);
v___x_397_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__3));
v___x_398_ = l_Lean_mkConst(v___x_397_, v___x_382_);
v___x_399_ = lean_unsigned_to_nat(12u);
v___x_400_ = lean_mk_empty_array_with_capacity(v___x_399_);
v___x_401_ = lean_array_push(v___x_400_, v_a_348_);
v___x_402_ = lean_array_push(v___x_401_, v_a_350_);
v___x_403_ = lean_array_push(v___x_402_, v_a_352_);
v___x_404_ = lean_array_push(v___x_403_, v_fst_317_);
v___x_405_ = lean_array_push(v___x_404_, v_fst_335_);
v___x_406_ = lean_array_push(v___x_405_, v___y_370_);
v___x_407_ = lean_array_push(v___x_406_, v_a_396_);
v___x_408_ = lean_array_push(v___x_407_, v_fst_321_);
v___x_409_ = lean_array_push(v___x_408_, v_snd_322_);
v___x_410_ = lean_array_push(v___x_409_, v_snd_339_);
v___x_411_ = lean_array_push(v___x_410_, v_result_304_);
v___x_412_ = lean_array_push(v___x_411_, v_step_306_);
v___x_413_ = l_Lean_mkAppN(v___x_398_, v___x_412_);
lean_dec_ref(v___x_412_);
lean_inc_ref(v___x_413_);
v___x_414_ = lean_infer_type(v___x_413_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
if (lean_ptr_tag(v___x_414_) == 0)
{
lean_object* v_a_415_; lean_object* v___y_416_; uint8_t v___y_417_; lean_object* v___x_418_; lean_object* v___y_424_; uint8_t v___y_425_; 
v_a_415_ = lean_ctor_get(v___x_414_, 0);
lean_inc(v_a_415_);
lean_dec_ref_known(v___x_414_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg(v_a_415_, v_a_309_);
v___y_416_ = _res.v0;
v___y_417_ = _res.v1;
}
v___x_418_ = l_Lean_Expr_headBeta(v___y_416_);
lean_dec(v___y_416_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v___x_418_);
v___y_424_ = _res.v0;
v___y_425_ = _res.v1;
}
if (!lean_is_scalar(v___y_424_))
{
lean_dec_ref_known(v___y_424_, 1);
goto v___jp_419_;
}
else
{
lean_object* v___x_426_; lean_object* v___x_427_; lean_object* v___x_428_; lean_object* v___y_429_; uint8_t v___y_430_; uint8_t v_tag_431_; 
lean_dec_ref(v___x_413_);
lean_del_object(v___x_341_);
v___x_426_ = lean_obj_once(&l_Lean_Elab_Term_mkCalcTrans___closed__5, &l_Lean_Elab_Term_mkCalcTrans___closed__5_once, _init_l_Lean_Elab_Term_mkCalcTrans___closed__5);
v___x_427_ = l_Lean_indentExpr(v___x_418_);
v___x_428_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_428_, 0, v___x_426_);
lean_ctor_set(v___x_428_, 1, v___x_427_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg(v___x_428_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
v___y_429_ = _res.v0;
v___y_430_ = _res.v1;
}
v_tag_431_ = 1;
struct lean_results_1 _res = {v___y_429_, v_tag_431_};
return _res;
}
v___jp_419_:
{
lean_object* v___x_421_; 
if (v_isShared_342_ == 0)
{
lean_ctor_set(v___x_341_, 1, v___x_418_);
lean_ctor_set(v___x_341_, 0, v___x_413_);
v___x_421_ = v___x_341_;
goto v_reusejp_420_;
}
else
{
lean_object* v_reuseFailAlloc_423_; 
v_reuseFailAlloc_423_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_423_, 0, v___x_413_);
lean_ctor_set(v_reuseFailAlloc_423_, 1, v___x_418_);
v___x_421_ = v_reuseFailAlloc_423_;
goto v_reusejp_420_;
}
v_reusejp_420_:
{
uint8_t v_tag_422_; 
v_tag_422_ = 0;
struct lean_results_1 _res = {v___x_421_, v_tag_422_};
return _res;
}
}
}
else
{
lean_object* v_a_432_; uint8_t v_tag_433_; 
lean_dec_ref(v___x_413_);
lean_del_object(v___x_341_);
v_a_432_ = lean_ctor_get(v___x_414_, 0);
lean_inc(v_a_432_);
lean_dec_ref_known(v___x_414_, 1);
v_tag_433_ = 1;
struct lean_results_1 _res = {v_a_432_, v_tag_433_};
return _res;
}
}
else
{
lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; 
lean_dec(v___y_394_);
lean_dec_ref_known(v___x_382_, 2);
lean_dec(v___y_370_);
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_dec(v_fst_335_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v___x_434_ = lean_obj_once(&l_Lean_Elab_Term_mkCalcTrans___closed__7, &l_Lean_Elab_Term_mkCalcTrans___closed__7_once, _init_l_Lean_Elab_Term_mkCalcTrans___closed__7);
v___x_435_ = l_Lean_indentExpr(v___x_392_);
v___x_436_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_436_, 0, v___x_434_);
lean_ctor_set(v___x_436_, 1, v___x_435_);
v___x_437_ = l_Lean_useDiagnosticMsg;
v___x_438_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_438_, 0, v___x_436_);
lean_ctor_set(v___x_438_, 1, v___x_437_);
return l_Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0___redArg(v___x_438_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
}
}
else
{
uint8_t v_tag_441_; 
lean_dec_ref(v___x_392_);
lean_dec_ref_known(v___x_382_, 2);
lean_dec(v___y_370_);
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_dec(v_fst_335_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_441_ = 1;
struct lean_results_1 _res = {v___y_394_, v_tag_441_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_445_; 
lean_dec(v___y_359_);
lean_dec(v___y_357_);
lean_dec(v___y_355_);
lean_dec(v___y_353_);
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_445_ = 1;
struct lean_results_1 _res = {v___y_370_, v_tag_445_};
return _res;
}
}
}
else
{
uint8_t v_tag_447_; 
lean_dec(v___y_359_);
lean_dec(v___y_357_);
lean_dec(v___y_355_);
lean_dec(v___y_353_);
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_447_ = 1;
struct lean_results_1 _res = {v___y_364_, v_tag_447_};
return _res;
}
}
else
{
uint8_t v_tag_448_; 
lean_dec(v___y_359_);
lean_dec(v___y_357_);
lean_dec(v___y_355_);
lean_dec(v___y_353_);
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_448_ = 1;
struct lean_results_1 _res = {v___y_362_, v_tag_448_};
return _res;
}
}
else
{
uint8_t v_tag_449_; 
lean_dec(v___y_357_);
lean_dec(v___y_355_);
lean_dec(v___y_353_);
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_449_ = 1;
struct lean_results_1 _res = {v___y_359_, v_tag_449_};
return _res;
}
}
else
{
uint8_t v_tag_450_; 
lean_dec(v___y_355_);
lean_dec(v___y_353_);
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_450_ = 1;
struct lean_results_1 _res = {v___y_357_, v_tag_450_};
return _res;
}
}
else
{
uint8_t v_tag_451_; 
lean_dec(v___y_353_);
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_451_ = 1;
struct lean_results_1 _res = {v___y_355_, v_tag_451_};
return _res;
}
}
else
{
uint8_t v_tag_452_; 
lean_dec(v_a_352_);
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_452_ = 1;
struct lean_results_1 _res = {v___y_353_, v_tag_452_};
return _res;
}
}
else
{
lean_object* v_a_453_; uint8_t v_tag_454_; 
lean_dec(v_a_350_);
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_a_453_ = lean_ctor_get(v___x_351_, 0);
lean_inc(v_a_453_);
lean_dec_ref_known(v___x_351_, 1);
v_tag_454_ = 1;
struct lean_results_1 _res = {v_a_453_, v_tag_454_};
return _res;
}
}
else
{
lean_object* v_a_455_; uint8_t v_tag_456_; 
lean_dec(v_a_348_);
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_a_455_ = lean_ctor_get(v___x_349_, 0);
lean_inc(v_a_455_);
lean_dec_ref_known(v___x_349_, 1);
v_tag_456_ = 1;
struct lean_results_1 _res = {v_a_455_, v_tag_456_};
return _res;
}
}
else
{
lean_object* v_a_457_; uint8_t v_tag_458_; 
lean_dec(v___y_345_);
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_a_457_ = lean_ctor_get(v___x_347_, 0);
lean_inc(v_a_457_);
lean_dec_ref_known(v___x_347_, 1);
v_tag_458_ = 1;
struct lean_results_1 _res = {v_a_457_, v_tag_458_};
return _res;
}
}
else
{
uint8_t v_tag_459_; 
lean_dec(v___y_343_);
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_459_ = 1;
struct lean_results_1 _res = {v___y_345_, v_tag_459_};
return _res;
}
}
else
{
uint8_t v_tag_460_; 
lean_del_object(v___x_341_);
lean_dec(v_snd_339_);
lean_del_object(v___x_337_);
lean_dec(v_fst_335_);
lean_del_object(v___x_332_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v_tag_460_ = 1;
struct lean_results_1 _res = {v___y_343_, v_tag_460_};
return _res;
}
}
}
}
}
else
{
lean_object* v___x_465_; 
lean_dec(v___y_328_);
lean_del_object(v___x_324_);
lean_dec(v_snd_322_);
lean_dec(v_fst_321_);
lean_del_object(v___x_319_);
lean_dec(v_fst_317_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v___x_465_ = lean_obj_once(&l_Lean_Elab_Term_mkCalcTrans___closed__11, &l_Lean_Elab_Term_mkCalcTrans___closed__11_once, _init_l_Lean_Elab_Term_mkCalcTrans___closed__11);
return l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1(v___x_465_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
}
}
}
}
else
{
lean_object* v___x_470_; 
lean_dec(v___y_313_);
lean_dec_ref(v_stepType_307_);
lean_dec_ref(v_step_306_);
lean_dec_ref(v_result_304_);
v___x_470_ = lean_obj_once(&l_Lean_Elab_Term_mkCalcTrans___closed__12, &l_Lean_Elab_Term_mkCalcTrans___closed__12_once, _init_l_Lean_Elab_Term_mkCalcTrans___closed__12);
return l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1(v___x_470_, v_a_308_, v_a_309_, v_a_310_, v_a_311_);
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkCalcTrans___boxed(lean_object* v_result_473_, lean_object* v_resultType_474_, lean_object* v_step_475_, lean_object* v_stepType_476_, lean_object* v_a_477_, lean_object* v_a_478_, lean_object* v_a_479_, lean_object* v_a_480_, lean_object* v_a_481_){
_start:
{
lean_object* v_res_482_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCalcTrans(v_result_473_, v_resultType_474_, v_step_475_, v_stepType_476_, v_a_477_, v_a_478_, v_a_479_, v_a_480_);
v_res_482_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_482_, 0, _res.v0);
}
lean_dec(v_a_480_);
lean_dec_ref(v_a_479_);
lean_dec(v_a_478_);
lean_dec_ref(v_a_477_);
lean_dec_ref(v_resultType_474_);
return v_res_482_;
}
}
static lean_object* _init_l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__12(void){
_start:
{
lean_object* v___x_504_; lean_object* v___x_505_; 
v___x_504_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__11));
v___x_505_ = l_String_toRawSubstring_x27(v___x_504_);
return v___x_505_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go(lean_object* v_type_530_, lean_object* v_t_531_, uint8_t v_a_532_, lean_object* v_a_533_, lean_object* v_a_534_, lean_object* v_a_535_, lean_object* v_a_536_, lean_object* v_a_537_, lean_object* v_a_538_){
_start:
{
if (v_a_532_ == 0)
{
lean_object* v___x_540_; lean_object* v___x_541_; uint8_t v_tag_542_; 
lean_dec_ref(v_type_530_);
v___x_540_ = lean_box(v_a_532_);
v___x_541_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_541_, 0, v_t_531_);
lean_ctor_set(v___x_541_, 1, v___x_540_);
v_tag_542_ = 0;
struct lean_results_1 _res = {v___x_541_, v_tag_542_};
return _res;
}
else
{
if (lean_obj_tag(v_t_531_) == 1)
{
lean_object* v_info_543_; lean_object* v_kind_544_; lean_object* v_args_545_; lean_object* v_k_547_; uint8_t v___y_548_; lean_object* v___y_549_; lean_object* v___y_550_; lean_object* v___y_551_; lean_object* v___y_552_; lean_object* v___y_553_; lean_object* v___y_554_; 
v_info_543_ = lean_ctor_get(v_t_531_, 0);
v_kind_544_ = lean_ctor_get(v_t_531_, 1);
v_args_545_ = lean_ctor_get(v_t_531_, 2);
if (lean_obj_tag(v_kind_544_) == 1)
{
lean_object* v_pre_571_; 
v_pre_571_ = lean_ctor_get(v_kind_544_, 0);
if (lean_obj_tag(v_pre_571_) == 1)
{
lean_object* v_pre_572_; 
v_pre_572_ = lean_ctor_get(v_pre_571_, 0);
if (lean_obj_tag(v_pre_572_) == 1)
{
lean_object* v_pre_573_; 
v_pre_573_ = lean_ctor_get(v_pre_572_, 0);
if (lean_obj_tag(v_pre_573_) == 1)
{
lean_object* v_pre_574_; 
v_pre_574_ = lean_ctor_get(v_pre_573_, 0);
if (lean_obj_tag(v_pre_574_) == 0)
{
lean_object* v_str_575_; lean_object* v_str_576_; lean_object* v_str_577_; lean_object* v_str_578_; lean_object* v___x_579_; uint8_t v___x_580_; 
v_str_575_ = lean_ctor_get(v_kind_544_, 1);
v_str_576_ = lean_ctor_get(v_pre_571_, 1);
v_str_577_ = lean_ctor_get(v_pre_572_, 1);
v_str_578_ = lean_ctor_get(v_pre_573_, 1);
v___x_579_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__0));
v___x_580_ = lean_string_dec_eq(v_str_578_, v___x_579_);
if (v___x_580_ == 0)
{
lean_inc_ref(v_kind_544_);
lean_inc_ref(v_args_545_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v_k_547_ = v_kind_544_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
else
{
lean_object* v___x_581_; uint8_t v___x_582_; 
v___x_581_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__1));
v___x_582_ = lean_string_dec_eq(v_str_577_, v___x_581_);
if (v___x_582_ == 0)
{
lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v___x_585_; lean_object* v___x_586_; 
lean_inc_ref(v_str_577_);
lean_inc_ref(v_str_576_);
lean_inc_ref(v_str_575_);
lean_inc(v_pre_574_);
lean_inc_ref(v_args_545_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v___x_583_ = l_Lean_Name_str___override(v_pre_574_, v___x_579_);
v___x_584_ = l_Lean_Name_str___override(v___x_583_, v_str_577_);
v___x_585_ = l_Lean_Name_str___override(v___x_584_, v_str_576_);
v___x_586_ = l_Lean_Name_str___override(v___x_585_, v_str_575_);
v_k_547_ = v___x_586_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
else
{
lean_object* v___x_587_; uint8_t v___x_588_; 
v___x_587_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__2));
v___x_588_ = lean_string_dec_eq(v_str_576_, v___x_587_);
if (v___x_588_ == 0)
{
lean_object* v___x_589_; lean_object* v___x_590_; lean_object* v___x_591_; lean_object* v___x_592_; 
lean_inc_ref(v_str_576_);
lean_inc_ref(v_str_575_);
lean_inc(v_pre_574_);
lean_inc_ref(v_args_545_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v___x_589_ = l_Lean_Name_str___override(v_pre_574_, v___x_579_);
v___x_590_ = l_Lean_Name_str___override(v___x_589_, v___x_581_);
v___x_591_ = l_Lean_Name_str___override(v___x_590_, v_str_576_);
v___x_592_ = l_Lean_Name_str___override(v___x_591_, v_str_575_);
v_k_547_ = v___x_592_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
else
{
lean_object* v___x_593_; uint8_t v___x_594_; 
v___x_593_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__3));
v___x_594_ = lean_string_dec_eq(v_str_575_, v___x_593_);
if (v___x_594_ == 0)
{
lean_object* v___x_595_; lean_object* v___x_596_; lean_object* v___x_597_; lean_object* v___x_598_; 
lean_inc(v_pre_574_);
lean_inc_ref(v_str_575_);
lean_inc_ref(v_args_545_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v___x_595_ = l_Lean_Name_str___override(v_pre_574_, v___x_579_);
v___x_596_ = l_Lean_Name_str___override(v___x_595_, v___x_581_);
v___x_597_ = l_Lean_Name_str___override(v___x_596_, v___x_587_);
v___x_598_ = l_Lean_Name_str___override(v___x_597_, v_str_575_);
v_k_547_ = v___x_598_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
else
{
uint8_t v___x_599_; lean_object* v___y_600_; uint8_t v___y_601_; 
v___x_599_ = 0;
{
struct lean_results_1 _res = l_Lean_Elab_Term_exprToSyntax(v_type_530_, v_a_533_, v_a_534_, v_a_535_, v_a_536_, v_a_537_, v_a_538_);
v___y_600_ = _res.v0;
v___y_601_ = _res.v1;
}
if (v___y_601_ == 0)
{
lean_object* v_toCold_602_; lean_object* v_ref_603_; lean_object* v_quotContext_604_; lean_object* v_currMacroScope_605_; lean_object* v___x_606_; lean_object* v___x_607_; lean_object* v___x_608_; lean_object* v___x_609_; lean_object* v___x_610_; lean_object* v___x_611_; lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; lean_object* v___x_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; uint8_t v_tag_627_; 
v_toCold_602_ = lean_ctor_get(v_a_537_, 0);
v_ref_603_ = lean_ctor_get(v_a_537_, 2);
v_quotContext_604_ = lean_ctor_get(v_toCold_602_, 8);
v_currMacroScope_605_ = lean_ctor_get(v_toCold_602_, 9);
v___x_606_ = l_Lean_SourceInfo_fromRef(v_ref_603_, v___x_599_);
v___x_607_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__5));
v___x_608_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__7));
v___x_609_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__8));
lean_inc_n(v___x_606_, 7);
v___x_610_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_610_, 0, v___x_606_);
lean_ctor_set(v___x_610_, 1, v___x_609_);
v___x_611_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__10));
v___x_612_ = lean_obj_once(&l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__12, &l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__12_once, _init_l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__12);
lean_inc(v_currMacroScope_605_);
lean_inc(v_quotContext_604_);
v___x_613_ = l_Lean_addMacroScope(v_quotContext_604_, v_pre_574_, v_currMacroScope_605_);
v___x_614_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__20));
v___x_615_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_615_, 0, v___x_606_);
lean_ctor_set(v___x_615_, 1, v___x_612_);
lean_ctor_set(v___x_615_, 2, v___x_613_);
lean_ctor_set(v___x_615_, 3, v___x_614_);
v___x_616_ = l_Lean_Syntax_node1(v___x_606_, v___x_611_, v___x_615_);
v___x_617_ = l_Lean_Syntax_node2(v___x_606_, v___x_608_, v___x_610_, v___x_616_);
v___x_618_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__21));
v___x_619_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_619_, 0, v___x_606_);
lean_ctor_set(v___x_619_, 1, v___x_618_);
v___x_620_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__23));
v___x_621_ = l_Lean_Syntax_node1(v___x_606_, v___x_620_, v___y_600_);
v___x_622_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__24));
v___x_623_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_623_, 0, v___x_606_);
lean_ctor_set(v___x_623_, 1, v___x_622_);
v___x_624_ = l_Lean_Syntax_node5(v___x_606_, v___x_607_, v___x_617_, v_t_531_, v___x_619_, v___x_621_, v___x_623_);
v___x_625_ = lean_box(v___x_599_);
v___x_626_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_626_, 0, v___x_624_);
lean_ctor_set(v___x_626_, 1, v___x_625_);
v_tag_627_ = 0;
struct lean_results_1 _res = {v___x_626_, v_tag_627_};
return _res;
}
else
{
uint8_t v_tag_628_; 
lean_dec_ref_known(v_t_531_, 3);
v_tag_628_ = 1;
struct lean_results_1 _res = {v___y_600_, v_tag_628_};
return _res;
}
}
}
}
}
}
else
{
lean_inc_ref(v_kind_544_);
lean_inc_ref(v_args_545_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v_k_547_ = v_kind_544_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
}
else
{
lean_inc_ref(v_kind_544_);
lean_inc_ref(v_args_545_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v_k_547_ = v_kind_544_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
}
else
{
lean_inc_ref(v_kind_544_);
lean_inc_ref(v_args_545_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v_k_547_ = v_kind_544_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
}
else
{
lean_inc_ref(v_kind_544_);
lean_inc_ref(v_args_545_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v_k_547_ = v_kind_544_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
}
else
{
lean_inc_ref(v_args_545_);
lean_inc(v_kind_544_);
lean_inc(v_info_543_);
lean_dec_ref_known(v_t_531_, 3);
v_k_547_ = v_kind_544_;
v___y_548_ = v_a_532_;
v___y_549_ = v_a_533_;
v___y_550_ = v_a_534_;
v___y_551_ = v_a_535_;
v___y_552_ = v_a_536_;
v___y_553_ = v_a_537_;
v___y_554_ = v_a_538_;
goto v___jp_546_;
}
v___jp_546_:
{
size_t v_sz_555_; size_t v___x_556_; lean_object* v___y_557_; uint8_t v___y_558_; 
v_sz_555_ = lean_array_size(v_args_545_);
v___x_556_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go_spec__0(v_type_530_, v_sz_555_, v___x_556_, v_args_545_, v___y_548_, v___y_549_, v___y_550_, v___y_551_, v___y_552_, v___y_553_, v___y_554_);
v___y_557_ = _res.v0;
v___y_558_ = _res.v1;
}
if (v___y_558_ == 0)
{
lean_object* v_fst_559_; lean_object* v_snd_560_; lean_object* v___x_562_; uint8_t v_isShared_563_; uint8_t v_isSharedCheck_569_; 
v_fst_559_ = lean_ctor_get(v___y_557_, 0);
v_snd_560_ = lean_ctor_get(v___y_557_, 1);
v_isSharedCheck_569_ = !lean_is_exclusive(v___y_557_);
if (v_isSharedCheck_569_ == 0)
{
v___x_562_ = v___y_557_;
v_isShared_563_ = v_isSharedCheck_569_;
goto v_resetjp_561_;
}
else
{
lean_inc(v_snd_560_);
lean_inc(v_fst_559_);
lean_dec(v___y_557_);
v___x_562_ = lean_box(0);
v_isShared_563_ = v_isSharedCheck_569_;
goto v_resetjp_561_;
}
v_resetjp_561_:
{
lean_object* v___x_564_; lean_object* v___x_566_; 
v___x_564_ = lean_alloc_ctor(1, 3, 0);
lean_ctor_set(v___x_564_, 0, v_info_543_);
lean_ctor_set(v___x_564_, 1, v_k_547_);
lean_ctor_set(v___x_564_, 2, v_fst_559_);
if (v_isShared_563_ == 0)
{
lean_ctor_set(v___x_562_, 0, v___x_564_);
v___x_566_ = v___x_562_;
goto v_reusejp_565_;
}
else
{
lean_object* v_reuseFailAlloc_568_; 
v_reuseFailAlloc_568_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_568_, 0, v___x_564_);
lean_ctor_set(v_reuseFailAlloc_568_, 1, v_snd_560_);
v___x_566_ = v_reuseFailAlloc_568_;
goto v_reusejp_565_;
}
v_reusejp_565_:
{
uint8_t v_tag_567_; 
v_tag_567_ = 0;
struct lean_results_1 _res = {v___x_566_, v_tag_567_};
return _res;
}
}
}
else
{
uint8_t v_tag_570_; 
lean_dec(v_k_547_);
lean_dec(v_info_543_);
v_tag_570_ = 1;
struct lean_results_1 _res = {v___y_557_, v_tag_570_};
return _res;
}
}
}
else
{
uint8_t v___x_629_; lean_object* v___x_630_; lean_object* v___x_631_; uint8_t v_tag_632_; 
lean_dec_ref(v_type_530_);
v___x_629_ = 0;
v___x_630_ = lean_box(v___x_629_);
v___x_631_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_631_, 0, v_t_531_);
lean_ctor_set(v___x_631_, 1, v___x_630_);
v_tag_632_ = 0;
struct lean_results_1 _res = {v___x_631_, v_tag_632_};
return _res;
}
}
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go_spec__0(lean_object* v_type_633_, size_t v_sz_634_, size_t v_i_635_, lean_object* v_bs_636_, uint8_t v___y_637_, lean_object* v___y_638_, lean_object* v___y_639_, lean_object* v___y_640_, lean_object* v___y_641_, lean_object* v___y_642_, lean_object* v___y_643_){
_start:
{
uint8_t v___x_645_; 
v___x_645_ = lean_usize_dec_lt(v_i_635_, v_sz_634_);
if (v___x_645_ == 0)
{
lean_object* v___x_646_; lean_object* v___x_647_; uint8_t v_tag_648_; 
lean_dec_ref(v_type_633_);
v___x_646_ = lean_box(v___y_637_);
v___x_647_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_647_, 0, v_bs_636_);
lean_ctor_set(v___x_647_, 1, v___x_646_);
v_tag_648_ = 0;
struct lean_results_1 _res = {v___x_647_, v_tag_648_};
return _res;
}
else
{
lean_object* v_v_649_; lean_object* v___x_650_; lean_object* v_bs_x27_651_; lean_object* v___y_652_; uint8_t v___y_653_; 
v_v_649_ = lean_array_uget(v_bs_636_, v_i_635_);
v___x_650_ = lean_unsigned_to_nat(0u);
v_bs_x27_651_ = lean_array_uset(v_bs_636_, v_i_635_, v___x_650_);
lean_inc_ref(v_type_633_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go(v_type_633_, v_v_649_, v___y_637_, v___y_638_, v___y_639_, v___y_640_, v___y_641_, v___y_642_, v___y_643_);
v___y_652_ = _res.v0;
v___y_653_ = _res.v1;
}
if (v___y_653_ == 0)
{
lean_object* v_fst_654_; lean_object* v_snd_655_; size_t v___x_656_; size_t v___x_657_; lean_object* v___x_658_; uint8_t v___x_659_; 
v_fst_654_ = lean_ctor_get(v___y_652_, 0);
lean_inc(v_fst_654_);
v_snd_655_ = lean_ctor_get(v___y_652_, 1);
lean_inc(v_snd_655_);
lean_dec(v___y_652_);
v___x_656_ = ((size_t)1ULL);
v___x_657_ = lean_usize_add(v_i_635_, v___x_656_);
v___x_658_ = lean_array_uset(v_bs_x27_651_, v_i_635_, v_fst_654_);
v___x_659_ = lean_unbox(v_snd_655_);
lean_dec(v_snd_655_);
v_i_635_ = v___x_657_;
v_bs_636_ = v___x_658_;
v___y_637_ = v___x_659_;
goto _start;
}
else
{
uint8_t v_tag_662_; 
lean_dec_ref(v_bs_x27_651_);
lean_dec_ref(v_type_633_);
v_tag_662_ = 1;
struct lean_results_1 _res = {v___y_652_, v_tag_662_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go_spec__0___boxed(lean_object* v_type_663_, lean_object* v_sz_664_, lean_object* v_i_665_, lean_object* v_bs_666_, lean_object* v___y_667_, lean_object* v___y_668_, lean_object* v___y_669_, lean_object* v___y_670_, lean_object* v___y_671_, lean_object* v___y_672_, lean_object* v___y_673_, lean_object* v___y_674_){
_start:
{
size_t v_sz_boxed_675_; size_t v_i_boxed_676_; uint8_t v___y_5707__boxed_677_; lean_object* v_res_678_; 
v_sz_boxed_675_ = lean_unbox_usize(v_sz_664_);
lean_dec(v_sz_664_);
v_i_boxed_676_ = lean_unbox_usize(v_i_665_);
lean_dec(v_i_665_);
v___y_5707__boxed_677_ = lean_unbox(v___y_667_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go_spec__0(v_type_663_, v_sz_boxed_675_, v_i_boxed_676_, v_bs_666_, v___y_5707__boxed_677_, v___y_668_, v___y_669_, v___y_670_, v___y_671_, v___y_672_, v___y_673_);
v_res_678_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_678_, 0, _res.v0);
}
lean_dec(v___y_673_);
lean_dec_ref(v___y_672_);
lean_dec(v___y_671_);
lean_dec_ref(v___y_670_);
lean_dec(v___y_669_);
lean_dec_ref(v___y_668_);
return v_res_678_;
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___boxed(lean_object* v_type_679_, lean_object* v_t_680_, lean_object* v_a_681_, lean_object* v_a_682_, lean_object* v_a_683_, lean_object* v_a_684_, lean_object* v_a_685_, lean_object* v_a_686_, lean_object* v_a_687_, lean_object* v_a_688_){
_start:
{
uint8_t v_a_5776__boxed_689_; lean_object* v_res_690_; 
v_a_5776__boxed_689_ = lean_unbox(v_a_681_);
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go(v_type_679_, v_t_680_, v_a_5776__boxed_689_, v_a_682_, v_a_683_, v_a_684_, v_a_685_, v_a_686_, v_a_687_);
v_res_690_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_690_, 0, _res.v0);
}
lean_dec(v_a_687_);
lean_dec_ref(v_a_686_);
lean_dec(v_a_685_);
lean_dec_ref(v_a_684_);
lean_dec(v_a_683_);
lean_dec_ref(v_a_682_);
return v_res_690_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_annotateFirstHoleWithType(lean_object* v_t_691_, lean_object* v_type_692_, lean_object* v_a_693_, lean_object* v_a_694_, lean_object* v_a_695_, lean_object* v_a_696_, lean_object* v_a_697_, lean_object* v_a_698_){
_start:
{
uint8_t v___x_700_; lean_object* v___y_701_; uint8_t v___y_702_; 
v___x_700_ = 1;
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go(v_type_692_, v_t_691_, v___x_700_, v_a_693_, v_a_694_, v_a_695_, v_a_696_, v_a_697_, v_a_698_);
v___y_701_ = _res.v0;
v___y_702_ = _res.v1;
}
if (v___y_702_ == 0)
{
lean_object* v_fst_703_; uint8_t v_tag_704_; 
v_fst_703_ = lean_ctor_get(v___y_701_, 0);
lean_inc(v_fst_703_);
lean_dec(v___y_701_);
v_tag_704_ = 0;
struct lean_results_1 _res = {v_fst_703_, v_tag_704_};
return _res;
}
else
{
uint8_t v_tag_705_; 
v_tag_705_ = 1;
struct lean_results_1 _res = {v___y_701_, v_tag_705_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_annotateFirstHoleWithType___boxed(lean_object* v_t_706_, lean_object* v_type_707_, lean_object* v_a_708_, lean_object* v_a_709_, lean_object* v_a_710_, lean_object* v_a_711_, lean_object* v_a_712_, lean_object* v_a_713_, lean_object* v_a_714_){
_start:
{
lean_object* v_res_715_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_annotateFirstHoleWithType(v_t_706_, v_type_707_, v_a_708_, v_a_709_, v_a_710_, v_a_711_, v_a_712_, v_a_713_);
v_res_715_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_715_, 0, _res.v0);
}
lean_dec(v_a_713_);
lean_dec_ref(v_a_712_);
lean_dec(v_a_711_);
lean_dec_ref(v_a_710_);
lean_dec(v_a_709_);
lean_dec_ref(v_a_708_);
return v_res_715_;
}
}
static lean_object* _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_720_; lean_object* v___x_721_; lean_object* v___x_722_; 
v___x_720_ = lean_box(0);
v___x_721_ = l_Lean_Elab_unsupportedSyntaxExceptionId;
v___x_722_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_722_, 0, v___x_721_);
lean_ctor_set(v___x_722_, 1, v___x_720_);
return v___x_722_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg(){
_start:
{
lean_object* v___x_724_; uint8_t v_tag_725_; 
v___x_724_ = lean_obj_once(&l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg___closed__0, &l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg___closed__0);
v_tag_725_ = 1;
struct lean_results_1 _res = {v___x_724_, v_tag_725_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg___boxed(lean_object* v___y_726_){
_start:
{
lean_object* v_res_727_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
v_res_727_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_727_, 0, _res.v0);
}
return v_res_727_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0(lean_object* v_00_u03b1_728_, lean_object* v___y_729_, lean_object* v___y_730_, lean_object* v___y_731_, lean_object* v___y_732_, lean_object* v___y_733_, lean_object* v___y_734_){
_start:
{
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___boxed(lean_object* v_00_u03b1_738_, lean_object* v___y_739_, lean_object* v___y_740_, lean_object* v___y_741_, lean_object* v___y_742_, lean_object* v___y_743_, lean_object* v___y_744_, lean_object* v___y_745_){
_start:
{
lean_object* v_res_746_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0(v_00_u03b1_738_, v___y_739_, v___y_740_, v___y_741_, v___y_742_, v___y_743_, v___y_744_);
v_res_746_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_746_, 0, _res.v0);
}
lean_dec(v___y_744_);
lean_dec_ref(v___y_743_);
lean_dec(v___y_742_);
lean_dec_ref(v___y_741_);
lean_dec(v___y_740_);
lean_dec_ref(v___y_739_);
return v_res_746_;
}
}
static lean_object* _init_l_Lean_Elab_Term_mkCalcFirstStepView___closed__8(void){
_start:
{
lean_object* v___x_762_; lean_object* v___x_763_; 
v___x_762_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__7));
v___x_763_ = l_String_toRawSubstring_x27(v___x_762_);
return v___x_763_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkCalcFirstStepView(lean_object* v_step0_772_, lean_object* v_a_773_, lean_object* v_a_774_, lean_object* v_a_775_, lean_object* v_a_776_, lean_object* v_a_777_, lean_object* v_a_778_){
_start:
{
lean_object* v_toCold_780_; lean_object* v_ref_781_; lean_object* v___x_782_; uint8_t v___x_783_; 
v_toCold_780_ = lean_ctor_get(v_a_777_, 0);
v_ref_781_ = lean_ctor_get(v_a_777_, 2);
v___x_782_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__1));
lean_inc(v_step0_772_);
v___x_783_ = l_Lean_Syntax_isOfKind(v_step0_772_, v___x_782_);
if (v___x_783_ == 0)
{
lean_dec(v_step0_772_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
}
else
{
lean_object* v___x_786_; lean_object* v_term_787_; lean_object* v___x_788_; lean_object* v___x_789_; uint8_t v___x_790_; 
v___x_786_ = lean_unsigned_to_nat(0u);
v_term_787_ = l_Lean_Syntax_getArg(v_step0_772_, v___x_786_);
v___x_788_ = lean_unsigned_to_nat(1u);
v___x_789_ = l_Lean_Syntax_getArg(v_step0_772_, v___x_788_);
lean_inc(v___x_789_);
v___x_790_ = l_Lean_Syntax_matchesNull(v___x_789_, v___x_786_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; uint8_t v___x_792_; 
v___x_791_ = lean_unsigned_to_nat(2u);
lean_inc(v___x_789_);
v___x_792_ = l_Lean_Syntax_matchesNull(v___x_789_, v___x_791_);
if (v___x_792_ == 0)
{
lean_dec(v___x_789_);
lean_dec(v_term_787_);
lean_dec(v_step0_772_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
}
else
{
lean_object* v_proof_795_; lean_object* v___x_796_; uint8_t v_tag_797_; 
v_proof_795_ = l_Lean_Syntax_getArg(v___x_789_, v___x_788_);
lean_dec(v___x_789_);
v___x_796_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_796_, 0, v_step0_772_);
lean_ctor_set(v___x_796_, 1, v_term_787_);
lean_ctor_set(v___x_796_, 2, v_proof_795_);
v_tag_797_ = 0;
struct lean_results_1 _res = {v___x_796_, v_tag_797_};
return _res;
}
}
else
{
lean_object* v_ref_798_; uint8_t v___x_799_; lean_object* v___x_800_; lean_object* v___x_801_; lean_object* v___x_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v_quotContext_805_; lean_object* v_currMacroScope_806_; lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; lean_object* v___x_814_; lean_object* v___x_815_; lean_object* v___x_816_; uint8_t v_tag_817_; 
lean_dec(v___x_789_);
v_ref_798_ = l_Lean_replaceRef(v_step0_772_, v_ref_781_);
v___x_799_ = 0;
v___x_800_ = l_Lean_SourceInfo_fromRef(v_ref_798_, v___x_799_);
lean_dec(v_ref_798_);
v___x_801_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__2));
lean_inc_n(v___x_800_, 4);
v___x_802_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_802_, 0, v___x_800_);
lean_ctor_set(v___x_802_, 1, v___x_801_);
v___x_803_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__3));
v___x_804_ = lean_alloc_ctor(2, 2, 0);
lean_ctor_set(v___x_804_, 0, v___x_800_);
lean_ctor_set(v___x_804_, 1, v___x_803_);
v_quotContext_805_ = lean_ctor_get(v_toCold_780_, 8);
v_currMacroScope_806_ = lean_ctor_get(v_toCold_780_, 9);
v___x_807_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__4));
v___x_808_ = l_Lean_Syntax_node1(v___x_800_, v___x_807_, v___x_804_);
v___x_809_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__6));
v___x_810_ = l_Lean_Syntax_node3(v___x_800_, v___x_809_, v_term_787_, v___x_802_, v___x_808_);
v___x_811_ = lean_obj_once(&l_Lean_Elab_Term_mkCalcFirstStepView___closed__8, &l_Lean_Elab_Term_mkCalcFirstStepView___closed__8_once, _init_l_Lean_Elab_Term_mkCalcFirstStepView___closed__8);
v___x_812_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__9));
lean_inc(v_currMacroScope_806_);
lean_inc(v_quotContext_805_);
v___x_813_ = l_Lean_addMacroScope(v_quotContext_805_, v___x_812_, v_currMacroScope_806_);
v___x_814_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__11));
v___x_815_ = lean_alloc_ctor(3, 4, 0);
lean_ctor_set(v___x_815_, 0, v___x_800_);
lean_ctor_set(v___x_815_, 1, v___x_811_);
lean_ctor_set(v___x_815_, 2, v___x_813_);
lean_ctor_set(v___x_815_, 3, v___x_814_);
v___x_816_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_816_, 0, v_step0_772_);
lean_ctor_set(v___x_816_, 1, v___x_810_);
lean_ctor_set(v___x_816_, 2, v___x_815_);
v_tag_817_ = 0;
struct lean_results_1 _res = {v___x_816_, v_tag_817_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkCalcFirstStepView___boxed(lean_object* v_step0_818_, lean_object* v_a_819_, lean_object* v_a_820_, lean_object* v_a_821_, lean_object* v_a_822_, lean_object* v_a_823_, lean_object* v_a_824_, lean_object* v_a_825_){
_start:
{
lean_object* v_res_826_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCalcFirstStepView(v_step0_818_, v_a_819_, v_a_820_, v_a_821_, v_a_822_, v_a_823_, v_a_824_);
v_res_826_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_826_, 0, _res.v0);
}
lean_dec(v_a_824_);
lean_dec_ref(v_a_823_);
lean_dec(v_a_822_);
lean_dec_ref(v_a_821_);
lean_dec(v_a_820_);
lean_dec_ref(v_a_819_);
return v_res_826_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg(lean_object* v_as_831_, size_t v_sz_832_, size_t v_i_833_, lean_object* v_b_834_){
_start:
{
lean_object* v_a_837_; uint8_t v___x_842_; 
v___x_842_ = lean_usize_dec_lt(v_i_833_, v_sz_832_);
if (v___x_842_ == 0)
{
uint8_t v_tag_843_; 
v_tag_843_ = 0;
struct lean_results_1 _res = {v_b_834_, v_tag_843_};
return _res;
}
else
{
lean_object* v___x_844_; lean_object* v_a_845_; uint8_t v___x_846_; 
v___x_844_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___closed__1));
v_a_845_ = lean_array_uget_borrowed(v_as_831_, v_i_833_);
lean_inc(v_a_845_);
v___x_846_ = l_Lean_Syntax_isOfKind(v_a_845_, v___x_844_);
if (v___x_846_ == 0)
{
lean_object* v___y_847_; uint8_t v___y_848_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
v___y_847_ = _res.v0;
v___y_848_ = _res.v1;
}
if (v___y_848_ == 0)
{
lean_dec(v___y_847_);
v_a_837_ = v_b_834_;
goto v___jp_836_;
}
else
{
uint8_t v_tag_849_; 
lean_dec_ref(v_b_834_);
v_tag_849_ = 1;
struct lean_results_1 _res = {v___y_847_, v_tag_849_};
return _res;
}
}
else
{
lean_object* v___x_850_; lean_object* v___x_851_; lean_object* v___x_852_; lean_object* v___x_853_; lean_object* v___x_854_; lean_object* v___x_855_; 
v___x_850_ = lean_unsigned_to_nat(0u);
v___x_851_ = l_Lean_Syntax_getArg(v_a_845_, v___x_850_);
v___x_852_ = lean_unsigned_to_nat(2u);
v___x_853_ = l_Lean_Syntax_getArg(v_a_845_, v___x_852_);
lean_inc(v_a_845_);
v___x_854_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_854_, 0, v_a_845_);
lean_ctor_set(v___x_854_, 1, v___x_851_);
lean_ctor_set(v___x_854_, 2, v___x_853_);
v___x_855_ = lean_array_push(v_b_834_, v___x_854_);
v_a_837_ = v___x_855_;
goto v___jp_836_;
}
}
v___jp_836_:
{
size_t v___x_838_; size_t v___x_839_; 
v___x_838_ = ((size_t)1ULL);
v___x_839_ = lean_usize_add(v_i_833_, v___x_838_);
v_i_833_ = v___x_839_;
v_b_834_ = v_a_837_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg___boxed(lean_object* v_as_856_, lean_object* v_sz_857_, lean_object* v_i_858_, lean_object* v_b_859_, lean_object* v___y_860_){
_start:
{
size_t v_sz_boxed_861_; size_t v_i_boxed_862_; lean_object* v_res_863_; 
v_sz_boxed_861_ = lean_unbox_usize(v_sz_857_);
lean_dec(v_sz_857_);
v_i_boxed_862_ = lean_unbox_usize(v_i_858_);
lean_dec(v_i_858_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg(v_as_856_, v_sz_boxed_861_, v_i_boxed_862_, v_b_859_);
v_res_863_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_863_, 0, _res.v0);
}
lean_dec_ref(v_as_856_);
return v_res_863_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_mkCalcStepViews(lean_object* v_steps_868_, lean_object* v_a_869_, lean_object* v_a_870_, lean_object* v_a_871_, lean_object* v_a_872_, lean_object* v_a_873_, lean_object* v_a_874_){
_start:
{
lean_object* v___x_876_; uint8_t v___x_877_; 
v___x_876_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcStepViews___closed__1));
lean_inc(v_steps_868_);
v___x_877_ = l_Lean_Syntax_isOfKind(v_steps_868_, v___x_876_);
if (v___x_877_ == 0)
{
lean_dec(v_steps_868_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
}
else
{
lean_object* v___x_880_; lean_object* v_step0_881_; lean_object* v___x_882_; uint8_t v___x_883_; 
v___x_880_ = lean_unsigned_to_nat(0u);
v_step0_881_ = l_Lean_Syntax_getArg(v_steps_868_, v___x_880_);
v___x_882_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcFirstStepView___closed__1));
lean_inc(v_step0_881_);
v___x_883_ = l_Lean_Syntax_isOfKind(v_step0_881_, v___x_882_);
if (v___x_883_ == 0)
{
lean_dec(v_step0_881_);
lean_dec(v_steps_868_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
}
else
{
lean_object* v___x_886_; lean_object* v___x_887_; lean_object* v_rest_888_; lean_object* v___y_889_; uint8_t v___y_890_; 
v___x_886_ = lean_unsigned_to_nat(1u);
v___x_887_ = l_Lean_Syntax_getArg(v_steps_868_, v___x_886_);
lean_dec(v_steps_868_);
v_rest_888_ = l_Lean_Syntax_getArgs(v___x_887_);
lean_dec(v___x_887_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCalcFirstStepView(v_step0_881_, v_a_869_, v_a_870_, v_a_871_, v_a_872_, v_a_873_, v_a_874_);
v___y_889_ = _res.v0;
v___y_890_ = _res.v1;
}
if (v___y_890_ == 0)
{
lean_object* v___x_891_; lean_object* v___x_892_; size_t v_sz_893_; size_t v___x_894_; lean_object* v___y_895_; uint8_t v___y_896_; 
v___x_891_ = lean_mk_empty_array_with_capacity(v___x_886_);
v___x_892_ = lean_array_push(v___x_891_, v___y_889_);
v_sz_893_ = lean_array_size(v_rest_888_);
v___x_894_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg(v_rest_888_, v_sz_893_, v___x_894_, v___x_892_);
v___y_895_ = _res.v0;
v___y_896_ = _res.v1;
}
lean_dec_ref(v_rest_888_);
struct lean_results_1 _res = {v___y_895_, v___y_896_};
return _res;
}
else
{
uint8_t v_tag_897_; 
lean_dec_ref(v_rest_888_);
v_tag_897_ = 1;
struct lean_results_1 _res = {v___y_889_, v_tag_897_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_mkCalcStepViews___boxed(lean_object* v_steps_898_, lean_object* v_a_899_, lean_object* v_a_900_, lean_object* v_a_901_, lean_object* v_a_902_, lean_object* v_a_903_, lean_object* v_a_904_, lean_object* v_a_905_){
_start:
{
lean_object* v_res_906_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCalcStepViews(v_steps_898_, v_a_899_, v_a_900_, v_a_901_, v_a_902_, v_a_903_, v_a_904_);
v_res_906_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_906_, 0, _res.v0);
}
lean_dec(v_a_904_);
lean_dec_ref(v_a_903_);
lean_dec(v_a_902_);
lean_dec_ref(v_a_901_);
lean_dec(v_a_900_);
lean_dec_ref(v_a_899_);
return v_res_906_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0(lean_object* v_as_907_, size_t v_sz_908_, size_t v_i_909_, lean_object* v_b_910_, lean_object* v___y_911_, lean_object* v___y_912_, lean_object* v___y_913_, lean_object* v___y_914_, lean_object* v___y_915_, lean_object* v___y_916_){
_start:
{
return l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___redArg(v_as_907_, v_sz_908_, v_i_909_, v_b_910_);
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0___boxed(lean_object* v_as_920_, lean_object* v_sz_921_, lean_object* v_i_922_, lean_object* v_b_923_, lean_object* v___y_924_, lean_object* v___y_925_, lean_object* v___y_926_, lean_object* v___y_927_, lean_object* v___y_928_, lean_object* v___y_929_, lean_object* v___y_930_){
_start:
{
size_t v_sz_boxed_931_; size_t v_i_boxed_932_; lean_object* v_res_933_; 
v_sz_boxed_931_ = lean_unbox_usize(v_sz_921_);
lean_dec(v_sz_921_);
v_i_boxed_932_ = lean_unbox_usize(v_i_922_);
lean_dec(v_i_922_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_mkCalcStepViews_spec__0(v_as_920_, v_sz_boxed_931_, v_i_boxed_932_, v_b_923_, v___y_924_, v___y_925_, v___y_926_, v___y_927_, v___y_928_, v___y_929_);
v_res_933_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_933_, 0, _res.v0);
}
lean_dec(v___y_929_);
lean_dec_ref(v___y_928_);
lean_dec(v___y_927_);
lean_dec_ref(v___y_926_);
lean_dec(v___y_925_);
lean_dec_ref(v___y_924_);
lean_dec_ref(v_as_920_);
return v_res_933_;
}
}
static lean_object* _init_l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2___closed__0(void){
_start:
{
lean_object* v___x_934_; lean_object* v___x_935_; 
v___x_934_ = l_Lean_instInhabitedExpr;
v___x_935_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_935_, 0, v___x_934_);
lean_ctor_set(v___x_935_, 1, v___x_934_);
return v___x_935_;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2(lean_object* v_msg_936_){
_start:
{
lean_object* v___x_937_; lean_object* v___x_938_; 
v___x_937_ = lean_obj_once(&l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2___closed__0, &l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2___closed__0_once, _init_l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2___closed__0);
v___x_938_ = lean_panic_fn_borrowed(v___x_937_, v_msg_936_);
return v___x_938_;
}
}
LEAN_EXPORT uint8_t l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__4(lean_object* v_opts_939_, lean_object* v_opt_940_){
_start:
{
lean_object* v_name_941_; lean_object* v_defValue_942_; lean_object* v_map_943_; lean_object* v___x_944_; 
v_name_941_ = lean_ctor_get(v_opt_940_, 0);
v_defValue_942_ = lean_ctor_get(v_opt_940_, 1);
v_map_943_ = lean_ctor_get(v_opts_939_, 0);
v___x_944_ = l_Std_DTreeMap_Internal_Impl_Const_get_x3f___at___00Lean_NameMap_find_x3f_spec__0___redArg(v_map_943_, v_name_941_);
if (!lean_is_scalar(v___x_944_))
{
lean_object* v_val_946_; 
v_val_946_ = lean_ctor_get(v___x_944_, 0);
lean_inc(v_val_946_);
lean_dec_ref_known(v___x_944_, 1);
if (lean_obj_tag(v_val_946_) == 1)
{
uint8_t v_v_947_; 
v_v_947_ = lean_ctor_get_uint8(v_val_946_, 0);
lean_dec_ref_known(v_val_946_, 0);
return v_v_947_;
}
else
{
uint8_t v___x_948_; 
lean_dec(v_val_946_);
v___x_948_ = lean_unbox(v_defValue_942_);
return v___x_948_;
}
}
else
{
uint8_t v___x_945_; 
v___x_945_ = lean_unbox(v_defValue_942_);
return v___x_945_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__4___boxed(lean_object* v_opts_949_, lean_object* v_opt_950_){
_start:
{
uint8_t v_res_951_; lean_object* v_r_952_; 
v_res_951_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__4(v_opts_949_, v_opt_950_);
lean_dec_ref(v_opt_950_);
lean_dec_ref(v_opts_949_);
v_r_952_ = lean_box(v_res_951_);
return v_r_952_;
}
}
LEAN_EXPORT lean_object* l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5(lean_object* v_x_960_, lean_object* v_x_961_){
_start:
{
if (!lean_is_scalar(v_x_961_))
{
lean_object* v_head_962_; lean_object* v_tail_963_; lean_object* v___x_965_; uint8_t v_isShared_966_; uint8_t v_isSharedCheck_985_; 
v_head_962_ = lean_ctor_get(v_x_961_, 0);
v_tail_963_ = lean_ctor_get(v_x_961_, 1);
v_isSharedCheck_985_ = !lean_is_exclusive(v_x_961_);
if (v_isSharedCheck_985_ == 0)
{
v___x_965_ = v_x_961_;
v_isShared_966_ = v_isSharedCheck_985_;
goto v_resetjp_964_;
}
else
{
lean_inc(v_tail_963_);
lean_inc(v_head_962_);
lean_dec(v_x_961_);
v___x_965_ = lean_box(0);
v_isShared_966_ = v_isSharedCheck_985_;
goto v_resetjp_964_;
}
v_resetjp_964_:
{
lean_object* v_before_967_; lean_object* v___x_969_; uint8_t v_isShared_970_; uint8_t v_isSharedCheck_983_; 
v_before_967_ = lean_ctor_get(v_head_962_, 0);
v_isSharedCheck_983_ = !lean_is_exclusive(v_head_962_);
if (v_isSharedCheck_983_ == 0)
{
lean_object* v_unused_984_; 
v_unused_984_ = lean_ctor_get(v_head_962_, 1);
lean_dec(v_unused_984_);
v___x_969_ = v_head_962_;
v_isShared_970_ = v_isSharedCheck_983_;
goto v_resetjp_968_;
}
else
{
lean_inc(v_before_967_);
lean_dec(v_head_962_);
v___x_969_ = lean_box(0);
v_isShared_970_ = v_isSharedCheck_983_;
goto v_resetjp_968_;
}
v_resetjp_968_:
{
lean_object* v___x_971_; lean_object* v___x_973_; 
v___x_971_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__0));
if (v_isShared_970_ == 0)
{
lean_ctor_set_tag(v___x_969_, 8);
lean_ctor_set(v___x_969_, 1, v___x_971_);
lean_ctor_set(v___x_969_, 0, v_x_960_);
v___x_973_ = v___x_969_;
goto v_reusejp_972_;
}
else
{
lean_object* v_reuseFailAlloc_982_; 
v_reuseFailAlloc_982_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_982_, 0, v_x_960_);
lean_ctor_set(v_reuseFailAlloc_982_, 1, v___x_971_);
v___x_973_ = v_reuseFailAlloc_982_;
goto v_reusejp_972_;
}
v_reusejp_972_:
{
lean_object* v___x_974_; lean_object* v___x_976_; 
v___x_974_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__3));
if (v_isShared_966_ == 0)
{
lean_ctor_set_tag(v___x_965_, 8);
lean_ctor_set(v___x_965_, 1, v___x_974_);
lean_ctor_set(v___x_965_, 0, v___x_973_);
v___x_976_ = v___x_965_;
goto v_reusejp_975_;
}
else
{
lean_object* v_reuseFailAlloc_981_; 
v_reuseFailAlloc_981_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_981_, 0, v___x_973_);
lean_ctor_set(v_reuseFailAlloc_981_, 1, v___x_974_);
v___x_976_ = v_reuseFailAlloc_981_;
goto v_reusejp_975_;
}
v_reusejp_975_:
{
lean_object* v___x_977_; lean_object* v___x_978_; lean_object* v___x_979_; 
v___x_977_ = l_Lean_MessageData_ofSyntax(v_before_967_);
v___x_978_ = l_Lean_indentD(v___x_977_);
v___x_979_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_979_, 0, v___x_976_);
lean_ctor_set(v___x_979_, 1, v___x_978_);
v_x_960_ = v___x_979_;
v_x_961_ = v_tail_963_;
goto _start;
}
}
}
}
}
else
{
return v_x_960_;
}
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg(lean_object* v_msgData_991_, lean_object* v_macroStack_992_, lean_object* v___y_993_){
_start:
{
lean_object* v___x_995_; lean_object* v___x_996_; uint8_t v___x_997_; 
v___x_995_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_993_);
v___x_996_ = l_Lean_Elab_pp_macroStack;
v___x_997_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__4(v___x_995_, v___x_996_);
lean_dec_ref(v___x_995_);
if (v___x_997_ == 0)
{
uint8_t v_tag_998_; 
lean_dec(v_macroStack_992_);
v_tag_998_ = 0;
struct lean_results_1 _res = {v_msgData_991_, v_tag_998_};
return _res;
}
else
{
if (!lean_is_scalar(v_macroStack_992_))
{
lean_object* v_head_1000_; lean_object* v_after_1001_; lean_object* v___x_1003_; uint8_t v_isShared_1004_; uint8_t v_isSharedCheck_1016_; 
v_head_1000_ = lean_ctor_get(v_macroStack_992_, 0);
lean_inc(v_head_1000_);
v_after_1001_ = lean_ctor_get(v_head_1000_, 1);
v_isSharedCheck_1016_ = !lean_is_exclusive(v_head_1000_);
if (v_isSharedCheck_1016_ == 0)
{
lean_object* v_unused_1017_; 
v_unused_1017_ = lean_ctor_get(v_head_1000_, 0);
lean_dec(v_unused_1017_);
v___x_1003_ = v_head_1000_;
v_isShared_1004_ = v_isSharedCheck_1016_;
goto v_resetjp_1002_;
}
else
{
lean_inc(v_after_1001_);
lean_dec(v_head_1000_);
v___x_1003_ = lean_box(0);
v_isShared_1004_ = v_isSharedCheck_1016_;
goto v_resetjp_1002_;
}
v_resetjp_1002_:
{
lean_object* v___x_1005_; lean_object* v___x_1007_; 
v___x_1005_ = ((lean_object*)(l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5___closed__0));
if (v_isShared_1004_ == 0)
{
lean_ctor_set_tag(v___x_1003_, 8);
lean_ctor_set(v___x_1003_, 1, v___x_1005_);
lean_ctor_set(v___x_1003_, 0, v_msgData_991_);
v___x_1007_ = v___x_1003_;
goto v_reusejp_1006_;
}
else
{
lean_object* v_reuseFailAlloc_1015_; 
v_reuseFailAlloc_1015_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1015_, 0, v_msgData_991_);
lean_ctor_set(v_reuseFailAlloc_1015_, 1, v___x_1005_);
v___x_1007_ = v_reuseFailAlloc_1015_;
goto v_reusejp_1006_;
}
v_reusejp_1006_:
{
lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v_msgData_1012_; lean_object* v___x_1013_; uint8_t v_tag_1014_; 
v___x_1008_ = ((lean_object*)(l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___closed__2));
v___x_1009_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1009_, 0, v___x_1007_);
lean_ctor_set(v___x_1009_, 1, v___x_1008_);
v___x_1010_ = l_Lean_MessageData_ofSyntax(v_after_1001_);
v___x_1011_ = l_Lean_indentD(v___x_1010_);
v_msgData_1012_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_msgData_1012_, 0, v___x_1009_);
lean_ctor_set(v_msgData_1012_, 1, v___x_1011_);
v___x_1013_ = l_List_foldl___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__5(v_msgData_1012_, v_macroStack_992_);
v_tag_1014_ = 0;
struct lean_results_1 _res = {v___x_1013_, v_tag_1014_};
return _res;
}
}
}
else
{
uint8_t v_tag_999_; 
v_tag_999_ = 0;
struct lean_results_1 _res = {v_msgData_991_, v_tag_999_};
return _res;
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg___boxed(lean_object* v_msgData_1018_, lean_object* v_macroStack_1019_, lean_object* v___y_1020_, lean_object* v___y_1021_){
_start:
{
lean_object* v_res_1022_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg(v_msgData_1018_, v_macroStack_1019_, v___y_1020_);
v_res_1022_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1022_, 0, _res.v0);
}
lean_dec_ref(v___y_1020_);
return v_res_1022_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___redArg(lean_object* v_msg_1023_, lean_object* v___y_1024_, lean_object* v___y_1025_, lean_object* v___y_1026_, lean_object* v___y_1027_, lean_object* v___y_1028_, lean_object* v___y_1029_){
_start:
{
lean_object* v_ref_1031_; lean_object* v_macroStack_1032_; lean_object* v___x_1033_; lean_object* v___y_1034_; uint8_t v___y_1035_; lean_object* v___y_1036_; uint8_t v___y_1037_; lean_object* v___x_1038_; uint8_t v_tag_1039_; 
v_ref_1031_ = lean_ctor_get(v___y_1028_, 2);
v_macroStack_1032_ = lean_ctor_get(v___y_1024_, 1);
v___x_1033_ = l_Lean_Elab_getBetterRef(v_ref_1031_, v_macroStack_1032_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0_spec__0(v_msg_1023_, v___y_1026_, v___y_1027_, v___y_1028_, v___y_1029_);
v___y_1034_ = _res.v0;
v___y_1035_ = _res.v1;
}
lean_inc(v_macroStack_1032_);
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg(v___y_1034_, v_macroStack_1032_, v___y_1028_);
v___y_1036_ = _res.v0;
v___y_1037_ = _res.v1;
}
v___x_1038_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1038_, 0, v___x_1033_);
lean_ctor_set(v___x_1038_, 1, v___y_1036_);
v_tag_1039_ = 1;
struct lean_results_1 _res = {v___x_1038_, v_tag_1039_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___redArg___boxed(lean_object* v_msg_1040_, lean_object* v___y_1041_, lean_object* v___y_1042_, lean_object* v___y_1043_, lean_object* v___y_1044_, lean_object* v___y_1045_, lean_object* v___y_1046_, lean_object* v___y_1047_){
_start:
{
lean_object* v_res_1048_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___redArg(v_msg_1040_, v___y_1041_, v___y_1042_, v___y_1043_, v___y_1044_, v___y_1045_, v___y_1046_);
v_res_1048_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1048_, 0, _res.v0);
}
lean_dec(v___y_1046_);
lean_dec_ref(v___y_1045_);
lean_dec(v___y_1044_);
lean_dec_ref(v___y_1043_);
lean_dec(v___y_1042_);
lean_dec_ref(v___y_1041_);
return v_res_1048_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___redArg(lean_object* v_ref_1049_, lean_object* v_msg_1050_, lean_object* v___y_1051_, lean_object* v___y_1052_, lean_object* v___y_1053_, lean_object* v___y_1054_, lean_object* v___y_1055_, lean_object* v___y_1056_){
_start:
{
lean_object* v_toCold_1058_; lean_object* v_currRecDepth_1059_; lean_object* v_ref_1060_; uint16_t v_optionFlags_1061_; uint8_t v_suppressElabErrors_1062_; uint8_t v_checkDeprecated_1063_; uint8_t v_isRecordingDeps_1064_; lean_object* v_ref_1065_; lean_object* v___x_1066_; lean_object* v___y_1067_; uint8_t v___y_1068_; 
v_toCold_1058_ = lean_ctor_get(v___y_1055_, 0);
v_currRecDepth_1059_ = lean_ctor_get(v___y_1055_, 1);
v_ref_1060_ = lean_ctor_get(v___y_1055_, 2);
v_optionFlags_1061_ = lean_ctor_get_uint16(v___y_1055_, sizeof(void*)*3);
v_suppressElabErrors_1062_ = lean_ctor_get_uint8(v___y_1055_, sizeof(void*)*3 + 2);
v_checkDeprecated_1063_ = lean_ctor_get_uint8(v___y_1055_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1064_ = lean_ctor_get_uint8(v___y_1055_, sizeof(void*)*3 + 4);
v_ref_1065_ = l_Lean_replaceRef(v_ref_1049_, v_ref_1060_);
lean_inc(v_currRecDepth_1059_);
lean_inc_ref(v_toCold_1058_);
v___x_1066_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1066_, 0, v_toCold_1058_);
lean_ctor_set(v___x_1066_, 1, v_currRecDepth_1059_);
lean_ctor_set(v___x_1066_, 2, v_ref_1065_);
lean_ctor_set_uint16(v___x_1066_, sizeof(void*)*3, v_optionFlags_1061_);
lean_ctor_set_uint8(v___x_1066_, sizeof(void*)*3 + 2, v_suppressElabErrors_1062_);
lean_ctor_set_uint8(v___x_1066_, sizeof(void*)*3 + 3, v_checkDeprecated_1063_);
lean_ctor_set_uint8(v___x_1066_, sizeof(void*)*3 + 4, v_isRecordingDeps_1064_);
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___redArg(v_msg_1050_, v___y_1051_, v___y_1052_, v___y_1053_, v___y_1054_, v___x_1066_, v___y_1056_);
v___y_1067_ = _res.v0;
v___y_1068_ = _res.v1;
}
lean_dec_ref_known(v___x_1066_, 3);
struct lean_results_1 _res = {v___y_1067_, v___y_1068_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___redArg___boxed(lean_object* v_ref_1069_, lean_object* v_msg_1070_, lean_object* v___y_1071_, lean_object* v___y_1072_, lean_object* v___y_1073_, lean_object* v___y_1074_, lean_object* v___y_1075_, lean_object* v___y_1076_, lean_object* v___y_1077_){
_start:
{
lean_object* v_res_1078_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___redArg(v_ref_1069_, v_msg_1070_, v___y_1071_, v___y_1072_, v___y_1073_, v___y_1074_, v___y_1075_, v___y_1076_);
v_res_1078_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1078_, 0, _res.v0);
}
lean_dec(v___y_1076_);
lean_dec_ref(v___y_1075_);
lean_dec(v___y_1074_);
lean_dec_ref(v___y_1073_);
lean_dec(v___y_1072_);
lean_dec_ref(v___y_1071_);
lean_dec(v_ref_1069_);
return v_res_1078_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1(void){
_start:
{
lean_object* v___x_1080_; lean_object* v___x_1081_; 
v___x_1080_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__0));
v___x_1081_ = l_Lean_stringToMessageData(v___x_1080_);
return v___x_1081_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3(void){
_start:
{
lean_object* v___x_1083_; lean_object* v___x_1084_; 
v___x_1083_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__2));
v___x_1084_ = l_Lean_stringToMessageData(v___x_1083_);
return v___x_1084_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__5(void){
_start:
{
lean_object* v___x_1086_; lean_object* v___x_1087_; 
v___x_1086_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__4));
v___x_1087_ = l_Lean_stringToMessageData(v___x_1086_);
return v___x_1087_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__7(void){
_start:
{
lean_object* v___x_1089_; lean_object* v___x_1090_; 
v___x_1089_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__6));
v___x_1090_ = l_Lean_stringToMessageData(v___x_1089_);
return v___x_1090_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1(lean_object* v_as_1091_, size_t v_sz_1092_, size_t v_i_1093_, lean_object* v_b_1094_, lean_object* v___y_1095_, lean_object* v___y_1096_, lean_object* v___y_1097_, lean_object* v___y_1098_, lean_object* v___y_1099_, lean_object* v___y_1100_){
_start:
{
lean_object* v_a_1103_; lean_object* v___y_1109_; lean_object* v_____do__lift_1110_; uint8_t v___x_1114_; 
v___x_1114_ = lean_usize_dec_lt(v_i_1093_, v_sz_1092_);
if (v___x_1114_ == 0)
{
uint8_t v_tag_1115_; 
v_tag_1115_ = 0;
struct lean_results_1 _res = {v_b_1094_, v_tag_1115_};
return _res;
}
else
{
lean_object* v_fst_1116_; lean_object* v_snd_1117_; lean_object* v___x_1119_; uint8_t v_isShared_1120_; uint8_t v_isSharedCheck_1245_; 
v_fst_1116_ = lean_ctor_get(v_b_1094_, 0);
v_snd_1117_ = lean_ctor_get(v_b_1094_, 1);
v_isSharedCheck_1245_ = !lean_is_exclusive(v_b_1094_);
if (v_isSharedCheck_1245_ == 0)
{
v___x_1119_ = v_b_1094_;
v_isShared_1120_ = v_isSharedCheck_1245_;
goto v_resetjp_1118_;
}
else
{
lean_inc(v_snd_1117_);
lean_inc(v_fst_1116_);
lean_dec(v_b_1094_);
v___x_1119_ = lean_box(0);
v_isShared_1120_ = v_isSharedCheck_1245_;
goto v_resetjp_1118_;
}
v_resetjp_1118_:
{
lean_object* v_a_1121_; lean_object* v___y_1123_; lean_object* v___y_1124_; lean_object* v___y_1125_; lean_object* v___y_1126_; lean_object* v___y_1127_; lean_object* v___y_1128_; lean_object* v___y_1129_; lean_object* v___y_1130_; lean_object* v_____do__lift_1163_; lean_object* v___y_1164_; lean_object* v___y_1165_; lean_object* v___y_1166_; lean_object* v___y_1167_; lean_object* v___y_1168_; lean_object* v___y_1169_; 
v_a_1121_ = lean_array_uget_borrowed(v_as_1091_, v_i_1093_);
if (lean_obj_tag(v_snd_1117_) == 1)
{
lean_object* v_val_1235_; lean_object* v___x_1236_; 
v_val_1235_ = lean_ctor_get(v_snd_1117_, 0);
lean_inc(v_val_1235_);
v___x_1236_ = lean_infer_type(v_val_1235_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
if (lean_ptr_tag(v___x_1236_) == 0)
{
lean_object* v_a_1237_; lean_object* v_term_1238_; lean_object* v___y_1239_; uint8_t v___y_1240_; 
v_a_1237_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_a_1237_);
lean_dec_ref_known(v___x_1236_, 1);
v_term_1238_ = lean_ctor_get(v_a_1121_, 1);
lean_inc(v_term_1238_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_annotateFirstHoleWithType(v_term_1238_, v_a_1237_, v___y_1095_, v___y_1096_, v___y_1097_, v___y_1098_, v___y_1099_, v___y_1100_);
v___y_1239_ = _res.v0;
v___y_1240_ = _res.v1;
}
if (v___y_1240_ == 0)
{
v_____do__lift_1163_ = v___y_1239_;
v___y_1164_ = v___y_1095_;
v___y_1165_ = v___y_1096_;
v___y_1166_ = v___y_1097_;
v___y_1167_ = v___y_1098_;
v___y_1168_ = v___y_1099_;
v___y_1169_ = v___y_1100_;
goto v___jp_1162_;
}
else
{
uint8_t v_tag_1241_; 
lean_dec_ref_known(v_snd_1117_, 1);
lean_del_object(v___x_1119_);
lean_dec(v_fst_1116_);
v_tag_1241_ = 1;
struct lean_results_1 _res = {v___y_1239_, v_tag_1241_};
return _res;
}
}
else
{
lean_object* v_a_1242_; uint8_t v_tag_1243_; 
lean_dec_ref_known(v_snd_1117_, 1);
lean_del_object(v___x_1119_);
lean_dec(v_fst_1116_);
v_a_1242_ = lean_ctor_get(v___x_1236_, 0);
lean_inc(v_a_1242_);
lean_dec_ref_known(v___x_1236_, 1);
v_tag_1243_ = 1;
struct lean_results_1 _res = {v_a_1242_, v_tag_1243_};
return _res;
}
}
else
{
lean_object* v_term_1244_; 
v_term_1244_ = lean_ctor_get(v_a_1121_, 1);
lean_inc(v_term_1244_);
v_____do__lift_1163_ = v_term_1244_;
v___y_1164_ = v___y_1095_;
v___y_1165_ = v___y_1096_;
v___y_1166_ = v___y_1097_;
v___y_1167_ = v___y_1098_;
v___y_1168_ = v___y_1099_;
v___y_1169_ = v___y_1100_;
goto v___jp_1162_;
}
v___jp_1122_:
{
lean_object* v_term_1131_; lean_object* v_proof_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___y_1138_; uint8_t v___y_1139_; 
v_term_1131_ = lean_ctor_get(v_a_1121_, 1);
v_proof_1132_ = lean_ctor_get(v_a_1121_, 2);
lean_inc_ref(v___y_1123_);
v___x_1133_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1133_, 0, v___y_1123_);
v___x_1134_ = lean_box(0);
v___x_1135_ = lean_box(v___x_1114_);
v___x_1136_ = lean_box(v___x_1114_);
lean_inc(v___y_1128_);
lean_inc_ref(v___y_1127_);
lean_inc(v___y_1126_);
lean_inc_ref(v___y_1125_);
lean_inc(v_proof_1132_);
v___x_1137_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabTermEnsuringType___boxed), 12, 9);
lean_closure_set(v___x_1137_, 0, v_proof_1132_);
lean_closure_set(v___x_1137_, 1, v___x_1133_);
lean_closure_set(v___x_1137_, 2, v___x_1135_);
lean_closure_set(v___x_1137_, 3, v___x_1136_);
lean_closure_set(v___x_1137_, 4, v___x_1134_);
lean_closure_set(v___x_1137_, 5, v___y_1125_);
lean_closure_set(v___x_1137_, 6, v___y_1126_);
lean_closure_set(v___x_1137_, 7, v___y_1127_);
lean_closure_set(v___x_1137_, 8, v___y_1128_);
{
struct lean_results_1 _res = l_Lean_Core_withFreshMacroScope___redArg(v___x_1137_, v___y_1129_, v___y_1130_);
v___y_1138_ = _res.v0;
v___y_1139_ = _res.v1;
}
if (v___y_1139_ == 0)
{
if (lean_obj_tag(v_fst_1116_) == 1)
{
lean_object* v_val_1140_; lean_object* v_fst_1141_; lean_object* v_snd_1142_; lean_object* v___y_1143_; uint8_t v___y_1144_; 
lean_del_object(v___x_1119_);
v_val_1140_ = lean_ctor_get(v_fst_1116_, 0);
lean_inc(v_val_1140_);
lean_dec_ref_known(v_fst_1116_, 1);
v_fst_1141_ = lean_ctor_get(v_val_1140_, 0);
lean_inc(v_fst_1141_);
v_snd_1142_ = lean_ctor_get(v_val_1140_, 1);
lean_inc(v_snd_1142_);
lean_dec(v_val_1140_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeSyntheticMVarsUsingDefault(v___y_1125_, v___y_1126_, v___y_1127_, v___y_1128_, v___y_1129_, v___y_1130_);
v___y_1143_ = _res.v0;
v___y_1144_ = _res.v1;
}
if (v___y_1144_ == 0)
{
lean_object* v_toCold_1145_; lean_object* v_currRecDepth_1146_; lean_object* v_ref_1147_; uint16_t v_optionFlags_1148_; uint8_t v_suppressElabErrors_1149_; uint8_t v_checkDeprecated_1150_; uint8_t v_isRecordingDeps_1151_; lean_object* v_ref_1152_; lean_object* v___x_1153_; lean_object* v___y_1154_; uint8_t v___y_1155_; 
lean_dec(v___y_1143_);
v_toCold_1145_ = lean_ctor_get(v___y_1129_, 0);
v_currRecDepth_1146_ = lean_ctor_get(v___y_1129_, 1);
v_ref_1147_ = lean_ctor_get(v___y_1129_, 2);
v_optionFlags_1148_ = lean_ctor_get_uint16(v___y_1129_, sizeof(void*)*3);
v_suppressElabErrors_1149_ = lean_ctor_get_uint8(v___y_1129_, sizeof(void*)*3 + 2);
v_checkDeprecated_1150_ = lean_ctor_get_uint8(v___y_1129_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1151_ = lean_ctor_get_uint8(v___y_1129_, sizeof(void*)*3 + 4);
v_ref_1152_ = l_Lean_replaceRef(v_term_1131_, v_ref_1147_);
lean_inc(v_currRecDepth_1146_);
lean_inc_ref(v_toCold_1145_);
v___x_1153_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1153_, 0, v_toCold_1145_);
lean_ctor_set(v___x_1153_, 1, v_currRecDepth_1146_);
lean_ctor_set(v___x_1153_, 2, v_ref_1152_);
lean_ctor_set_uint16(v___x_1153_, sizeof(void*)*3, v_optionFlags_1148_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*3 + 2, v_suppressElabErrors_1149_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*3 + 3, v_checkDeprecated_1150_);
lean_ctor_set_uint8(v___x_1153_, sizeof(void*)*3 + 4, v_isRecordingDeps_1151_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCalcTrans(v_fst_1141_, v_snd_1142_, v___y_1138_, v___y_1123_, v___y_1127_, v___y_1128_, v___x_1153_, v___y_1130_);
v___y_1154_ = _res.v0;
v___y_1155_ = _res.v1;
}
lean_dec_ref_known(v___x_1153_, 3);
lean_dec(v_snd_1142_);
if (v___y_1155_ == 0)
{
v___y_1109_ = v___y_1124_;
v_____do__lift_1110_ = v___y_1154_;
goto v___jp_1108_;
}
else
{
uint8_t v_tag_1156_; 
lean_dec_ref(v___y_1124_);
v_tag_1156_ = 1;
struct lean_results_1 _res = {v___y_1154_, v_tag_1156_};
return _res;
}
}
else
{
uint8_t v_tag_1157_; 
lean_dec(v_snd_1142_);
lean_dec(v_fst_1141_);
lean_dec(v___y_1138_);
lean_dec_ref(v___y_1124_);
lean_dec_ref(v___y_1123_);
v_tag_1157_ = 1;
struct lean_results_1 _res = {v___y_1143_, v_tag_1157_};
return _res;
}
}
else
{
lean_object* v___x_1159_; 
lean_dec(v_fst_1116_);
if (v_isShared_1120_ == 0)
{
lean_ctor_set(v___x_1119_, 1, v___y_1123_);
lean_ctor_set(v___x_1119_, 0, v___y_1138_);
v___x_1159_ = v___x_1119_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v___y_1138_);
lean_ctor_set(v_reuseFailAlloc_1160_, 1, v___y_1123_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
v___y_1109_ = v___y_1124_;
v_____do__lift_1110_ = v___x_1159_;
goto v___jp_1108_;
}
}
}
else
{
uint8_t v_tag_1161_; 
lean_dec_ref(v___y_1124_);
lean_dec_ref(v___y_1123_);
lean_del_object(v___x_1119_);
lean_dec(v_fst_1116_);
v_tag_1161_ = 1;
struct lean_results_1 _res = {v___y_1138_, v_tag_1161_};
return _res;
}
}
v___jp_1162_:
{
lean_object* v___y_1170_; uint8_t v___y_1171_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabType(v_____do__lift_1163_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
v___y_1170_ = _res.v0;
v___y_1171_ = _res.v1;
}
if (v___y_1171_ == 0)
{
lean_object* v___y_1172_; uint8_t v___y_1173_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v___y_1170_);
v___y_1172_ = _res.v0;
v___y_1173_ = _res.v1;
}
if (v___y_1173_ == 0)
{
if (lean_obj_tag(v___y_1172_) == 1)
{
lean_object* v_val_1174_; lean_object* v_snd_1175_; lean_object* v___x_1177_; uint8_t v_isShared_1178_; uint8_t v_isSharedCheck_1223_; 
v_val_1174_ = lean_ctor_get(v___y_1172_, 0);
lean_inc(v_val_1174_);
lean_dec_ref_known(v___y_1172_, 1);
v_snd_1175_ = lean_ctor_get(v_val_1174_, 1);
v_isSharedCheck_1223_ = !lean_is_exclusive(v_val_1174_);
if (v_isSharedCheck_1223_ == 0)
{
lean_object* v_unused_1224_; 
v_unused_1224_ = lean_ctor_get(v_val_1174_, 0);
lean_dec(v_unused_1224_);
v___x_1177_ = v_val_1174_;
v_isShared_1178_ = v_isSharedCheck_1223_;
goto v_resetjp_1176_;
}
else
{
lean_inc(v_snd_1175_);
lean_dec(v_val_1174_);
v___x_1177_ = lean_box(0);
v_isShared_1178_ = v_isSharedCheck_1223_;
goto v_resetjp_1176_;
}
v_resetjp_1176_:
{
if (lean_obj_tag(v_snd_1117_) == 1)
{
lean_object* v_fst_1179_; lean_object* v_snd_1180_; lean_object* v___x_1182_; uint8_t v_isShared_1183_; uint8_t v_isSharedCheck_1221_; 
v_fst_1179_ = lean_ctor_get(v_snd_1175_, 0);
v_snd_1180_ = lean_ctor_get(v_snd_1175_, 1);
v_isSharedCheck_1221_ = !lean_is_exclusive(v_snd_1175_);
if (v_isSharedCheck_1221_ == 0)
{
v___x_1182_ = v_snd_1175_;
v_isShared_1183_ = v_isSharedCheck_1221_;
goto v_resetjp_1181_;
}
else
{
lean_inc(v_snd_1180_);
lean_inc(v_fst_1179_);
lean_dec(v_snd_1175_);
v___x_1182_ = lean_box(0);
v_isShared_1183_ = v_isSharedCheck_1221_;
goto v_resetjp_1181_;
}
v_resetjp_1181_:
{
lean_object* v_val_1184_; lean_object* v___y_1185_; uint8_t v___y_1186_; 
v_val_1184_ = lean_ctor_get(v_snd_1117_, 0);
lean_inc_n(v_val_1184_, 2);
lean_dec_ref_known(v_snd_1117_, 1);
lean_inc(v_fst_1179_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_fst_1179_, v_val_1184_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
v___y_1185_ = _res.v0;
v___y_1186_ = _res.v1;
}
if (v___y_1186_ == 0)
{
uint8_t v___x_1187_; 
v___x_1187_ = lean_unbox(v___y_1185_);
lean_dec(v___y_1185_);
if (v___x_1187_ == 0)
{
lean_object* v___x_1188_; 
lean_inc(v_fst_1179_);
v___x_1188_ = lean_infer_type(v_fst_1179_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
if (lean_ptr_tag(v___x_1188_) == 0)
{
lean_object* v_a_1189_; lean_object* v___x_1190_; 
v_a_1189_ = lean_ctor_get(v___x_1188_, 0);
lean_inc(v_a_1189_);
lean_dec_ref_known(v___x_1188_, 1);
lean_inc(v_val_1184_);
v___x_1190_ = lean_infer_type(v_val_1184_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
if (lean_ptr_tag(v___x_1190_) == 0)
{
lean_object* v_a_1191_; lean_object* v_term_1192_; lean_object* v___x_1193_; lean_object* v___x_1194_; lean_object* v___x_1195_; lean_object* v___x_1197_; 
v_a_1191_ = lean_ctor_get(v___x_1190_, 0);
lean_inc(v_a_1191_);
lean_dec_ref_known(v___x_1190_, 1);
v_term_1192_ = lean_ctor_get(v_a_1121_, 1);
v___x_1193_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1);
v___x_1194_ = l_Lean_MessageData_ofExpr(v_fst_1179_);
v___x_1195_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3);
if (v_isShared_1183_ == 0)
{
lean_ctor_set_tag(v___x_1182_, 8);
lean_ctor_set(v___x_1182_, 1, v___x_1195_);
lean_ctor_set(v___x_1182_, 0, v___x_1194_);
v___x_1197_ = v___x_1182_;
goto v_reusejp_1196_;
}
else
{
lean_object* v_reuseFailAlloc_1215_; 
v_reuseFailAlloc_1215_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1215_, 0, v___x_1194_);
lean_ctor_set(v_reuseFailAlloc_1215_, 1, v___x_1195_);
v___x_1197_ = v_reuseFailAlloc_1215_;
goto v_reusejp_1196_;
}
v_reusejp_1196_:
{
lean_object* v___x_1198_; lean_object* v___x_1200_; 
v___x_1198_ = l_Lean_MessageData_ofExpr(v_a_1189_);
if (v_isShared_1178_ == 0)
{
lean_ctor_set_tag(v___x_1177_, 8);
lean_ctor_set(v___x_1177_, 1, v___x_1198_);
lean_ctor_set(v___x_1177_, 0, v___x_1197_);
v___x_1200_ = v___x_1177_;
goto v_reusejp_1199_;
}
else
{
lean_object* v_reuseFailAlloc_1214_; 
v_reuseFailAlloc_1214_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1214_, 0, v___x_1197_);
lean_ctor_set(v_reuseFailAlloc_1214_, 1, v___x_1198_);
v___x_1200_ = v_reuseFailAlloc_1214_;
goto v_reusejp_1199_;
}
v_reusejp_1199_:
{
lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___y_1211_; uint8_t v___y_1212_; 
v___x_1201_ = l_Lean_indentD(v___x_1200_);
v___x_1202_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1202_, 0, v___x_1193_);
lean_ctor_set(v___x_1202_, 1, v___x_1201_);
v___x_1203_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__5, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__5_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__5);
v___x_1204_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1204_, 0, v___x_1202_);
lean_ctor_set(v___x_1204_, 1, v___x_1203_);
v___x_1205_ = l_Lean_MessageData_ofExpr(v_val_1184_);
v___x_1206_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1206_, 0, v___x_1205_);
lean_ctor_set(v___x_1206_, 1, v___x_1195_);
v___x_1207_ = l_Lean_MessageData_ofExpr(v_a_1191_);
v___x_1208_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1208_, 0, v___x_1206_);
lean_ctor_set(v___x_1208_, 1, v___x_1207_);
v___x_1209_ = l_Lean_indentD(v___x_1208_);
v___x_1210_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1210_, 0, v___x_1204_);
lean_ctor_set(v___x_1210_, 1, v___x_1209_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___redArg(v_term_1192_, v___x_1210_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
v___y_1211_ = _res.v0;
v___y_1212_ = _res.v1;
}
if (v___y_1212_ == 0)
{
lean_dec(v___y_1211_);
v___y_1123_ = v___y_1170_;
v___y_1124_ = v_snd_1180_;
v___y_1125_ = v___y_1164_;
v___y_1126_ = v___y_1165_;
v___y_1127_ = v___y_1166_;
v___y_1128_ = v___y_1167_;
v___y_1129_ = v___y_1168_;
v___y_1130_ = v___y_1169_;
goto v___jp_1122_;
}
else
{
uint8_t v_tag_1213_; 
lean_dec(v_snd_1180_);
lean_dec(v___y_1170_);
lean_del_object(v___x_1119_);
lean_dec(v_fst_1116_);
v_tag_1213_ = 1;
struct lean_results_1 _res = {v___y_1211_, v_tag_1213_};
return _res;
}
}
}
}
else
{
lean_object* v_a_1216_; uint8_t v_tag_1217_; 
lean_dec(v_a_1189_);
lean_dec(v_val_1184_);
lean_del_object(v___x_1182_);
lean_dec(v_snd_1180_);
lean_dec(v_fst_1179_);
lean_del_object(v___x_1177_);
lean_dec(v___y_1170_);
lean_del_object(v___x_1119_);
lean_dec(v_fst_1116_);
v_a_1216_ = lean_ctor_get(v___x_1190_, 0);
lean_inc(v_a_1216_);
lean_dec_ref_known(v___x_1190_, 1);
v_tag_1217_ = 1;
struct lean_results_1 _res = {v_a_1216_, v_tag_1217_};
return _res;
}
}
else
{
lean_object* v_a_1218_; uint8_t v_tag_1219_; 
lean_dec(v_val_1184_);
lean_del_object(v___x_1182_);
lean_dec(v_snd_1180_);
lean_dec(v_fst_1179_);
lean_del_object(v___x_1177_);
lean_dec(v___y_1170_);
lean_del_object(v___x_1119_);
lean_dec(v_fst_1116_);
v_a_1218_ = lean_ctor_get(v___x_1188_, 0);
lean_inc(v_a_1218_);
lean_dec_ref_known(v___x_1188_, 1);
v_tag_1219_ = 1;
struct lean_results_1 _res = {v_a_1218_, v_tag_1219_};
return _res;
}
}
else
{
lean_dec(v_val_1184_);
lean_del_object(v___x_1182_);
lean_dec(v_fst_1179_);
lean_del_object(v___x_1177_);
v___y_1123_ = v___y_1170_;
v___y_1124_ = v_snd_1180_;
v___y_1125_ = v___y_1164_;
v___y_1126_ = v___y_1165_;
v___y_1127_ = v___y_1166_;
v___y_1128_ = v___y_1167_;
v___y_1129_ = v___y_1168_;
v___y_1130_ = v___y_1169_;
goto v___jp_1122_;
}
}
else
{
uint8_t v_tag_1220_; 
lean_dec(v_val_1184_);
lean_del_object(v___x_1182_);
lean_dec(v_snd_1180_);
lean_dec(v_fst_1179_);
lean_del_object(v___x_1177_);
lean_dec(v___y_1170_);
lean_del_object(v___x_1119_);
lean_dec(v_fst_1116_);
v_tag_1220_ = 1;
struct lean_results_1 _res = {v___y_1185_, v_tag_1220_};
return _res;
}
}
}
else
{
lean_object* v_snd_1222_; 
lean_del_object(v___x_1177_);
lean_dec(v_snd_1117_);
v_snd_1222_ = lean_ctor_get(v_snd_1175_, 1);
lean_inc(v_snd_1222_);
lean_dec(v_snd_1175_);
v___y_1123_ = v___y_1170_;
v___y_1124_ = v_snd_1222_;
v___y_1125_ = v___y_1164_;
v___y_1126_ = v___y_1165_;
v___y_1127_ = v___y_1166_;
v___y_1128_ = v___y_1167_;
v___y_1129_ = v___y_1168_;
v___y_1130_ = v___y_1169_;
goto v___jp_1122_;
}
}
}
else
{
lean_object* v_term_1225_; lean_object* v___x_1226_; lean_object* v___x_1227_; lean_object* v___x_1228_; lean_object* v___y_1229_; uint8_t v___y_1230_; 
lean_dec(v___y_1172_);
lean_del_object(v___x_1119_);
v_term_1225_ = lean_ctor_get(v_a_1121_, 1);
v___x_1226_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__7);
v___x_1227_ = l_Lean_indentExpr(v___y_1170_);
v___x_1228_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1228_, 0, v___x_1226_);
lean_ctor_set(v___x_1228_, 1, v___x_1227_);
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___redArg(v_term_1225_, v___x_1228_, v___y_1164_, v___y_1165_, v___y_1166_, v___y_1167_, v___y_1168_, v___y_1169_);
v___y_1229_ = _res.v0;
v___y_1230_ = _res.v1;
}
if (v___y_1230_ == 0)
{
lean_object* v___x_1231_; 
lean_dec(v___y_1229_);
v___x_1231_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1231_, 0, v_fst_1116_);
lean_ctor_set(v___x_1231_, 1, v_snd_1117_);
v_a_1103_ = v___x_1231_;
goto v___jp_1102_;
}
else
{
uint8_t v_tag_1232_; 
lean_dec(v_snd_1117_);
lean_dec(v_fst_1116_);
v_tag_1232_ = 1;
struct lean_results_1 _res = {v___y_1229_, v_tag_1232_};
return _res;
}
}
}
else
{
uint8_t v_tag_1233_; 
lean_dec(v___y_1170_);
lean_del_object(v___x_1119_);
lean_dec(v_snd_1117_);
lean_dec(v_fst_1116_);
v_tag_1233_ = 1;
struct lean_results_1 _res = {v___y_1172_, v_tag_1233_};
return _res;
}
}
else
{
uint8_t v_tag_1234_; 
lean_del_object(v___x_1119_);
lean_dec(v_snd_1117_);
lean_dec(v_fst_1116_);
v_tag_1234_ = 1;
struct lean_results_1 _res = {v___y_1170_, v_tag_1234_};
return _res;
}
}
}
}
v___jp_1102_:
{
size_t v___x_1104_; size_t v___x_1105_; 
v___x_1104_ = ((size_t)1ULL);
v___x_1105_ = lean_usize_add(v_i_1093_, v___x_1104_);
v_i_1093_ = v___x_1105_;
v_b_1094_ = v_a_1103_;
goto _start;
}
v___jp_1108_:
{
lean_object* v___x_1111_; lean_object* v___x_1112_; lean_object* v___x_1113_; 
v___x_1111_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1111_, 0, v_____do__lift_1110_);
v___x_1112_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1112_, 0, v___y_1109_);
v___x_1113_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1113_, 0, v___x_1111_);
lean_ctor_set(v___x_1113_, 1, v___x_1112_);
v_a_1103_ = v___x_1113_;
goto v___jp_1102_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___boxed(lean_object* v_as_1246_, lean_object* v_sz_1247_, lean_object* v_i_1248_, lean_object* v_b_1249_, lean_object* v___y_1250_, lean_object* v___y_1251_, lean_object* v___y_1252_, lean_object* v___y_1253_, lean_object* v___y_1254_, lean_object* v___y_1255_, lean_object* v___y_1256_){
_start:
{
size_t v_sz_boxed_1257_; size_t v_i_boxed_1258_; lean_object* v_res_1259_; 
v_sz_boxed_1257_ = lean_unbox_usize(v_sz_1247_);
lean_dec(v_sz_1247_);
v_i_boxed_1258_ = lean_unbox_usize(v_i_1248_);
lean_dec(v_i_1248_);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1(v_as_1246_, v_sz_boxed_1257_, v_i_boxed_1258_, v_b_1249_, v___y_1250_, v___y_1251_, v___y_1252_, v___y_1253_, v___y_1254_, v___y_1255_);
v_res_1259_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1259_, 0, _res.v0);
}
lean_dec(v___y_1255_);
lean_dec_ref(v___y_1254_);
lean_dec(v___y_1253_);
lean_dec_ref(v___y_1252_);
lean_dec(v___y_1251_);
lean_dec_ref(v___y_1250_);
lean_dec_ref(v_as_1246_);
return v_res_1259_;
}
}
static lean_object* _init_l_Lean_Elab_Term_elabCalcSteps___closed__4(void){
_start:
{
lean_object* v___x_1265_; lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; lean_object* v___x_1269_; lean_object* v___x_1270_; 
v___x_1265_ = ((lean_object*)(l_Lean_Elab_Term_elabCalcSteps___closed__3));
v___x_1266_ = lean_unsigned_to_nat(14u);
v___x_1267_ = lean_unsigned_to_nat(22u);
v___x_1268_ = ((lean_object*)(l_Lean_Elab_Term_elabCalcSteps___closed__2));
v___x_1269_ = ((lean_object*)(l_Lean_Elab_Term_elabCalcSteps___closed__1));
v___x_1270_ = l_mkPanicMessageWithDecl(v___x_1269_, v___x_1268_, v___x_1267_, v___x_1266_, v___x_1265_);
return v___x_1270_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabCalcSteps(lean_object* v_steps_1271_, lean_object* v_a_1272_, lean_object* v_a_1273_, lean_object* v_a_1274_, lean_object* v_a_1275_, lean_object* v_a_1276_, lean_object* v_a_1277_){
_start:
{
lean_object* v___x_1279_; size_t v_sz_1280_; size_t v___x_1281_; lean_object* v___y_1282_; uint8_t v___y_1283_; 
v___x_1279_ = ((lean_object*)(l_Lean_Elab_Term_elabCalcSteps___closed__0));
v_sz_1280_ = lean_array_size(v_steps_1271_);
v___x_1281_ = ((size_t)0ULL);
{
struct lean_results_1 _res = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1(v_steps_1271_, v_sz_1280_, v___x_1281_, v___x_1279_, v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_);
v___y_1282_ = _res.v0;
v___y_1283_ = _res.v1;
}
if (v___y_1283_ == 0)
{
lean_object* v_fst_1284_; lean_object* v___y_1285_; uint8_t v___y_1286_; 
v_fst_1284_ = lean_ctor_get(v___y_1282_, 0);
lean_inc(v_fst_1284_);
lean_dec(v___y_1282_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_synthesizeSyntheticMVarsUsingDefault(v_a_1272_, v_a_1273_, v_a_1274_, v_a_1275_, v_a_1276_, v_a_1277_);
v___y_1285_ = _res.v0;
v___y_1286_ = _res.v1;
}
if (v___y_1286_ == 0)
{
lean_dec(v___y_1285_);
if (!lean_is_scalar(v_fst_1284_))
{
lean_object* v_val_1290_; uint8_t v_tag_1291_; 
v_val_1290_ = lean_ctor_get(v_fst_1284_, 0);
lean_inc(v_val_1290_);
lean_dec_ref_known(v_fst_1284_, 1);
v_tag_1291_ = 0;
struct lean_results_1 _res = {v_val_1290_, v_tag_1291_};
return _res;
}
else
{
lean_object* v___x_1287_; lean_object* v___x_1288_; uint8_t v_tag_1289_; 
v___x_1287_ = lean_obj_once(&l_Lean_Elab_Term_elabCalcSteps___closed__4, &l_Lean_Elab_Term_elabCalcSteps___closed__4_once, _init_l_Lean_Elab_Term_elabCalcSteps___closed__4);
v___x_1288_ = l_panic___at___00Lean_Elab_Term_elabCalcSteps_spec__2(v___x_1287_);
v_tag_1289_ = 0;
struct lean_results_1 _res = {v___x_1288_, v_tag_1289_};
return _res;
}
}
else
{
uint8_t v_tag_1292_; 
lean_dec(v_fst_1284_);
v_tag_1292_ = 1;
struct lean_results_1 _res = {v___y_1285_, v_tag_1292_};
return _res;
}
}
else
{
uint8_t v_tag_1293_; 
v_tag_1293_ = 1;
struct lean_results_1 _res = {v___y_1282_, v_tag_1293_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabCalcSteps___boxed(lean_object* v_steps_1294_, lean_object* v_a_1295_, lean_object* v_a_1296_, lean_object* v_a_1297_, lean_object* v_a_1298_, lean_object* v_a_1299_, lean_object* v_a_1300_, lean_object* v_a_1301_){
_start:
{
lean_object* v_res_1302_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabCalcSteps(v_steps_1294_, v_a_1295_, v_a_1296_, v_a_1297_, v_a_1298_, v_a_1299_, v_a_1300_);
v_res_1302_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1302_, 0, _res.v0);
}
lean_dec(v_a_1300_);
lean_dec_ref(v_a_1299_);
lean_dec(v_a_1298_);
lean_dec_ref(v_a_1297_);
lean_dec(v_a_1296_);
lean_dec_ref(v_a_1295_);
lean_dec_ref(v_steps_1294_);
return v_res_1302_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0(lean_object* v_00_u03b1_1303_, lean_object* v_ref_1304_, lean_object* v_msg_1305_, lean_object* v___y_1306_, lean_object* v___y_1307_, lean_object* v___y_1308_, lean_object* v___y_1309_, lean_object* v___y_1310_, lean_object* v___y_1311_){
_start:
{
return l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___redArg(v_ref_1304_, v_msg_1305_, v___y_1306_, v___y_1307_, v___y_1308_, v___y_1309_, v___y_1310_, v___y_1311_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0___boxed(lean_object* v_00_u03b1_1315_, lean_object* v_ref_1316_, lean_object* v_msg_1317_, lean_object* v___y_1318_, lean_object* v___y_1319_, lean_object* v___y_1320_, lean_object* v___y_1321_, lean_object* v___y_1322_, lean_object* v___y_1323_, lean_object* v___y_1324_){
_start:
{
lean_object* v_res_1325_; 
{
struct lean_results_1 _res = l_Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0(v_00_u03b1_1315_, v_ref_1316_, v_msg_1317_, v___y_1318_, v___y_1319_, v___y_1320_, v___y_1321_, v___y_1322_, v___y_1323_);
v_res_1325_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1325_, 0, _res.v0);
}
lean_dec(v___y_1323_);
lean_dec_ref(v___y_1322_);
lean_dec(v___y_1321_);
lean_dec_ref(v___y_1320_);
lean_dec(v___y_1319_);
lean_dec_ref(v___y_1318_);
lean_dec(v_ref_1316_);
return v_res_1325_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0(lean_object* v_00_u03b1_1326_, lean_object* v_msg_1327_, lean_object* v___y_1328_, lean_object* v___y_1329_, lean_object* v___y_1330_, lean_object* v___y_1331_, lean_object* v___y_1332_, lean_object* v___y_1333_){
_start:
{
return l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___redArg(v_msg_1327_, v___y_1328_, v___y_1329_, v___y_1330_, v___y_1331_, v___y_1332_, v___y_1333_);
}
}
LEAN_EXPORT lean_object* l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0___boxed(lean_object* v_00_u03b1_1337_, lean_object* v_msg_1338_, lean_object* v___y_1339_, lean_object* v___y_1340_, lean_object* v___y_1341_, lean_object* v___y_1342_, lean_object* v___y_1343_, lean_object* v___y_1344_, lean_object* v___y_1345_){
_start:
{
lean_object* v_res_1346_; 
{
struct lean_results_1 _res = l_Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0(v_00_u03b1_1337_, v_msg_1338_, v___y_1339_, v___y_1340_, v___y_1341_, v___y_1342_, v___y_1343_, v___y_1344_);
v_res_1346_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1346_, 0, _res.v0);
}
lean_dec(v___y_1344_);
lean_dec_ref(v___y_1343_);
lean_dec(v___y_1342_);
lean_dec_ref(v___y_1341_);
lean_dec(v___y_1340_);
lean_dec_ref(v___y_1339_);
return v_res_1346_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2(lean_object* v_msgData_1347_, lean_object* v_macroStack_1348_, lean_object* v___y_1349_, lean_object* v___y_1350_, lean_object* v___y_1351_, lean_object* v___y_1352_, lean_object* v___y_1353_, lean_object* v___y_1354_){
_start:
{
return l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___redArg(v_msgData_1347_, v_macroStack_1348_, v___y_1353_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2___boxed(lean_object* v_msgData_1358_, lean_object* v_macroStack_1359_, lean_object* v___y_1360_, lean_object* v___y_1361_, lean_object* v___y_1362_, lean_object* v___y_1363_, lean_object* v___y_1364_, lean_object* v___y_1365_, lean_object* v___y_1366_){
_start:
{
lean_object* v_res_1367_; 
{
struct lean_results_1 _res = l_Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2(v_msgData_1358_, v_macroStack_1359_, v___y_1360_, v___y_1361_, v___y_1362_, v___y_1363_, v___y_1364_, v___y_1365_);
v_res_1367_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1367_, 0, _res.v0);
}
lean_dec(v___y_1365_);
lean_dec_ref(v___y_1364_);
lean_dec(v___y_1363_);
lean_dec_ref(v___y_1362_);
lean_dec(v___y_1361_);
lean_dec_ref(v___y_1360_);
return v_res_1367_;
}
}
static lean_object* _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_1368_; lean_object* v___x_1369_; lean_object* v___x_1370_; 
v___x_1368_ = lean_box(0);
v___x_1369_ = l_Lean_Elab_abortTermExceptionId;
v___x_1370_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_1370_, 0, v___x_1369_);
lean_ctor_set(v___x_1370_, 1, v___x_1368_);
return v___x_1370_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg(){
_start:
{
lean_object* v___x_1372_; uint8_t v_tag_1373_; 
v___x_1372_ = lean_obj_once(&l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg___closed__0, &l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg___closed__0_once, _init_l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg___closed__0);
v_tag_1373_ = 1;
struct lean_results_1 _res = {v___x_1372_, v_tag_1373_};
return _res;
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg___boxed(lean_object* v___y_1374_){
_start:
{
lean_object* v_res_1375_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg();
v_res_1375_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1375_, 0, _res.v0);
}
return v_res_1375_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0(lean_object* v_00_u03b1_1376_, lean_object* v___y_1377_, lean_object* v___y_1378_, lean_object* v___y_1379_, lean_object* v___y_1380_){
_start:
{
return l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg();
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___boxed(lean_object* v_00_u03b1_1384_, lean_object* v___y_1385_, lean_object* v___y_1386_, lean_object* v___y_1387_, lean_object* v___y_1388_, lean_object* v___y_1389_){
_start:
{
lean_object* v_res_1390_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0(v_00_u03b1_1384_, v___y_1385_, v___y_1386_, v___y_1387_, v___y_1388_);
v_res_1390_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1390_, 0, _res.v0);
}
lean_dec(v___y_1388_);
lean_dec_ref(v___y_1387_);
lean_dec(v___y_1386_);
lean_dec_ref(v___y_1385_);
return v_res_1390_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___redArg(lean_object* v_msg_1391_, lean_object* v___y_1392_, lean_object* v___y_1393_, lean_object* v___y_1394_, lean_object* v___y_1395_){
_start:
{
lean_object* v___f_1397_; lean_object* v___x_4846__overap_1398_; lean_object* v___x_1399_; 
v___f_1397_ = ((lean_object*)(l_panic___at___00Lean_Elab_Term_mkCalcTrans_spec__1___closed__0));
v___x_4846__overap_1398_ = lean_panic_fn_borrowed(v___f_1397_, v_msg_1391_);
lean_inc(v___y_1395_);
lean_inc_ref(v___y_1394_);
lean_inc(v___y_1393_);
lean_inc_ref(v___y_1392_);
v___x_1399_ = lean_apply_5(v___x_4846__overap_1398_, v___y_1392_, v___y_1393_, v___y_1394_, v___y_1395_, lean_box(0));
struct lean_results_1 _res;
_res.v0 = lean_ctor_get(v___x_1399_, 0);
lean_inc(_res.v0);
_res.v1 = lean_ptr_tag(v___x_1399_);
lean_dec_ref(v___x_1399_);
return _res;
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___redArg___boxed(lean_object* v_msg_1400_, lean_object* v___y_1401_, lean_object* v___y_1402_, lean_object* v___y_1403_, lean_object* v___y_1404_, lean_object* v___y_1405_){
_start:
{
lean_object* v_res_1406_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___redArg(v_msg_1400_, v___y_1401_, v___y_1402_, v___y_1403_, v___y_1404_);
v_res_1406_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1406_, 0, _res.v0);
}
lean_dec(v___y_1404_);
lean_dec_ref(v___y_1403_);
lean_dec(v___y_1402_);
lean_dec_ref(v___y_1401_);
return v_res_1406_;
}
}
LEAN_EXPORT struct lean_results_1 l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2(lean_object* v_00_u03b1_1407_, lean_object* v_msg_1408_, lean_object* v___y_1409_, lean_object* v___y_1410_, lean_object* v___y_1411_, lean_object* v___y_1412_){
_start:
{
return l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___redArg(v_msg_1408_, v___y_1409_, v___y_1410_, v___y_1411_, v___y_1412_);
}
}
LEAN_EXPORT lean_object* l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___boxed(lean_object* v_00_u03b1_1416_, lean_object* v_msg_1417_, lean_object* v___y_1418_, lean_object* v___y_1419_, lean_object* v___y_1420_, lean_object* v___y_1421_, lean_object* v___y_1422_){
_start:
{
lean_object* v_res_1423_; 
{
struct lean_results_1 _res = l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2(v_00_u03b1_1416_, v_msg_1417_, v___y_1418_, v___y_1419_, v___y_1420_, v___y_1421_);
v_res_1423_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1423_, 0, _res.v0);
}
lean_dec(v___y_1421_);
lean_dec_ref(v___y_1420_);
lean_dec(v___y_1419_);
lean_dec_ref(v___y_1418_);
return v_res_1423_;
}
}
LEAN_EXPORT uint8_t l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0(uint8_t v_suppressElabErrors_1431_, lean_object* v_x_1432_){
_start:
{
if (lean_obj_tag(v_x_1432_) == 1)
{
lean_object* v_pre_1433_; 
v_pre_1433_ = lean_ctor_get(v_x_1432_, 0);
switch(lean_obj_tag(v_pre_1433_))
{
case 1:
{
lean_object* v_pre_1434_; 
v_pre_1434_ = lean_ctor_get(v_pre_1433_, 0);
switch(lean_obj_tag(v_pre_1434_))
{
case 0:
{
lean_object* v_str_1435_; lean_object* v_str_1436_; lean_object* v___x_1437_; uint8_t v___x_1438_; 
v_str_1435_ = lean_ctor_get(v_x_1432_, 1);
v_str_1436_ = lean_ctor_get(v_pre_1433_, 1);
v___x_1437_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__13));
v___x_1438_ = lean_string_dec_eq(v_str_1436_, v___x_1437_);
if (v___x_1438_ == 0)
{
lean_object* v___x_1439_; uint8_t v___x_1440_; 
v___x_1439_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__0));
v___x_1440_ = lean_string_dec_eq(v_str_1436_, v___x_1439_);
if (v___x_1440_ == 0)
{
return v___x_1440_;
}
else
{
lean_object* v___x_1441_; uint8_t v___x_1442_; 
v___x_1441_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__1));
v___x_1442_ = lean_string_dec_eq(v_str_1435_, v___x_1441_);
if (v___x_1442_ == 0)
{
return v___x_1442_;
}
else
{
return v_suppressElabErrors_1431_;
}
}
}
else
{
lean_object* v___x_1443_; uint8_t v___x_1444_; 
v___x_1443_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__2));
v___x_1444_ = lean_string_dec_eq(v_str_1435_, v___x_1443_);
if (v___x_1444_ == 0)
{
return v___x_1444_;
}
else
{
return v_suppressElabErrors_1431_;
}
}
}
case 1:
{
lean_object* v_pre_1445_; 
v_pre_1445_ = lean_ctor_get(v_pre_1434_, 0);
if (lean_obj_tag(v_pre_1445_) == 0)
{
lean_object* v_str_1446_; lean_object* v_str_1447_; lean_object* v_str_1448_; lean_object* v___x_1449_; uint8_t v___x_1450_; 
v_str_1446_ = lean_ctor_get(v_x_1432_, 1);
v_str_1447_ = lean_ctor_get(v_pre_1433_, 1);
v_str_1448_ = lean_ctor_get(v_pre_1434_, 1);
v___x_1449_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__3));
v___x_1450_ = lean_string_dec_eq(v_str_1448_, v___x_1449_);
if (v___x_1450_ == 0)
{
return v___x_1450_;
}
else
{
lean_object* v___x_1451_; uint8_t v___x_1452_; 
v___x_1451_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__4));
v___x_1452_ = lean_string_dec_eq(v_str_1447_, v___x_1451_);
if (v___x_1452_ == 0)
{
return v___x_1452_;
}
else
{
lean_object* v___x_1453_; uint8_t v___x_1454_; 
v___x_1453_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__5));
v___x_1454_ = lean_string_dec_eq(v_str_1446_, v___x_1453_);
if (v___x_1454_ == 0)
{
return v___x_1454_;
}
else
{
return v_suppressElabErrors_1431_;
}
}
}
}
else
{
uint8_t v___x_1455_; 
v___x_1455_ = 0;
return v___x_1455_;
}
}
default: 
{
uint8_t v___x_1456_; 
v___x_1456_ = 0;
return v___x_1456_;
}
}
}
case 0:
{
lean_object* v_str_1457_; lean_object* v___x_1458_; uint8_t v___x_1459_; 
v_str_1457_ = lean_ctor_get(v_x_1432_, 1);
v___x_1458_ = ((lean_object*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___closed__6));
v___x_1459_ = lean_string_dec_eq(v_str_1457_, v___x_1458_);
if (v___x_1459_ == 0)
{
return v___x_1459_;
}
else
{
return v_suppressElabErrors_1431_;
}
}
default: 
{
uint8_t v___x_1460_; 
v___x_1460_ = 0;
return v___x_1460_;
}
}
}
else
{
uint8_t v___x_1461_; 
v___x_1461_ = 0;
return v___x_1461_;
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___boxed(lean_object* v_suppressElabErrors_1462_, lean_object* v_x_1463_){
_start:
{
uint8_t v_suppressElabErrors_boxed_1464_; uint8_t v_res_1465_; lean_object* v_r_1466_; 
v_suppressElabErrors_boxed_1464_ = lean_unbox(v_suppressElabErrors_1462_);
v_res_1465_ = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0(v_suppressElabErrors_boxed_1464_, v_x_1463_);
lean_dec(v_x_1463_);
v_r_1466_ = lean_box(v_res_1465_);
return v_r_1466_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1(lean_object* v_ref_1467_, lean_object* v_msgData_1468_, uint8_t v_severity_1469_, uint8_t v_isSilent_1470_, lean_object* v___y_1471_, lean_object* v___y_1472_, lean_object* v___y_1473_, lean_object* v___y_1474_){
_start:
{
uint8_t v___y_1477_; lean_object* v___y_1478_; lean_object* v___y_1479_; lean_object* v___y_1480_; lean_object* v___y_1481_; uint8_t v___y_1482_; lean_object* v___y_1483_; lean_object* v_toCold_1484_; lean_object* v___y_1485_; lean_object* v___y_1514_; lean_object* v___y_1515_; uint8_t v___y_1516_; uint8_t v___y_1517_; lean_object* v___y_1518_; uint8_t v___y_1519_; lean_object* v___y_1520_; lean_object* v___y_1521_; lean_object* v___y_1535_; lean_object* v___y_1536_; uint8_t v___y_1537_; lean_object* v___y_1538_; uint8_t v___y_1539_; uint8_t v___y_1540_; lean_object* v___y_1541_; uint8_t v___y_1545_; uint8_t v___y_1546_; uint8_t v___x_1556_; uint8_t v___y_1558_; uint8_t v___x_1564_; 
v___x_1556_ = 2;
v___x_1564_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1469_, v___x_1556_);
if (v___x_1564_ == 0)
{
v___y_1558_ = v___x_1564_;
goto v___jp_1557_;
}
else
{
uint8_t v___x_1565_; 
lean_inc_ref(v_msgData_1468_);
v___x_1565_ = l_Lean_MessageData_hasSyntheticSorry(v_msgData_1468_);
if (v___x_1565_ == 0)
{
v___y_1558_ = v___x_1565_;
goto v___jp_1557_;
}
else
{
lean_object* v___x_1566_; uint8_t v_tag_1567_; 
lean_dec_ref(v_msgData_1468_);
v___x_1566_ = lean_box(0);
v_tag_1567_ = 0;
struct lean_results_1 _res = {v___x_1566_, v_tag_1567_};
return _res;
}
}
v___jp_1476_:
{
lean_object* v_currNamespace_1486_; lean_object* v_openDecls_1487_; lean_object* v___x_1488_; lean_object* v___x_1489_; lean_object* v___x_1490_; lean_object* v___x_1491_; lean_object* v_env_1492_; lean_object* v_nextMacroScope_1493_; lean_object* v_ngen_1494_; lean_object* v_auxDeclNGen_1495_; lean_object* v_traceState_1496_; lean_object* v_cache_1497_; lean_object* v_recordedDeps_1498_; lean_object* v_messages_1499_; lean_object* v_infoState_1500_; lean_object* v_snapshotTasks_1501_; lean_object* v___x_1503_; uint8_t v_isShared_1504_; uint8_t v_isSharedCheck_1512_; 
v_currNamespace_1486_ = lean_ctor_get(v_toCold_1484_, 4);
v_openDecls_1487_ = lean_ctor_get(v_toCold_1484_, 5);
lean_inc(v_openDecls_1487_);
lean_inc(v_currNamespace_1486_);
v___x_1488_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1488_, 0, v_currNamespace_1486_);
lean_ctor_set(v___x_1488_, 1, v_openDecls_1487_);
v___x_1489_ = lean_alloc_ctor(5, 2, 0);
lean_ctor_set(v___x_1489_, 0, v___x_1488_);
lean_ctor_set(v___x_1489_, 1, v___y_1481_);
lean_inc_ref(v___y_1479_);
lean_inc_ref(v___y_1478_);
v___x_1490_ = lean_alloc_ctor(0, 5, 3);
lean_ctor_set(v___x_1490_, 0, v___y_1478_);
lean_ctor_set(v___x_1490_, 1, v___y_1483_);
lean_ctor_set(v___x_1490_, 2, v___y_1480_);
lean_ctor_set(v___x_1490_, 3, v___y_1479_);
lean_ctor_set(v___x_1490_, 4, v___x_1489_);
lean_ctor_set_uint8(v___x_1490_, sizeof(void*)*5, v___y_1482_);
lean_ctor_set_uint8(v___x_1490_, sizeof(void*)*5 + 1, v___y_1477_);
lean_ctor_set_uint8(v___x_1490_, sizeof(void*)*5 + 2, v_isSilent_1470_);
v___x_1491_ = lean_st_ref_take(v___y_1485_);
v_env_1492_ = lean_ctor_get(v___x_1491_, 0);
v_nextMacroScope_1493_ = lean_ctor_get(v___x_1491_, 1);
v_ngen_1494_ = lean_ctor_get(v___x_1491_, 2);
v_auxDeclNGen_1495_ = lean_ctor_get(v___x_1491_, 3);
v_traceState_1496_ = lean_ctor_get(v___x_1491_, 4);
v_cache_1497_ = lean_ctor_get(v___x_1491_, 5);
v_recordedDeps_1498_ = lean_ctor_get(v___x_1491_, 6);
v_messages_1499_ = lean_ctor_get(v___x_1491_, 7);
v_infoState_1500_ = lean_ctor_get(v___x_1491_, 8);
v_snapshotTasks_1501_ = lean_ctor_get(v___x_1491_, 9);
v_isSharedCheck_1512_ = !lean_is_exclusive(v___x_1491_);
if (v_isSharedCheck_1512_ == 0)
{
v___x_1503_ = v___x_1491_;
v_isShared_1504_ = v_isSharedCheck_1512_;
goto v_resetjp_1502_;
}
else
{
lean_inc(v_snapshotTasks_1501_);
lean_inc(v_infoState_1500_);
lean_inc(v_messages_1499_);
lean_inc(v_recordedDeps_1498_);
lean_inc(v_cache_1497_);
lean_inc(v_traceState_1496_);
lean_inc(v_auxDeclNGen_1495_);
lean_inc(v_ngen_1494_);
lean_inc(v_nextMacroScope_1493_);
lean_inc(v_env_1492_);
lean_dec(v___x_1491_);
v___x_1503_ = lean_box(0);
v_isShared_1504_ = v_isSharedCheck_1512_;
goto v_resetjp_1502_;
}
v_resetjp_1502_:
{
lean_object* v___x_1505_; lean_object* v___x_1506_; lean_object* v___x_1508_; 
v___x_1505_ = lean_box(0);
v___x_1506_ = l_Lean_MessageLog_add(v___x_1490_, v_messages_1499_);
if (v_isShared_1504_ == 0)
{
lean_ctor_set(v___x_1503_, 7, v___x_1506_);
v___x_1508_ = v___x_1503_;
goto v_reusejp_1507_;
}
else
{
lean_object* v_reuseFailAlloc_1511_; 
v_reuseFailAlloc_1511_ = lean_alloc_ctor(0, 10, 0);
lean_ctor_set(v_reuseFailAlloc_1511_, 0, v_env_1492_);
lean_ctor_set(v_reuseFailAlloc_1511_, 1, v_nextMacroScope_1493_);
lean_ctor_set(v_reuseFailAlloc_1511_, 2, v_ngen_1494_);
lean_ctor_set(v_reuseFailAlloc_1511_, 3, v_auxDeclNGen_1495_);
lean_ctor_set(v_reuseFailAlloc_1511_, 4, v_traceState_1496_);
lean_ctor_set(v_reuseFailAlloc_1511_, 5, v_cache_1497_);
lean_ctor_set(v_reuseFailAlloc_1511_, 6, v_recordedDeps_1498_);
lean_ctor_set(v_reuseFailAlloc_1511_, 7, v___x_1506_);
lean_ctor_set(v_reuseFailAlloc_1511_, 8, v_infoState_1500_);
lean_ctor_set(v_reuseFailAlloc_1511_, 9, v_snapshotTasks_1501_);
v___x_1508_ = v_reuseFailAlloc_1511_;
goto v_reusejp_1507_;
}
v_reusejp_1507_:
{
lean_object* v___x_1509_; uint8_t v_tag_1510_; 
v___x_1509_ = lean_st_ref_put(v___y_1485_, v___x_1508_);
v_tag_1510_ = 0;
struct lean_results_1 _res = {v___x_1505_, v_tag_1510_};
return _res;
}
}
}
v___jp_1513_:
{
lean_object* v_fileName_1522_; lean_object* v_fileMap_1523_; lean_object* v___x_1524_; lean_object* v___y_1525_; uint8_t v___y_1526_; lean_object* v___x_1527_; lean_object* v___x_1528_; lean_object* v___x_1529_; lean_object* v___x_1530_; 
v_fileName_1522_ = lean_ctor_get(v___y_1518_, 0);
v_fileMap_1523_ = lean_ctor_get(v___y_1518_, 1);
v___x_1524_ = l___private_Lean_Log_0__Lean_MessageData_appendDescriptionWidgetIfNamed(v_msgData_1468_);
{
struct lean_results_1 _res = l_Lean_addMessageContextFull___at___00Lean_throwError___at___00__private_Lean_Elab_Calc_0__Lean_Elab_Term_getRelUniv_spec__0_spec__0(v___x_1524_, v___y_1471_, v___y_1472_, v___y_1473_, v___y_1474_);
v___y_1525_ = _res.v0;
v___y_1526_ = _res.v1;
}
lean_inc_ref_n(v_fileMap_1523_, 2);
v___x_1527_ = l_Lean_FileMap_toPosition(v_fileMap_1523_, v___y_1520_);
lean_dec(v___y_1520_);
v___x_1528_ = l_Lean_FileMap_toPosition(v_fileMap_1523_, v___y_1521_);
lean_dec(v___y_1521_);
v___x_1529_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1529_, 0, v___x_1528_);
v___x_1530_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_annotateFirstHoleWithType_go___closed__11));
if (v___y_1519_ == 0)
{
lean_dec_ref(v___y_1514_);
v___y_1477_ = v___y_1516_;
v___y_1478_ = v_fileName_1522_;
v___y_1479_ = v___x_1530_;
v___y_1480_ = v___x_1529_;
v___y_1481_ = v___y_1525_;
v___y_1482_ = v___y_1517_;
v___y_1483_ = v___x_1527_;
v_toCold_1484_ = v___y_1515_;
v___y_1485_ = v___y_1474_;
goto v___jp_1476_;
}
else
{
uint8_t v___x_1531_; 
lean_inc(v___y_1525_);
v___x_1531_ = l_Lean_MessageData_hasTag(v___y_1514_, v___y_1525_);
if (v___x_1531_ == 0)
{
lean_object* v___x_1532_; uint8_t v_tag_1533_; 
lean_dec_ref_known(v___x_1529_, 1);
lean_dec_ref(v___x_1527_);
lean_dec(v___y_1525_);
v___x_1532_ = lean_box(0);
v_tag_1533_ = 0;
struct lean_results_1 _res = {v___x_1532_, v_tag_1533_};
return _res;
}
else
{
v___y_1477_ = v___y_1516_;
v___y_1478_ = v_fileName_1522_;
v___y_1479_ = v___x_1530_;
v___y_1480_ = v___x_1529_;
v___y_1481_ = v___y_1525_;
v___y_1482_ = v___y_1517_;
v___y_1483_ = v___x_1527_;
v_toCold_1484_ = v___y_1515_;
v___y_1485_ = v___y_1474_;
goto v___jp_1476_;
}
}
}
v___jp_1534_:
{
lean_object* v___x_1542_; 
v___x_1542_ = l_Lean_Syntax_getTailPos_x3f(v___y_1538_, v___y_1540_);
lean_dec(v___y_1538_);
if (!lean_is_scalar(v___x_1542_))
{
lean_object* v_val_1543_; 
v_val_1543_ = lean_ctor_get(v___x_1542_, 0);
lean_inc(v_val_1543_);
lean_dec_ref_known(v___x_1542_, 1);
v___y_1514_ = v___y_1535_;
v___y_1515_ = v___y_1536_;
v___y_1516_ = v___y_1539_;
v___y_1517_ = v___y_1540_;
v___y_1518_ = v___y_1536_;
v___y_1519_ = v___y_1537_;
v___y_1520_ = v___y_1541_;
v___y_1521_ = v_val_1543_;
goto v___jp_1513_;
}
else
{
lean_inc(v___y_1541_);
v___y_1514_ = v___y_1535_;
v___y_1515_ = v___y_1536_;
v___y_1516_ = v___y_1539_;
v___y_1517_ = v___y_1540_;
v___y_1518_ = v___y_1536_;
v___y_1519_ = v___y_1537_;
v___y_1520_ = v___y_1541_;
v___y_1521_ = v___y_1541_;
goto v___jp_1513_;
}
}
v___jp_1544_:
{
lean_object* v_toCold_1547_; lean_object* v_ref_1548_; uint8_t v_suppressElabErrors_1549_; lean_object* v___x_1550_; lean_object* v___f_1551_; lean_object* v_ref_1552_; lean_object* v___x_1553_; 
v_toCold_1547_ = lean_ctor_get(v___y_1473_, 0);
v_ref_1548_ = lean_ctor_get(v___y_1473_, 2);
v_suppressElabErrors_1549_ = lean_ctor_get_uint8(v___y_1473_, sizeof(void*)*3 + 2);
v___x_1550_ = lean_box(v_suppressElabErrors_1549_);
v___f_1551_ = lean_alloc_closure((void*)(l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___lam__0___boxed), 2, 1);
lean_closure_set(v___f_1551_, 0, v___x_1550_);
v_ref_1552_ = l_Lean_replaceRef(v_ref_1467_, v_ref_1548_);
v___x_1553_ = l_Lean_Syntax_getPos_x3f(v_ref_1552_, v___y_1545_);
if (!lean_is_scalar(v___x_1553_))
{
lean_object* v_val_1555_; 
v_val_1555_ = lean_ctor_get(v___x_1553_, 0);
lean_inc(v_val_1555_);
lean_dec_ref_known(v___x_1553_, 1);
v___y_1535_ = v___f_1551_;
v___y_1536_ = v_toCold_1547_;
v___y_1537_ = v_suppressElabErrors_1549_;
v___y_1538_ = v_ref_1552_;
v___y_1539_ = v___y_1546_;
v___y_1540_ = v___y_1545_;
v___y_1541_ = v_val_1555_;
goto v___jp_1534_;
}
else
{
lean_object* v___x_1554_; 
v___x_1554_ = lean_unsigned_to_nat(0u);
v___y_1535_ = v___f_1551_;
v___y_1536_ = v_toCold_1547_;
v___y_1537_ = v_suppressElabErrors_1549_;
v___y_1538_ = v_ref_1552_;
v___y_1539_ = v___y_1546_;
v___y_1540_ = v___y_1545_;
v___y_1541_ = v___x_1554_;
goto v___jp_1534_;
}
}
v___jp_1557_:
{
uint8_t v___x_1559_; uint8_t v___x_1560_; 
v___x_1559_ = 1;
v___x_1560_ = l_Lean_instBEqMessageSeverity_beq(v_severity_1469_, v___x_1559_);
if (v___x_1560_ == 0)
{
v___y_1545_ = v___y_1558_;
v___y_1546_ = v_severity_1469_;
goto v___jp_1544_;
}
else
{
lean_object* v___x_1561_; lean_object* v___x_1562_; uint8_t v___x_1563_; 
v___x_1561_ = l_Lean_Core_instMonadOptionsCoreM_checkedOptions(v___y_1473_);
v___x_1562_ = l_Lean_warningAsError;
v___x_1563_ = l_Lean_Option_get___at___00Lean_Elab_addMacroStack___at___00Lean_throwError___at___00Lean_throwErrorAt___at___00Lean_Elab_Term_elabCalcSteps_spec__0_spec__0_spec__2_spec__4(v___x_1561_, v___x_1562_);
lean_dec_ref(v___x_1561_);
if (v___x_1563_ == 0)
{
v___y_1545_ = v___y_1558_;
v___y_1546_ = v_severity_1469_;
goto v___jp_1544_;
}
else
{
v___y_1545_ = v___y_1558_;
v___y_1546_ = v___x_1556_;
goto v___jp_1544_;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1___boxed(lean_object* v_ref_1568_, lean_object* v_msgData_1569_, lean_object* v_severity_1570_, lean_object* v_isSilent_1571_, lean_object* v___y_1572_, lean_object* v___y_1573_, lean_object* v___y_1574_, lean_object* v___y_1575_, lean_object* v___y_1576_){
_start:
{
uint8_t v_severity_boxed_1577_; uint8_t v_isSilent_boxed_1578_; lean_object* v_res_1579_; 
v_severity_boxed_1577_ = lean_unbox(v_severity_1570_);
v_isSilent_boxed_1578_ = lean_unbox(v_isSilent_1571_);
{
struct lean_results_1 _res = l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1(v_ref_1568_, v_msgData_1569_, v_severity_boxed_1577_, v_isSilent_boxed_1578_, v___y_1572_, v___y_1573_, v___y_1574_, v___y_1575_);
v_res_1579_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1579_, 0, _res.v0);
}
lean_dec(v___y_1575_);
lean_dec_ref(v___y_1574_);
lean_dec(v___y_1573_);
lean_dec_ref(v___y_1572_);
lean_dec(v_ref_1568_);
return v_res_1579_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1(lean_object* v_ref_1580_, lean_object* v_msgData_1581_, lean_object* v___y_1582_, lean_object* v___y_1583_, lean_object* v___y_1584_, lean_object* v___y_1585_){
_start:
{
uint8_t v___x_1587_; uint8_t v___x_1588_; 
v___x_1587_ = 2;
v___x_1588_ = 0;
return l_Lean_logAt___at___00Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1_spec__1(v_ref_1580_, v_msgData_1581_, v___x_1587_, v___x_1588_, v___y_1582_, v___y_1583_, v___y_1584_, v___y_1585_);
}
}
LEAN_EXPORT lean_object* l_Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1___boxed(lean_object* v_ref_1591_, lean_object* v_msgData_1592_, lean_object* v___y_1593_, lean_object* v___y_1594_, lean_object* v___y_1595_, lean_object* v___y_1596_, lean_object* v___y_1597_){
_start:
{
lean_object* v_res_1598_; 
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1(v_ref_1591_, v_msgData_1592_, v___y_1593_, v___y_1594_, v___y_1595_, v___y_1596_);
v_res_1598_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1598_, 0, _res.v0);
}
lean_dec(v___y_1596_);
lean_dec_ref(v___y_1595_);
lean_dec(v___y_1594_);
lean_dec_ref(v___y_1593_);
lean_dec(v_ref_1591_);
return v_res_1598_;
}
}
static lean_object* _init_l_Lean_Elab_Term_throwCalcFailure___redArg___closed__5(void){
_start:
{
lean_object* v___x_1607_; lean_object* v___x_1608_; 
v___x_1607_ = ((lean_object*)(l_Lean_Elab_Term_throwCalcFailure___redArg___closed__4));
v___x_1608_ = l_Lean_stringToMessageData(v___x_1607_);
return v___x_1608_;
}
}
static lean_object* _init_l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7(void){
_start:
{
lean_object* v___x_1610_; lean_object* v___x_1611_; 
v___x_1610_ = ((lean_object*)(l_Lean_Elab_Term_throwCalcFailure___redArg___closed__6));
v___x_1611_ = l_Lean_stringToMessageData(v___x_1610_);
return v___x_1611_;
}
}
static lean_object* _init_l_Lean_Elab_Term_throwCalcFailure___redArg___closed__9(void){
_start:
{
lean_object* v___x_1613_; lean_object* v___x_1614_; lean_object* v___x_1615_; lean_object* v___x_1616_; lean_object* v___x_1617_; lean_object* v___x_1618_; 
v___x_1613_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__10));
v___x_1614_ = lean_unsigned_to_nat(57u);
v___x_1615_ = lean_unsigned_to_nat(133u);
v___x_1616_ = ((lean_object*)(l_Lean_Elab_Term_throwCalcFailure___redArg___closed__8));
v___x_1617_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcTrans___closed__8));
v___x_1618_ = l_mkPanicMessageWithDecl(v___x_1617_, v___x_1616_, v___x_1615_, v___x_1614_, v___x_1613_);
return v___x_1618_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_throwCalcFailure___redArg(lean_object* v_steps_1619_, lean_object* v_expectedType_1620_, lean_object* v_result_1621_, lean_object* v_a_1622_, lean_object* v_a_1623_, lean_object* v_a_1624_, lean_object* v_a_1625_){
_start:
{
lean_object* v___x_1627_; lean_object* v___x_1628_; 
v___x_1627_ = ((lean_object*)(l_Lean_Elab_Term_instInhabitedCalcStepView_default));
lean_inc_ref(v_result_1621_);
v___x_1628_ = lean_infer_type(v_result_1621_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
if (lean_ptr_tag(v___x_1628_) == 0)
{
lean_object* v_a_1629_; lean_object* v___y_1630_; uint8_t v___y_1631_; lean_object* v___x_1632_; lean_object* v___y_1634_; lean_object* v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1643_; lean_object* v___y_1644_; lean_object* v___y_1645_; lean_object* v___y_1646_; lean_object* v___y_1650_; uint8_t v___y_1651_; 
v_a_1629_ = lean_ctor_get(v___x_1628_, 0);
lean_inc(v_a_1629_);
lean_dec_ref_known(v___x_1628_, 1);
{
struct lean_results_1 _res = l_Lean_instantiateMVars___at___00Lean_Elab_Term_mkCalcTrans_spec__0___redArg(v_a_1629_, v_a_1623_);
v___y_1630_ = _res.v0;
v___y_1631_ = _res.v1;
}
v___x_1632_ = l_Lean_Expr_headBeta(v___y_1630_);
lean_dec(v___y_1630_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v___x_1632_);
v___y_1650_ = _res.v0;
v___y_1651_ = _res.v1;
}
if (lean_obj_tag(v___y_1650_) == 1)
{
lean_object* v_val_1652_; lean_object* v_snd_1653_; lean_object* v_fst_1654_; lean_object* v___x_1656_; uint8_t v_isShared_1657_; uint8_t v_isSharedCheck_1813_; 
v_val_1652_ = lean_ctor_get(v___y_1650_, 0);
lean_inc(v_val_1652_);
lean_dec_ref_known(v___y_1650_, 1);
v_snd_1653_ = lean_ctor_get(v_val_1652_, 1);
v_fst_1654_ = lean_ctor_get(v_val_1652_, 0);
v_isSharedCheck_1813_ = !lean_is_exclusive(v_val_1652_);
if (v_isSharedCheck_1813_ == 0)
{
v___x_1656_ = v_val_1652_;
v_isShared_1657_ = v_isSharedCheck_1813_;
goto v_resetjp_1655_;
}
else
{
lean_inc(v_snd_1653_);
lean_inc(v_fst_1654_);
lean_dec(v_val_1652_);
v___x_1656_ = lean_box(0);
v_isShared_1657_ = v_isSharedCheck_1813_;
goto v_resetjp_1655_;
}
v_resetjp_1655_:
{
lean_object* v_fst_1658_; lean_object* v_snd_1659_; lean_object* v___x_1661_; uint8_t v_isShared_1662_; uint8_t v_isSharedCheck_1812_; 
v_fst_1658_ = lean_ctor_get(v_snd_1653_, 0);
v_snd_1659_ = lean_ctor_get(v_snd_1653_, 1);
v_isSharedCheck_1812_ = !lean_is_exclusive(v_snd_1653_);
if (v_isSharedCheck_1812_ == 0)
{
v___x_1661_ = v_snd_1653_;
v_isShared_1662_ = v_isSharedCheck_1812_;
goto v_resetjp_1660_;
}
else
{
lean_inc(v_snd_1659_);
lean_inc(v_fst_1658_);
lean_dec(v_snd_1653_);
v___x_1661_ = lean_box(0);
v_isShared_1662_ = v_isSharedCheck_1812_;
goto v_resetjp_1660_;
}
v_resetjp_1660_:
{
lean_object* v___y_1663_; uint8_t v___y_1664_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_getCalcRelation_x3f___redArg(v_expectedType_1620_);
v___y_1663_ = _res.v0;
v___y_1664_ = _res.v1;
}
if (lean_obj_tag(v___y_1663_) == 1)
{
lean_object* v_val_1665_; lean_object* v_snd_1666_; lean_object* v_fst_1667_; lean_object* v___x_1669_; uint8_t v_isShared_1670_; uint8_t v_isSharedCheck_1811_; 
v_val_1665_ = lean_ctor_get(v___y_1663_, 0);
lean_inc(v_val_1665_);
lean_dec_ref_known(v___y_1663_, 1);
v_snd_1666_ = lean_ctor_get(v_val_1665_, 1);
v_fst_1667_ = lean_ctor_get(v_val_1665_, 0);
v_isSharedCheck_1811_ = !lean_is_exclusive(v_val_1665_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1669_ = v_val_1665_;
v_isShared_1670_ = v_isSharedCheck_1811_;
goto v_resetjp_1668_;
}
else
{
lean_inc(v_snd_1666_);
lean_inc(v_fst_1667_);
lean_dec(v_val_1665_);
v___x_1669_ = lean_box(0);
v_isShared_1670_ = v_isSharedCheck_1811_;
goto v_resetjp_1668_;
}
v_resetjp_1668_:
{
lean_object* v_fst_1671_; lean_object* v_snd_1672_; lean_object* v___x_1674_; uint8_t v_isShared_1675_; uint8_t v_isSharedCheck_1810_; 
v_fst_1671_ = lean_ctor_get(v_snd_1666_, 0);
v_snd_1672_ = lean_ctor_get(v_snd_1666_, 1);
v_isSharedCheck_1810_ = !lean_is_exclusive(v_snd_1666_);
if (v_isSharedCheck_1810_ == 0)
{
v___x_1674_ = v_snd_1666_;
v_isShared_1675_ = v_isSharedCheck_1810_;
goto v_resetjp_1673_;
}
else
{
lean_inc(v_snd_1672_);
lean_inc(v_fst_1671_);
lean_dec(v_snd_1666_);
v___x_1674_ = lean_box(0);
v_isShared_1675_ = v_isSharedCheck_1810_;
goto v_resetjp_1673_;
}
v_resetjp_1673_:
{
uint8_t v_failed_1677_; lean_object* v___y_1678_; lean_object* v___y_1679_; lean_object* v___y_1680_; lean_object* v___y_1681_; lean_object* v___y_1748_; uint8_t v___y_1749_; 
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_fst_1654_, v_fst_1667_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
v___y_1748_ = _res.v0;
v___y_1749_ = _res.v1;
}
if (v___y_1749_ == 0)
{
uint8_t v___x_1750_; 
v___x_1750_ = lean_unbox(v___y_1748_);
if (v___x_1750_ == 0)
{
lean_dec(v___y_1748_);
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_dec(v_fst_1671_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_dec(v_fst_1658_);
lean_del_object(v___x_1656_);
v___y_1634_ = v_a_1622_;
v___y_1635_ = v_a_1623_;
v___y_1636_ = v_a_1624_;
v___y_1637_ = v_a_1625_;
goto v___jp_1633_;
}
else
{
uint8_t v___x_1751_; lean_object* v___y_1752_; uint8_t v___y_1753_; 
v___x_1751_ = 0;
lean_inc(v_fst_1671_);
lean_inc(v_fst_1658_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_fst_1658_, v_fst_1671_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
v___y_1752_ = _res.v0;
v___y_1753_ = _res.v1;
}
if (v___y_1753_ == 0)
{
uint8_t v___x_1754_; 
v___x_1754_ = lean_unbox(v___y_1752_);
lean_dec(v___y_1752_);
if (v___x_1754_ == 0)
{
lean_object* v___y_1755_; uint8_t v___y_1756_; 
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v_fst_1658_, v_fst_1671_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
v___y_1755_ = _res.v0;
v___y_1756_ = _res.v1;
}
if (v___y_1756_ == 0)
{
lean_object* v_fst_1757_; lean_object* v_snd_1758_; lean_object* v___x_1760_; uint8_t v_isShared_1761_; uint8_t v_isSharedCheck_1806_; 
v_fst_1757_ = lean_ctor_get(v___y_1755_, 0);
v_snd_1758_ = lean_ctor_get(v___y_1755_, 1);
v_isSharedCheck_1806_ = !lean_is_exclusive(v___y_1755_);
if (v_isSharedCheck_1806_ == 0)
{
v___x_1760_ = v___y_1755_;
v_isShared_1761_ = v_isSharedCheck_1806_;
goto v_resetjp_1759_;
}
else
{
lean_inc(v_snd_1758_);
lean_inc(v_fst_1757_);
lean_dec(v___y_1755_);
v___x_1760_ = lean_box(0);
v_isShared_1761_ = v_isSharedCheck_1806_;
goto v_resetjp_1759_;
}
v_resetjp_1759_:
{
lean_object* v___x_1762_; 
lean_inc(v_fst_1757_);
v___x_1762_ = lean_infer_type(v_fst_1757_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
if (lean_ptr_tag(v___x_1762_) == 0)
{
lean_object* v_a_1763_; lean_object* v___x_1764_; 
v_a_1763_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_a_1763_);
lean_dec_ref_known(v___x_1762_, 1);
lean_inc(v_snd_1758_);
v___x_1764_ = lean_infer_type(v_snd_1758_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
if (lean_ptr_tag(v___x_1764_) == 0)
{
lean_object* v_a_1765_; lean_object* v___y_1766_; uint8_t v___y_1767_; 
v_a_1765_ = lean_ctor_get(v___x_1764_, 0);
lean_inc(v_a_1765_);
lean_dec_ref_known(v___x_1764_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v_a_1763_, v_a_1765_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
v___y_1766_ = _res.v0;
v___y_1767_ = _res.v1;
}
if (v___y_1767_ == 0)
{
lean_object* v_fst_1768_; lean_object* v_snd_1769_; lean_object* v___x_1771_; uint8_t v_isShared_1772_; uint8_t v_isSharedCheck_1800_; 
v_fst_1768_ = lean_ctor_get(v___y_1766_, 0);
v_snd_1769_ = lean_ctor_get(v___y_1766_, 1);
v_isSharedCheck_1800_ = !lean_is_exclusive(v___y_1766_);
if (v_isSharedCheck_1800_ == 0)
{
v___x_1771_ = v___y_1766_;
v_isShared_1772_ = v_isSharedCheck_1800_;
goto v_resetjp_1770_;
}
else
{
lean_inc(v_snd_1769_);
lean_inc(v_fst_1768_);
lean_dec(v___y_1766_);
v___x_1771_ = lean_box(0);
v_isShared_1772_ = v_isSharedCheck_1800_;
goto v_resetjp_1770_;
}
v_resetjp_1770_:
{
lean_object* v___x_1773_; lean_object* v___x_1774_; lean_object* v_term_1775_; lean_object* v___x_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; lean_object* v___x_1780_; 
v___x_1773_ = lean_unsigned_to_nat(0u);
v___x_1774_ = lean_array_get_borrowed(v___x_1627_, v_steps_1619_, v___x_1773_);
v_term_1775_ = lean_ctor_get(v___x_1774_, 1);
v___x_1776_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__1);
v___x_1777_ = l_Lean_MessageData_ofExpr(v_fst_1757_);
v___x_1778_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3);
if (v_isShared_1772_ == 0)
{
lean_ctor_set_tag(v___x_1771_, 8);
lean_ctor_set(v___x_1771_, 1, v___x_1778_);
lean_ctor_set(v___x_1771_, 0, v___x_1777_);
v___x_1780_ = v___x_1771_;
goto v_reusejp_1779_;
}
else
{
lean_object* v_reuseFailAlloc_1799_; 
v_reuseFailAlloc_1799_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1799_, 0, v___x_1777_);
lean_ctor_set(v_reuseFailAlloc_1799_, 1, v___x_1778_);
v___x_1780_ = v_reuseFailAlloc_1799_;
goto v_reusejp_1779_;
}
v_reusejp_1779_:
{
lean_object* v___x_1781_; lean_object* v___x_1783_; 
v___x_1781_ = l_Lean_MessageData_ofExpr(v_fst_1768_);
if (v_isShared_1761_ == 0)
{
lean_ctor_set_tag(v___x_1760_, 8);
lean_ctor_set(v___x_1760_, 1, v___x_1781_);
lean_ctor_set(v___x_1760_, 0, v___x_1780_);
v___x_1783_ = v___x_1760_;
goto v_reusejp_1782_;
}
else
{
lean_object* v_reuseFailAlloc_1798_; 
v_reuseFailAlloc_1798_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1798_, 0, v___x_1780_);
lean_ctor_set(v_reuseFailAlloc_1798_, 1, v___x_1781_);
v___x_1783_ = v_reuseFailAlloc_1798_;
goto v_reusejp_1782_;
}
v_reusejp_1782_:
{
lean_object* v___x_1784_; lean_object* v___x_1785_; lean_object* v___x_1786_; lean_object* v___x_1787_; lean_object* v___x_1788_; lean_object* v___x_1789_; lean_object* v___x_1790_; lean_object* v___x_1791_; lean_object* v___x_1792_; lean_object* v___x_1793_; lean_object* v___y_1794_; uint8_t v___y_1795_; 
v___x_1784_ = l_Lean_indentD(v___x_1783_);
v___x_1785_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1785_, 0, v___x_1776_);
lean_ctor_set(v___x_1785_, 1, v___x_1784_);
v___x_1786_ = lean_obj_once(&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7, &l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7_once, _init_l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7);
v___x_1787_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1787_, 0, v___x_1785_);
lean_ctor_set(v___x_1787_, 1, v___x_1786_);
v___x_1788_ = l_Lean_MessageData_ofExpr(v_snd_1758_);
v___x_1789_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1789_, 0, v___x_1788_);
lean_ctor_set(v___x_1789_, 1, v___x_1778_);
v___x_1790_ = l_Lean_MessageData_ofExpr(v_snd_1769_);
v___x_1791_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1791_, 0, v___x_1789_);
lean_ctor_set(v___x_1791_, 1, v___x_1790_);
v___x_1792_ = l_Lean_indentD(v___x_1791_);
v___x_1793_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1793_, 0, v___x_1787_);
lean_ctor_set(v___x_1793_, 1, v___x_1792_);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1(v_term_1775_, v___x_1793_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
v___y_1794_ = _res.v0;
v___y_1795_ = _res.v1;
}
if (v___y_1795_ == 0)
{
uint8_t v___x_1796_; 
lean_dec(v___y_1794_);
v___x_1796_ = lean_unbox(v___y_1748_);
lean_dec(v___y_1748_);
v_failed_1677_ = v___x_1796_;
v___y_1678_ = v_a_1622_;
v___y_1679_ = v_a_1623_;
v___y_1680_ = v_a_1624_;
v___y_1681_ = v_a_1625_;
goto v___jp_1676_;
}
else
{
uint8_t v_tag_1797_; 
lean_dec(v___y_1748_);
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_del_object(v___x_1656_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_tag_1797_ = 1;
struct lean_results_1 _res = {v___y_1794_, v_tag_1797_};
return _res;
}
}
}
}
}
else
{
uint8_t v_tag_1801_; 
lean_del_object(v___x_1760_);
lean_dec(v_snd_1758_);
lean_dec(v_fst_1757_);
lean_dec(v___y_1748_);
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_del_object(v___x_1656_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_tag_1801_ = 1;
struct lean_results_1 _res = {v___y_1766_, v_tag_1801_};
return _res;
}
}
else
{
lean_object* v_a_1802_; uint8_t v_tag_1803_; 
lean_dec(v_a_1763_);
lean_del_object(v___x_1760_);
lean_dec(v_snd_1758_);
lean_dec(v_fst_1757_);
lean_dec(v___y_1748_);
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_del_object(v___x_1656_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_a_1802_ = lean_ctor_get(v___x_1764_, 0);
lean_inc(v_a_1802_);
lean_dec_ref_known(v___x_1764_, 1);
v_tag_1803_ = 1;
struct lean_results_1 _res = {v_a_1802_, v_tag_1803_};
return _res;
}
}
else
{
lean_object* v_a_1804_; uint8_t v_tag_1805_; 
lean_del_object(v___x_1760_);
lean_dec(v_snd_1758_);
lean_dec(v_fst_1757_);
lean_dec(v___y_1748_);
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_del_object(v___x_1656_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_a_1804_ = lean_ctor_get(v___x_1762_, 0);
lean_inc(v_a_1804_);
lean_dec_ref_known(v___x_1762_, 1);
v_tag_1805_ = 1;
struct lean_results_1 _res = {v_a_1804_, v_tag_1805_};
return _res;
}
}
}
else
{
uint8_t v_tag_1807_; 
lean_dec(v___y_1748_);
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_del_object(v___x_1656_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_tag_1807_ = 1;
struct lean_results_1 _res = {v___y_1755_, v_tag_1807_};
return _res;
}
}
else
{
lean_dec(v___y_1748_);
lean_dec(v_fst_1671_);
lean_dec(v_fst_1658_);
v_failed_1677_ = v___x_1751_;
v___y_1678_ = v_a_1622_;
v___y_1679_ = v_a_1623_;
v___y_1680_ = v_a_1624_;
v___y_1681_ = v_a_1625_;
goto v___jp_1676_;
}
}
else
{
uint8_t v_tag_1808_; 
lean_dec(v___y_1748_);
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_dec(v_fst_1671_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_dec(v_fst_1658_);
lean_del_object(v___x_1656_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_tag_1808_ = 1;
struct lean_results_1 _res = {v___y_1752_, v_tag_1808_};
return _res;
}
}
}
else
{
uint8_t v_tag_1809_; 
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_dec(v_fst_1671_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_dec(v_fst_1658_);
lean_del_object(v___x_1656_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_tag_1809_ = 1;
struct lean_results_1 _res = {v___y_1748_, v_tag_1809_};
return _res;
}
v___jp_1676_:
{
lean_object* v___y_1682_; uint8_t v___y_1683_; 
lean_inc(v_snd_1672_);
lean_inc(v_snd_1659_);
{
struct lean_results_1 _res = l_Lean_Meta_isExprDefEqGuarded(v_snd_1659_, v_snd_1672_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v___y_1682_ = _res.v0;
v___y_1683_ = _res.v1;
}
if (v___y_1683_ == 0)
{
uint8_t v___x_1684_; 
v___x_1684_ = lean_unbox(v___y_1682_);
lean_dec(v___y_1682_);
if (v___x_1684_ == 0)
{
lean_object* v___y_1685_; uint8_t v___y_1686_; 
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v_snd_1659_, v_snd_1672_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v___y_1685_ = _res.v0;
v___y_1686_ = _res.v1;
}
if (v___y_1686_ == 0)
{
lean_object* v_fst_1687_; lean_object* v_snd_1688_; lean_object* v___x_1690_; uint8_t v_isShared_1691_; uint8_t v_isSharedCheck_1745_; 
v_fst_1687_ = lean_ctor_get(v___y_1685_, 0);
v_snd_1688_ = lean_ctor_get(v___y_1685_, 1);
v_isSharedCheck_1745_ = !lean_is_exclusive(v___y_1685_);
if (v_isSharedCheck_1745_ == 0)
{
v___x_1690_ = v___y_1685_;
v_isShared_1691_ = v_isSharedCheck_1745_;
goto v_resetjp_1689_;
}
else
{
lean_inc(v_snd_1688_);
lean_inc(v_fst_1687_);
lean_dec(v___y_1685_);
v___x_1690_ = lean_box(0);
v_isShared_1691_ = v_isSharedCheck_1745_;
goto v_resetjp_1689_;
}
v_resetjp_1689_:
{
lean_object* v___x_1692_; 
lean_inc(v_fst_1687_);
v___x_1692_ = lean_infer_type(v_fst_1687_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
if (lean_ptr_tag(v___x_1692_) == 0)
{
lean_object* v_a_1693_; lean_object* v___x_1694_; 
v_a_1693_ = lean_ctor_get(v___x_1692_, 0);
lean_inc(v_a_1693_);
lean_dec_ref_known(v___x_1692_, 1);
lean_inc(v_snd_1688_);
v___x_1694_ = lean_infer_type(v_snd_1688_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
if (lean_ptr_tag(v___x_1694_) == 0)
{
lean_object* v_a_1695_; lean_object* v___y_1696_; uint8_t v___y_1697_; 
v_a_1695_ = lean_ctor_get(v___x_1694_, 0);
lean_inc(v_a_1695_);
lean_dec_ref_known(v___x_1694_, 1);
{
struct lean_results_1 _res = l_Lean_Meta_addPPExplicitToExposeDiff(v_a_1693_, v_a_1695_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v___y_1696_ = _res.v0;
v___y_1697_ = _res.v1;
}
if (v___y_1697_ == 0)
{
lean_object* v_fst_1698_; lean_object* v_snd_1699_; lean_object* v___x_1701_; uint8_t v_isShared_1702_; uint8_t v_isSharedCheck_1739_; 
v_fst_1698_ = lean_ctor_get(v___y_1696_, 0);
v_snd_1699_ = lean_ctor_get(v___y_1696_, 1);
v_isSharedCheck_1739_ = !lean_is_exclusive(v___y_1696_);
if (v_isSharedCheck_1739_ == 0)
{
v___x_1701_ = v___y_1696_;
v_isShared_1702_ = v_isSharedCheck_1739_;
goto v_resetjp_1700_;
}
else
{
lean_inc(v_snd_1699_);
lean_inc(v_fst_1698_);
lean_dec(v___y_1696_);
v___x_1701_ = lean_box(0);
v_isShared_1702_ = v_isSharedCheck_1739_;
goto v_resetjp_1700_;
}
v_resetjp_1700_:
{
lean_object* v___x_1703_; lean_object* v___x_1704_; lean_object* v___x_1705_; lean_object* v___x_1706_; lean_object* v_term_1707_; lean_object* v___x_1708_; lean_object* v___x_1709_; lean_object* v___x_1710_; lean_object* v___x_1712_; 
v___x_1703_ = lean_array_get_size(v_steps_1619_);
v___x_1704_ = lean_unsigned_to_nat(1u);
v___x_1705_ = lean_nat_sub(v___x_1703_, v___x_1704_);
v___x_1706_ = lean_array_get_borrowed(v___x_1627_, v_steps_1619_, v___x_1705_);
lean_dec(v___x_1705_);
v_term_1707_ = lean_ctor_get(v___x_1706_, 1);
v___x_1708_ = lean_obj_once(&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__5, &l_Lean_Elab_Term_throwCalcFailure___redArg___closed__5_once, _init_l_Lean_Elab_Term_throwCalcFailure___redArg___closed__5);
v___x_1709_ = l_Lean_MessageData_ofExpr(v_fst_1687_);
v___x_1710_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00Lean_Elab_Term_elabCalcSteps_spec__1___closed__3);
if (v_isShared_1702_ == 0)
{
lean_ctor_set_tag(v___x_1701_, 8);
lean_ctor_set(v___x_1701_, 1, v___x_1710_);
lean_ctor_set(v___x_1701_, 0, v___x_1709_);
v___x_1712_ = v___x_1701_;
goto v_reusejp_1711_;
}
else
{
lean_object* v_reuseFailAlloc_1738_; 
v_reuseFailAlloc_1738_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1738_, 0, v___x_1709_);
lean_ctor_set(v_reuseFailAlloc_1738_, 1, v___x_1710_);
v___x_1712_ = v_reuseFailAlloc_1738_;
goto v_reusejp_1711_;
}
v_reusejp_1711_:
{
lean_object* v___x_1713_; lean_object* v___x_1715_; 
v___x_1713_ = l_Lean_MessageData_ofExpr(v_fst_1698_);
if (v_isShared_1691_ == 0)
{
lean_ctor_set_tag(v___x_1690_, 8);
lean_ctor_set(v___x_1690_, 1, v___x_1713_);
lean_ctor_set(v___x_1690_, 0, v___x_1712_);
v___x_1715_ = v___x_1690_;
goto v_reusejp_1714_;
}
else
{
lean_object* v_reuseFailAlloc_1737_; 
v_reuseFailAlloc_1737_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1737_, 0, v___x_1712_);
lean_ctor_set(v_reuseFailAlloc_1737_, 1, v___x_1713_);
v___x_1715_ = v_reuseFailAlloc_1737_;
goto v_reusejp_1714_;
}
v_reusejp_1714_:
{
lean_object* v___x_1716_; lean_object* v___x_1718_; 
v___x_1716_ = l_Lean_indentD(v___x_1715_);
if (v_isShared_1675_ == 0)
{
lean_ctor_set_tag(v___x_1674_, 8);
lean_ctor_set(v___x_1674_, 1, v___x_1716_);
lean_ctor_set(v___x_1674_, 0, v___x_1708_);
v___x_1718_ = v___x_1674_;
goto v_reusejp_1717_;
}
else
{
lean_object* v_reuseFailAlloc_1736_; 
v_reuseFailAlloc_1736_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1736_, 0, v___x_1708_);
lean_ctor_set(v_reuseFailAlloc_1736_, 1, v___x_1716_);
v___x_1718_ = v_reuseFailAlloc_1736_;
goto v_reusejp_1717_;
}
v_reusejp_1717_:
{
lean_object* v___x_1719_; lean_object* v___x_1721_; 
v___x_1719_ = lean_obj_once(&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7, &l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7_once, _init_l_Lean_Elab_Term_throwCalcFailure___redArg___closed__7);
if (v_isShared_1670_ == 0)
{
lean_ctor_set_tag(v___x_1669_, 8);
lean_ctor_set(v___x_1669_, 1, v___x_1719_);
lean_ctor_set(v___x_1669_, 0, v___x_1718_);
v___x_1721_ = v___x_1669_;
goto v_reusejp_1720_;
}
else
{
lean_object* v_reuseFailAlloc_1735_; 
v_reuseFailAlloc_1735_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1735_, 0, v___x_1718_);
lean_ctor_set(v_reuseFailAlloc_1735_, 1, v___x_1719_);
v___x_1721_ = v_reuseFailAlloc_1735_;
goto v_reusejp_1720_;
}
v_reusejp_1720_:
{
lean_object* v___x_1722_; lean_object* v___x_1724_; 
v___x_1722_ = l_Lean_MessageData_ofExpr(v_snd_1688_);
if (v_isShared_1662_ == 0)
{
lean_ctor_set_tag(v___x_1661_, 8);
lean_ctor_set(v___x_1661_, 1, v___x_1710_);
lean_ctor_set(v___x_1661_, 0, v___x_1722_);
v___x_1724_ = v___x_1661_;
goto v_reusejp_1723_;
}
else
{
lean_object* v_reuseFailAlloc_1734_; 
v_reuseFailAlloc_1734_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1734_, 0, v___x_1722_);
lean_ctor_set(v_reuseFailAlloc_1734_, 1, v___x_1710_);
v___x_1724_ = v_reuseFailAlloc_1734_;
goto v_reusejp_1723_;
}
v_reusejp_1723_:
{
lean_object* v___x_1725_; lean_object* v___x_1727_; 
v___x_1725_ = l_Lean_MessageData_ofExpr(v_snd_1699_);
if (v_isShared_1657_ == 0)
{
lean_ctor_set_tag(v___x_1656_, 8);
lean_ctor_set(v___x_1656_, 1, v___x_1725_);
lean_ctor_set(v___x_1656_, 0, v___x_1724_);
v___x_1727_ = v___x_1656_;
goto v_reusejp_1726_;
}
else
{
lean_object* v_reuseFailAlloc_1733_; 
v_reuseFailAlloc_1733_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1733_, 0, v___x_1724_);
lean_ctor_set(v_reuseFailAlloc_1733_, 1, v___x_1725_);
v___x_1727_ = v_reuseFailAlloc_1733_;
goto v_reusejp_1726_;
}
v_reusejp_1726_:
{
lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___y_1730_; uint8_t v___y_1731_; 
v___x_1728_ = l_Lean_indentD(v___x_1727_);
v___x_1729_ = lean_alloc_ctor(8, 2, 0);
lean_ctor_set(v___x_1729_, 0, v___x_1721_);
lean_ctor_set(v___x_1729_, 1, v___x_1728_);
{
struct lean_results_1 _res = l_Lean_logErrorAt___at___00Lean_Elab_Term_throwCalcFailure_spec__1(v_term_1707_, v___x_1729_, v___y_1678_, v___y_1679_, v___y_1680_, v___y_1681_);
v___y_1730_ = _res.v0;
v___y_1731_ = _res.v1;
}
if (v___y_1731_ == 0)
{
lean_dec(v___y_1730_);
v___y_1643_ = v___y_1678_;
v___y_1644_ = v___y_1679_;
v___y_1645_ = v___y_1680_;
v___y_1646_ = v___y_1681_;
goto v___jp_1642_;
}
else
{
uint8_t v_tag_1732_; 
v_tag_1732_ = 1;
struct lean_results_1 _res = {v___y_1730_, v_tag_1732_};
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
uint8_t v_tag_1740_; 
lean_del_object(v___x_1690_);
lean_dec(v_snd_1688_);
lean_dec(v_fst_1687_);
lean_del_object(v___x_1674_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_del_object(v___x_1656_);
v_tag_1740_ = 1;
struct lean_results_1 _res = {v___y_1696_, v_tag_1740_};
return _res;
}
}
else
{
lean_object* v_a_1741_; uint8_t v_tag_1742_; 
lean_dec(v_a_1693_);
lean_del_object(v___x_1690_);
lean_dec(v_snd_1688_);
lean_dec(v_fst_1687_);
lean_del_object(v___x_1674_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_del_object(v___x_1656_);
v_a_1741_ = lean_ctor_get(v___x_1694_, 0);
lean_inc(v_a_1741_);
lean_dec_ref_known(v___x_1694_, 1);
v_tag_1742_ = 1;
struct lean_results_1 _res = {v_a_1741_, v_tag_1742_};
return _res;
}
}
else
{
lean_object* v_a_1743_; uint8_t v_tag_1744_; 
lean_del_object(v___x_1690_);
lean_dec(v_snd_1688_);
lean_dec(v_fst_1687_);
lean_del_object(v___x_1674_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_del_object(v___x_1656_);
v_a_1743_ = lean_ctor_get(v___x_1692_, 0);
lean_inc(v_a_1743_);
lean_dec_ref_known(v___x_1692_, 1);
v_tag_1744_ = 1;
struct lean_results_1 _res = {v_a_1743_, v_tag_1744_};
return _res;
}
}
}
else
{
uint8_t v_tag_1746_; 
lean_del_object(v___x_1674_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_del_object(v___x_1656_);
v_tag_1746_ = 1;
struct lean_results_1 _res = {v___y_1685_, v_tag_1746_};
return _res;
}
}
else
{
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_del_object(v___x_1656_);
if (v_failed_1677_ == 0)
{
v___y_1634_ = v___y_1678_;
v___y_1635_ = v___y_1679_;
v___y_1636_ = v___y_1680_;
v___y_1637_ = v___y_1681_;
goto v___jp_1633_;
}
else
{
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v___y_1643_ = v___y_1678_;
v___y_1644_ = v___y_1679_;
v___y_1645_ = v___y_1680_;
v___y_1646_ = v___y_1681_;
goto v___jp_1642_;
}
}
}
else
{
uint8_t v_tag_1747_; 
lean_del_object(v___x_1674_);
lean_dec(v_snd_1672_);
lean_del_object(v___x_1669_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_del_object(v___x_1656_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_tag_1747_ = 1;
struct lean_results_1 _res = {v___y_1682_, v_tag_1747_};
return _res;
}
}
}
}
}
else
{
lean_dec(v___y_1663_);
lean_del_object(v___x_1661_);
lean_dec(v_snd_1659_);
lean_dec(v_fst_1658_);
lean_del_object(v___x_1656_);
lean_dec(v_fst_1654_);
v___y_1634_ = v_a_1622_;
v___y_1635_ = v_a_1623_;
v___y_1636_ = v_a_1624_;
v___y_1637_ = v_a_1625_;
goto v___jp_1633_;
}
}
}
}
else
{
lean_object* v___x_1814_; 
lean_dec(v___y_1650_);
lean_dec_ref(v___x_1632_);
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v___x_1814_ = lean_obj_once(&l_Lean_Elab_Term_throwCalcFailure___redArg___closed__9, &l_Lean_Elab_Term_throwCalcFailure___redArg___closed__9_once, _init_l_Lean_Elab_Term_throwCalcFailure___redArg___closed__9);
return l_panic___at___00Lean_Elab_Term_throwCalcFailure_spec__2___redArg(v___x_1814_, v_a_1622_, v_a_1623_, v_a_1624_, v_a_1625_);
}
v___jp_1633_:
{
lean_object* v___x_1638_; lean_object* v___x_1639_; 
v___x_1638_ = ((lean_object*)(l_Lean_Elab_Term_throwCalcFailure___redArg___closed__3));
v___x_1639_ = lean_box(0);
return l_Lean_Elab_Term_throwTypeMismatchError___redArg(v___x_1638_, v_expectedType_1620_, v___x_1632_, v_result_1621_, v___x_1639_, v___y_1634_, v___y_1635_, v___y_1636_, v___y_1637_);
}
v___jp_1642_:
{
lean_object* v___y_1647_; uint8_t v___y_1648_; uint8_t v_tag_1649_; 
{
struct lean_results_1 _res = l_Lean_Elab_throwAbortTerm___at___00Lean_Elab_Term_throwCalcFailure_spec__0___redArg();
v___y_1647_ = _res.v0;
v___y_1648_ = _res.v1;
}
v_tag_1649_ = 1;
struct lean_results_1 _res = {v___y_1647_, v_tag_1649_};
return _res;
}
}
else
{
lean_object* v_a_1817_; uint8_t v_tag_1818_; 
lean_dec_ref(v_result_1621_);
lean_dec_ref(v_expectedType_1620_);
v_a_1817_ = lean_ctor_get(v___x_1628_, 0);
lean_inc(v_a_1817_);
lean_dec_ref_known(v___x_1628_, 1);
v_tag_1818_ = 1;
struct lean_results_1 _res = {v_a_1817_, v_tag_1818_};
return _res;
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_throwCalcFailure___redArg___boxed(lean_object* v_steps_1819_, lean_object* v_expectedType_1820_, lean_object* v_result_1821_, lean_object* v_a_1822_, lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_a_1825_, lean_object* v_a_1826_){
_start:
{
lean_object* v_res_1827_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_throwCalcFailure___redArg(v_steps_1819_, v_expectedType_1820_, v_result_1821_, v_a_1822_, v_a_1823_, v_a_1824_, v_a_1825_);
v_res_1827_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1827_, 0, _res.v0);
}
lean_dec(v_a_1825_);
lean_dec_ref(v_a_1824_);
lean_dec(v_a_1823_);
lean_dec_ref(v_a_1822_);
lean_dec_ref(v_steps_1819_);
return v_res_1827_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_throwCalcFailure(lean_object* v_00_u03b1_1828_, lean_object* v_steps_1829_, lean_object* v_expectedType_1830_, lean_object* v_result_1831_, lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_a_1834_, lean_object* v_a_1835_){
_start:
{
return l_Lean_Elab_Term_throwCalcFailure___redArg(v_steps_1829_, v_expectedType_1830_, v_result_1831_, v_a_1832_, v_a_1833_, v_a_1834_, v_a_1835_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_throwCalcFailure___boxed(lean_object* v_00_u03b1_1839_, lean_object* v_steps_1840_, lean_object* v_expectedType_1841_, lean_object* v_result_1842_, lean_object* v_a_1843_, lean_object* v_a_1844_, lean_object* v_a_1845_, lean_object* v_a_1846_, lean_object* v_a_1847_){
_start:
{
lean_object* v_res_1848_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_throwCalcFailure(v_00_u03b1_1839_, v_steps_1840_, v_expectedType_1841_, v_result_1842_, v_a_1843_, v_a_1844_, v_a_1845_, v_a_1846_);
v_res_1848_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1848_, 0, _res.v0);
}
lean_dec(v_a_1846_);
lean_dec_ref(v_a_1845_);
lean_dec(v_a_1844_);
lean_dec_ref(v_a_1843_);
lean_dec_ref(v_steps_1840_);
return v_res_1848_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabCalc___lam__0(lean_object* v_a_1849_, lean_object* v_x_1850_, lean_object* v___y_1851_, lean_object* v___y_1852_, lean_object* v___y_1853_, lean_object* v___y_1854_, lean_object* v___y_1855_, lean_object* v___y_1856_){
_start:
{
return l_Lean_Elab_Term_throwCalcFailure___redArg(v_a_1849_, v___y_1851_, v___y_1852_, v___y_1853_, v___y_1854_, v___y_1855_, v___y_1856_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabCalc___lam__0___boxed(lean_object* v_a_1860_, lean_object* v_x_1861_, lean_object* v___y_1862_, lean_object* v___y_1863_, lean_object* v___y_1864_, lean_object* v___y_1865_, lean_object* v___y_1866_, lean_object* v___y_1867_, lean_object* v___y_1868_){
_start:
{
lean_object* v_res_1869_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabCalc___lam__0(v_a_1860_, v_x_1861_, v___y_1862_, v___y_1863_, v___y_1864_, v___y_1865_, v___y_1866_, v___y_1867_);
v_res_1869_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1869_, 0, _res.v0);
}
lean_dec(v___y_1867_);
lean_dec_ref(v___y_1866_);
lean_dec(v___y_1865_);
lean_dec_ref(v___y_1864_);
lean_dec(v_x_1861_);
lean_dec_ref(v_a_1860_);
return v_res_1869_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabCalc___lam__1(lean_object* v_a_1870_, lean_object* v_x_1871_, lean_object* v___y_1872_, lean_object* v___y_1873_, lean_object* v___y_1874_, lean_object* v___y_1875_, lean_object* v___y_1876_, lean_object* v___y_1877_){
_start:
{
return l_Lean_Elab_Term_throwCalcFailure___redArg(v_a_1870_, v___y_1872_, v___y_1873_, v___y_1874_, v___y_1875_, v___y_1876_, v___y_1877_);
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabCalc___lam__1___boxed(lean_object* v_a_1881_, lean_object* v_x_1882_, lean_object* v___y_1883_, lean_object* v___y_1884_, lean_object* v___y_1885_, lean_object* v___y_1886_, lean_object* v___y_1887_, lean_object* v___y_1888_, lean_object* v___y_1889_){
_start:
{
lean_object* v_res_1890_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabCalc___lam__1(v_a_1881_, v_x_1882_, v___y_1883_, v___y_1884_, v___y_1885_, v___y_1886_, v___y_1887_, v___y_1888_);
v_res_1890_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1890_, 0, _res.v0);
}
lean_dec(v___y_1888_);
lean_dec_ref(v___y_1887_);
lean_dec(v___y_1886_);
lean_dec_ref(v___y_1885_);
lean_dec(v_x_1882_);
lean_dec_ref(v_a_1881_);
return v_res_1890_;
}
}
LEAN_EXPORT struct lean_results_1 l_Lean_Elab_Term_elabCalc(lean_object* v_x_1895_, lean_object* v_x_1896_, lean_object* v_a_1897_, lean_object* v_a_1898_, lean_object* v_a_1899_, lean_object* v_a_1900_, lean_object* v_a_1901_, lean_object* v_a_1902_){
_start:
{
lean_object* v___x_1904_; uint8_t v___x_1905_; 
v___x_1904_ = ((lean_object*)(l_Lean_Elab_Term_elabCalc___closed__1));
lean_inc(v_x_1895_);
v___x_1905_ = l_Lean_Syntax_isOfKind(v_x_1895_, v___x_1904_);
if (v___x_1905_ == 0)
{
lean_dec(v_x_1896_);
lean_dec(v_x_1895_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
}
else
{
lean_object* v___x_1908_; lean_object* v_steps_1909_; lean_object* v___x_1910_; uint8_t v___x_1911_; 
v___x_1908_ = lean_unsigned_to_nat(1u);
v_steps_1909_ = l_Lean_Syntax_getArg(v_x_1895_, v___x_1908_);
v___x_1910_ = ((lean_object*)(l_Lean_Elab_Term_mkCalcStepViews___closed__1));
lean_inc(v_steps_1909_);
v___x_1911_ = l_Lean_Syntax_isOfKind(v_steps_1909_, v___x_1910_);
if (v___x_1911_ == 0)
{
lean_dec(v_steps_1909_);
lean_dec(v_x_1896_);
lean_dec(v_x_1895_);
return l_Lean_Elab_throwUnsupportedSyntax___at___00Lean_Elab_Term_mkCalcFirstStepView_spec__0___redArg();
}
else
{
lean_object* v_toCold_1914_; lean_object* v_currRecDepth_1915_; lean_object* v_ref_1916_; uint16_t v_optionFlags_1917_; uint8_t v_suppressElabErrors_1918_; uint8_t v_checkDeprecated_1919_; uint8_t v_isRecordingDeps_1920_; lean_object* v___x_1921_; lean_object* v_tk_1922_; lean_object* v_ref_1923_; lean_object* v___x_1924_; lean_object* v___y_1925_; uint8_t v___y_1926_; 
v_toCold_1914_ = lean_ctor_get(v_a_1901_, 0);
v_currRecDepth_1915_ = lean_ctor_get(v_a_1901_, 1);
v_ref_1916_ = lean_ctor_get(v_a_1901_, 2);
v_optionFlags_1917_ = lean_ctor_get_uint16(v_a_1901_, sizeof(void*)*3);
v_suppressElabErrors_1918_ = lean_ctor_get_uint8(v_a_1901_, sizeof(void*)*3 + 2);
v_checkDeprecated_1919_ = lean_ctor_get_uint8(v_a_1901_, sizeof(void*)*3 + 3);
v_isRecordingDeps_1920_ = lean_ctor_get_uint8(v_a_1901_, sizeof(void*)*3 + 4);
v___x_1921_ = lean_unsigned_to_nat(0u);
v_tk_1922_ = l_Lean_Syntax_getArg(v_x_1895_, v___x_1921_);
lean_dec(v_x_1895_);
v_ref_1923_ = l_Lean_replaceRef(v_tk_1922_, v_ref_1916_);
lean_dec(v_tk_1922_);
lean_inc(v_currRecDepth_1915_);
lean_inc_ref(v_toCold_1914_);
v___x_1924_ = lean_alloc_ctor(0, 3, 5);
lean_ctor_set(v___x_1924_, 0, v_toCold_1914_);
lean_ctor_set(v___x_1924_, 1, v_currRecDepth_1915_);
lean_ctor_set(v___x_1924_, 2, v_ref_1923_);
lean_ctor_set_uint16(v___x_1924_, sizeof(void*)*3, v_optionFlags_1917_);
lean_ctor_set_uint8(v___x_1924_, sizeof(void*)*3 + 2, v_suppressElabErrors_1918_);
lean_ctor_set_uint8(v___x_1924_, sizeof(void*)*3 + 3, v_checkDeprecated_1919_);
lean_ctor_set_uint8(v___x_1924_, sizeof(void*)*3 + 4, v_isRecordingDeps_1920_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_mkCalcStepViews(v_steps_1909_, v_a_1897_, v_a_1898_, v_a_1899_, v_a_1900_, v___x_1924_, v_a_1902_);
v___y_1925_ = _res.v0;
v___y_1926_ = _res.v1;
}
if (v___y_1926_ == 0)
{
lean_object* v___f_1927_; lean_object* v___f_1928_; lean_object* v___y_1929_; uint8_t v___y_1930_; 
lean_inc_n(v___y_1925_, 2);
v___f_1927_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabCalc___lam__0___boxed), 9, 1);
lean_closure_set(v___f_1927_, 0, v___y_1925_);
v___f_1928_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabCalc___lam__1___boxed), 9, 1);
lean_closure_set(v___f_1928_, 0, v___y_1925_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabCalcSteps(v___y_1925_, v_a_1897_, v_a_1898_, v_a_1899_, v_a_1900_, v___x_1924_, v_a_1902_);
v___y_1929_ = _res.v0;
v___y_1930_ = _res.v1;
}
lean_dec(v___y_1925_);
if (v___y_1930_ == 0)
{
lean_object* v_fst_1931_; lean_object* v___y_1932_; uint8_t v___y_1933_; 
v_fst_1931_ = lean_ctor_get(v___y_1929_, 0);
lean_inc(v_fst_1931_);
lean_dec(v___y_1929_);
{
struct lean_results_1 _res = l_Lean_Elab_Term_ensureHasTypeWithErrorMsgs(v_x_1896_, v_fst_1931_, v___f_1927_, v___f_1928_, v_a_1897_, v_a_1898_, v_a_1899_, v_a_1900_, v___x_1924_, v_a_1902_);
v___y_1932_ = _res.v0;
v___y_1933_ = _res.v1;
}
lean_dec_ref_known(v___x_1924_, 3);
struct lean_results_1 _res = {v___y_1932_, v___y_1933_};
return _res;
}
else
{
uint8_t v_tag_1934_; 
lean_dec_ref(v___f_1928_);
lean_dec_ref(v___f_1927_);
lean_dec_ref_known(v___x_1924_, 3);
lean_dec(v_x_1896_);
v_tag_1934_ = 1;
struct lean_results_1 _res = {v___y_1929_, v_tag_1934_};
return _res;
}
}
else
{
uint8_t v_tag_1935_; 
lean_dec_ref_known(v___x_1924_, 3);
lean_dec(v_x_1896_);
v_tag_1935_ = 1;
struct lean_results_1 _res = {v___y_1925_, v_tag_1935_};
return _res;
}
}
}
}
}
LEAN_EXPORT lean_object* l_Lean_Elab_Term_elabCalc___boxed(lean_object* v_x_1936_, lean_object* v_x_1937_, lean_object* v_a_1938_, lean_object* v_a_1939_, lean_object* v_a_1940_, lean_object* v_a_1941_, lean_object* v_a_1942_, lean_object* v_a_1943_, lean_object* v_a_1944_){
_start:
{
lean_object* v_res_1945_; 
{
struct lean_results_1 _res = l_Lean_Elab_Term_elabCalc(v_x_1936_, v_x_1937_, v_a_1938_, v_a_1939_, v_a_1940_, v_a_1941_, v_a_1942_, v_a_1943_);
v_res_1945_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1945_, 0, _res.v0);
}
lean_dec(v_a_1943_);
lean_dec_ref(v_a_1942_);
lean_dec(v_a_1941_);
lean_dec_ref(v_a_1940_);
lean_dec(v_a_1939_);
lean_dec_ref(v_a_1938_);
return v_res_1945_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1(){
_start:
{
lean_object* v___x_1953_; lean_object* v___x_1954_; lean_object* v___x_1955_; lean_object* v___x_1956_; 
v___x_1953_ = l_Lean_Elab_Term_termElabAttribute;
v___x_1954_ = ((lean_object*)(l_Lean_Elab_Term_elabCalc___closed__1));
v___x_1955_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1));
v___x_1956_ = lean_alloc_closure((void*)(l_Lean_Elab_Term_elabCalc___boxed), 9, 0);
return l_Lean_KeyedDeclsAttribute_addBuiltin___redArg(v___x_1953_, v___x_1954_, v___x_1955_, v___x_1956_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___boxed(lean_object* v_a_1959_){
_start:
{
lean_object* v_res_1960_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1();
v_res_1960_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1960_, 0, _res.v0);
}
return v_res_1960_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3(){
_start:
{
lean_object* v___x_1963_; lean_object* v___x_1964_; 
v___x_1963_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1));
v___x_1964_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3___closed__0));
return l_Lean_addBuiltinDocString(v___x_1963_, v___x_1964_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3___boxed(lean_object* v_a_1967_){
_start:
{
lean_object* v_res_1968_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3();
v_res_1968_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_1968_, 0, _res.v0);
}
return v_res_1968_;
}
}
LEAN_EXPORT struct lean_results_1 l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5(){
_start:
{
lean_object* v___x_1995_; lean_object* v___x_1996_; 
v___x_1995_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___closed__1));
v___x_1996_ = ((lean_object*)(l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___closed__6));
return l_Lean_addBuiltinDeclarationRanges(v___x_1995_, v___x_1996_);
}
}
LEAN_EXPORT lean_object* l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___boxed(lean_object* v_a_1999_){
_start:
{
lean_object* v_res_2000_; 
{
struct lean_results_1 _res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5();
v_res_2000_ = lean_alloc_ctor(_res.v1, 1, 0);
lean_ctor_set(v_res_2000_, 0, _res.v0);
}
return v_res_2000_;
}
}
lean_object* runtime_initialize_Lean_Elab_App(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_Lean_Elab_Calc(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize_runtime_module();
res = runtime_initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc__1___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_docString__3___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = l___private_Lean_Elab_Calc_0__Lean_Elab_Term_elabCalc___regBuiltin_Lean_Elab_Term_elabCalc_declRange__5___boxed(lean_box(0));
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_Lean_Elab_Calc(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Lean_Elab_App(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Lean_Elab_Calc(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Lean_Elab_App(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_Lean_Elab_Calc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_Lean_Elab_Calc(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_Lean_Elab_Calc(builtin);
}
#ifdef __cplusplus
}
#endif
